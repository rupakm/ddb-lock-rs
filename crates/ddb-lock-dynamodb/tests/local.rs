// crates/ddb-lock-dynamodb/tests/local.rs
//! Integration tests against DynamoDB Local.
//!
//! These are marked `#[ignore]` by default. To run them:
//!   1. Start DynamoDB Local:
//!      docker run -d -p 8000:8000 amazon/dynamodb-local
//!   2. Run:
//!      cargo test -p ddb-lock-dynamodb -- --ignored
//!
//! The tests create per-test tables with random names to avoid cross-run
//! interference, and drop them at the end.

use aws_config::BehaviorVersion;
use aws_sdk_dynamodb::config::{Credentials, Region};
use aws_sdk_dynamodb::types::{
    AttributeDefinition, BillingMode, KeySchemaElement, KeyType, ScalarAttributeType,
};
use aws_sdk_dynamodb::Client;
use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::clock::SystemClock;
use ddb_lock_core::{AcquireOptions, LockKey, OwnerName, ReleaseOptions};
use ddb_lock_dynamodb::DynamoDbStorage;
use std::time::Duration;

const PORT: u16 = 8000;

async fn make_client(port: u16) -> Client {
    let cfg = aws_config::defaults(BehaviorVersion::latest())
        .endpoint_url(format!("http://localhost:{port}"))
        .region(Region::new("us-east-1"))
        .credentials_provider(Credentials::new("akid", "secret", None, None, "test"))
        .load()
        .await;
    Client::new(&cfg)
}

async fn create_table(client: &Client, table: &str) {
    let _ = client
        .create_table()
        .table_name(table)
        .attribute_definitions(
            AttributeDefinition::builder()
                .attribute_name("lock_key")
                .attribute_type(ScalarAttributeType::S)
                .build()
                .unwrap(),
        )
        .key_schema(
            KeySchemaElement::builder()
                .attribute_name("lock_key")
                .key_type(KeyType::Hash)
                .build()
                .unwrap(),
        )
        .billing_mode(BillingMode::PayPerRequest)
        .send()
        .await;
}

async fn delete_table(client: &Client, table: &str) {
    let _ = client.delete_table().table_name(table).send().await;
}

fn with_ddb<F, R>(f: F) -> R
where
    F: FnOnce(tokio::runtime::Handle, Client, String) -> R,
{
    let rt = tokio::runtime::Runtime::new().expect("tokio runtime");
    let handle = rt.handle().clone();
    let table = format!("locks-test-{}", uuid::Uuid::new_v4());
    let client = rt.block_on(make_client(PORT));
    rt.block_on(create_table(&client, &table));
    let client_for_test = rt.block_on(make_client(PORT));
    let result = f(handle, client_for_test, table.clone());
    rt.block_on(delete_table(&client, &table));
    result
}

#[test]
#[ignore = "requires DynamoDB Local on :8000"]
fn acquire_release_round_trip() {
    with_ddb(|handle, client, table| {
        let storage = DynamoDbStorage::new(client, &table, handle);
        let mut co = ClientOptions::new(OwnerName::new("alice"));
        co.background_heartbeat = false;
        let lc = LockClient::new(storage, SystemClock, co);

        let key = LockKey::new("k1");
        let mut ao = AcquireOptions::new(key.clone());
        ao.lease_duration = Duration::from_secs(10);
        ao.acquire_timeout = Duration::from_secs(2);
        let lock = lc.acquire(ao).expect("acquire");
        let released = lock
            .release(true, &ReleaseOptions::default())
            .expect("release");
        assert!(released);
    });
}

#[test]
#[ignore = "requires DynamoDB Local on :8000"]
fn second_client_waits_then_steals_expired_lease() {
    // Alice acquires with a short lease. Bob waits; Alice never heartbeats.
    // Bob should eventually steal once the lease expires.
    with_ddb(|handle, client, table| {
        let rt = tokio::runtime::Runtime::new().expect("tokio rt for bob");

        let storage_a = DynamoDbStorage::new(client.clone(), &table, handle.clone());
        let mut alice_opts = ClientOptions::new(OwnerName::new("alice"));
        alice_opts.background_heartbeat = false;
        let alice = LockClient::new(storage_a, SystemClock, alice_opts);
        let mut ao = AcquireOptions::new(LockKey::new("k2"));
        ao.lease_duration = Duration::from_secs(2);
        ao.acquire_timeout = Duration::from_secs(2);
        let alice_lock = alice.acquire(ao).expect("alice acquire");
        std::mem::forget(alice_lock); // simulate crash

        let storage_b = DynamoDbStorage::new(client, &table, rt.handle().clone());
        let mut bob_opts = ClientOptions::new(OwnerName::new("bob"));
        bob_opts.background_heartbeat = false;
        let bob = LockClient::new(storage_b, SystemClock, bob_opts);
        let mut ao = AcquireOptions::new(LockKey::new("k2"));
        ao.lease_duration = Duration::from_secs(2);
        ao.acquire_timeout = Duration::from_secs(10);
        ao.refresh_period = Duration::from_millis(100);
        let bob_lock = bob.acquire(ao).expect("bob should eventually steal");
        assert_eq!(bob_lock.key(), &LockKey::new("k2"));
    });
}
