{
  description = "ddb-lock-rs: a verified Rust client for distributed locking via DynamoDB conditional writes";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    # The Verus fork with the `emit-lean` backend (F1-F7).
    # Treated as a non-flake source: builders consume it directly.
    verus-fork = {
      url = "github:rupakm/verus";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, flake-utils, rust-overlay, verus-fork }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        overlays = [ (import rust-overlay) ];
        pkgs = import nixpkgs { inherit system overlays; };

        # Rust toolchain matching workspace.package.rust-version (1.75+).
        # Verus itself pins a specific nightly; consumers building Verus
        # follow Verus's `rust-toolchain.toml`.
        rustToolchain = pkgs.rust-bin.stable."1.75.0".default;

        # Lean toolchain comes from elan, which users install separately
        # (https://elan.lean-lang.org/). `lake` reads `proofs/lean-toolchain`
        # (currently `leanprover/lean4:v4.27.0`). Once elan is on PATH, the
        # right Lean version is fetched automatically the first time
        # `lake build` runs in `proofs/`.

        commonShellHook = ''
          echo "ddb-lock-rs devShell: Rust ${rustToolchain.version}."
          echo ""
          echo "Lean toolchain: install elan from https://elan.lean-lang.org/"
          echo "  (lake reads proofs/lean-toolchain to fetch v4.27.0 automatically)"
          echo ""
          echo "Verus fork (with emit-lean backend): $VERUS_FORK"
          echo "  follow $VERUS_FORK/README.md to install \`cargo verus\` on PATH"
          echo ""
          echo "Quick start:"
          echo "  ./scripts/verify.sh           # full chain (verus + lean + rust tests)"
          echo "  ( cd proofs && lake build )   # just the Lean proof check"
        '';

      in {
        devShells.default = pkgs.mkShell {
          packages = with pkgs; [
            rustToolchain
            git
            curl
            # Lean comes via elan; ensure elan dependencies are available.
            gcc
            gnumake
            # Optional: gh CLI for repo management.
            gh
          ];

          shellHook = ''
            export VERUS_FORK="${verus-fork}"
            ${commonShellHook}
          '';
        };

        # Note: a fully-hermetic `verify` package that builds Verus from
        # source under nix is out of scope for this initial flake. Verus's
        # build pulls a specific Rust nightly via rustup which doesn't
        # interact cleanly with nix's sandbox. The devShell above gives
        # tooling on PATH; running `./scripts/verify.sh` from within it
        # reproduces the chain.
        #
        # To produce a hermetic verify package, package Verus separately
        # under nix (an exercise mirroring how `nixpkgs` packages other
        # Rust toolchain consumers).

        formatter = pkgs.nixpkgs-fmt;
      });
}
