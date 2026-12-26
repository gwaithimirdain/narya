{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    opam-repository = {
      url = "github:ocaml/opam-repository";
      flake = false;
    };
    opam-nix = {
      url = "github:tweag/opam-nix";
      inputs.nixpkgs.follows = "nixpkgs";
      inputs.opam-repository.follows = "opam-repository";
    };
    flake-utils.url = "github:numtide/flake-utils";
  };
  outputs = { self, flake-utils, opam-nix, nixpkgs, ... }@inputs:
    let
      package = "narya";
      githash = builtins.getEnv "GIT_COMMIT";
      gitCommit = if githash == "" then "(unknown)" else githash;
    in flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        pkgsStatic = pkgs.pkgsStatic;
        on = opam-nix.lib.${system};
        devPackagesQuery = {
          ocaml-lsp-server = "*";
          ocamlformat = "*";
        };
        query = devPackagesQuery // {
          ocaml-system = "*";
        };
        optional = nixpkgs.lib.optional;
        # When gitlab.inria.fr (which hosts fix and menhir) is overloaded, it
        # serves an HTML "busy" page with a success status, which Nix reports as
        # a hash mismatch.  So we first try the opam cache, which is indexed by
        # checksum.  This doesn't change the hash, hence not the store path.
        opamCacheFirst = src:
          let
            algo = builtins.head (nixpkgs.lib.splitString "-" src.outputHash);
            hex = builtins.convertHash {
              hash = src.outputHash;
              toHashFormat = "base16";
            };
            url = "https://opam.ocaml.org/cache/${algo}/${builtins.substring 0 2 hex}/${hex}";
          in src.overrideAttrs (prev: { urls = [ url ] ++ prev.urls; });
        fromInria = pkg:
          nixpkgs.lib.isDerivation pkg &&
          builtins.any (nixpkgs.lib.hasPrefix "https://gitlab.inria.fr/") (pkg.src.urls or [ ]);
        mkScopes = pkgs: rec {
          isStatic = pkgs.stdenv.hostPlatform.isStatic;
          scope = on.buildDuneProject { inherit pkgs; } package ./. query;
          overlay = final: prev: builtins.mapAttrs (_: pkg:
            if fromInria pkg then
              pkg.overrideAttrs (prevAttrs: { src = opamCacheFirst prevAttrs.src; })
            else pkg) prev // {
            # You can add overrides here
            ${package} = prev.${package}.overrideAttrs (prevAttrs: {
              doNixSupport = false;
              buildInputs = [ pkgs.pkgsStatic.gmp ];
              buildPhase = ''
                echo "Building commit: ${gitCommit}"
                export GIT_COMMIT=${gitCommit}
              '' + (prevAttrs.buildPhase or "");
            } // (if isStatic then {
              DUNE_PROFILE = "static";
            } else {}));
            conf-gmp = prev.conf-gmp.overrideAttrs (_: {
              depsBuildBuild = [ pkgs.buildPackages.stdenv.cc ] ++ prev.conf-gmp.depsBuildBuild;
            });
          };
          scope' = scope.overrideScope overlay;
          main = scope'.${package};
        };
        scopes = mkScopes pkgs;
        scopesStatic = mkScopes pkgsStatic;
        # Packages from devPackagesQuery
        devPackages = builtins.attrValues
          (pkgs.lib.getAttrs (builtins.attrNames devPackagesQuery) scopes.scope');
        # Emacs with ProofGeneral, for running the tests in test/proofgeneral
        emacsWithPG = pkgs.emacs-nox.pkgs.withPackages (p: [ p.proof-general ]);
      in {
        packages.default = scopesStatic.main;

        # The ProofGeneral mode, built for the default Emacs.  To build it for
        # another Emacs, see proofgeneral/package.nix.
        packages.emacs-narya =
          (pkgs.emacsPackagesFor pkgs.emacs).callPackage ./proofgeneral/package.nix { };

        devShells.default = pkgs.mkShell {
          inputsFrom = [ scopes.main ];
          buildInputs = devPackages;
        };

        # The same as the default shell, plus Emacs and ProofGeneral so that
        # "dune test" also runs the ProofGeneral tests.  Use it with
        # "nix develop .#proofgeneral".
        devShells.proofgeneral = pkgs.mkShell {
          inputsFrom = [ scopes.main ];
          buildInputs = devPackages ++ [ emacsWithPG ];
        };
      });
  nixConfig = {
    extra-substituters = "https://cache.nixos.org https://narya.cachix.org";
    extra-trusted-public-keys = "cache.nixos.org-1:6NCHdD59X431o0gWypbMrAURkbJ16ZPMQFGspcDShjY= narya.cachix.org-1:ZvDdkNFh5xvWcNy7D+gailHuwHTupstYSE/o77RR4A4=";
  };
}
