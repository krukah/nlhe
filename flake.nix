{
  description = "Formatting and lint checks for the repository's Nix, shell and workflows; Lean builds with Lake";

  inputs = {
    nixpkgs.url = "https://channels.nixos.org/nixpkgs-unstable/nixexprs.tar.xz";
    lint = {
      url = "github:krukah/lint";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      lint,
    }:
    let
      inherit (nixpkgs) lib;
      systems = [
        "aarch64-darwin"
        "x86_64-linux"
        "aarch64-linux"
      ];
      forAllSystems = f: lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
      # Lake's build output and fetched packages are not ours to format.
      treefmt =
        pkgs:
        lint.lib.treefmt {
          inherit pkgs;
          excludes = [
            ".lake/**"
            "*/.lake/**"
          ];
        };
    in
    {
      formatter = forAllSystems treefmt;

      checks = forAllSystems (pkgs: {
        fmt = (treefmt pkgs).check self;
        lockfile = lint.lib.lockfile {
          inherit pkgs;
          lockfile = ./flake.lock;
        };
      });
    };
}
