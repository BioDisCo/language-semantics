import Lake
open Lake DSL System

package rustLean where
  version := v!"0.1.0"

/-- Build the host extractor next to the library so an installed elaborator
can locate it on the Lean module search path. -/
target rustExtractor pkg : FilePath := do
  let dir := pkg.dir / "extractor"
  let inputs ← ["Cargo.toml", "Cargo.lock", "src/main.rs", "src/checked.rs", "src/fold.rs", "src/effects.rs"].mapM fun (file : String) =>
    inputTextFile (dir / file)
  let targetDir := pkg.leanLibDir / "rust-tools"
  let exe := (targetDir / "debug" / "rust-fragment-extract").addExtension FilePath.exeExtension
  buildFileAfterDep exe (Job.mixList inputs) fun _ => do
    proc {cmd := "cargo", args := #["build", "--locked", "--manifest-path",
      (dir / "Cargo.toml").toString, "--target-dir", targetDir.toString]} (quiet := true)

@[default_target]
lean_lib RustFragment where
  needs := #[rustExtractor]

input_file fixture where
  path := "tests/fixture.rs"
  text := true

@[test_driver]
lean_lib CheckRust where
  needs := #[fixture]
