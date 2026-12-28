import Lake
open Lake DSL

package shelllift where
  leanOptions := #[⟨`Elab.async, false⟩]

@[default_target]
lean_lib ShellLift where
  roots := #[`ShellLift]

lean_lib Audit where
  roots := #[`Audit]
