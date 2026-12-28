import Lake
open Lake DSL

package wave18boundary where
  leanOptions := #[⟨`Elab.async, false⟩]

@[default_target]
lean_lib Core where
  roots := #[`Core]

lean_lib Audit where
  roots := #[`Audit]
