import Lake
open Lake DSL

package shellhierarchy where
  leanOptions := #[⟨`Elab.async, false⟩]

@[default_target]
lean_lib Shell where
  roots := #[`Shell]

lean_lib Audit where
  roots := #[`Audit]
