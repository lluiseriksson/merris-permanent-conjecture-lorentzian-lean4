import Lake
open Lake DSL

package merrisLorentzian where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib MerrisLorentzian where
  roots := #[`MerrisLorentzian]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
