module

import all BivaluedEF1PO.Model
import all BivaluedEF1PO.NeutralityImpossibility
import all BivaluedEF1PO.UniversalRecovery
import all BivaluedEF1PO.UniversalN2M6
import all Solution
meta import Lean

#print axioms BivaluedEF1PO.utility_neutral_impossibility_n2_m4
#print axioms BivaluedEF1PO.pair_split_swap_universal_n2_m4
#print axioms BivaluedEF1PO.serial_quota_universal_m_le_succ_n
#print axioms BivaluedEF1PO.balanced_high_ratio_recovery
#print axioms BivaluedEF1PO.universal_balanced_n2_m6

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`BivaluedEF1PO).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
