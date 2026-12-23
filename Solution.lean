/-
Copyright 2026 tonerio.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BivaluedEF1PO.NeutralityImpossibility
public import BivaluedEF1PO.UniversalRecovery
public import BivaluedEF1PO.UniversalN2M6

/-!
# Solution: neutrality impossibility and recovery results for bi-valued DSIC + EF1 + PO

Exports the five target theorems stated in `Challenge.lean`.
-/

@[expose] public section

namespace BivaluedEF1PO

theorem utility_neutral_impossibility_n2_m4 :
    ∀ (q p : ℝ), 0 < q → 2 * q < p →
      ∀ (M : Mechanism 2 4),
        Truthful q p M →
        (∀ H, EF1 q p H (M H)) →
        (∀ H, ParetoOptimal q p H (M H)) →
        ¬ UtilityNeutral q p M :=
  utility_neutral_impossibility_n2_m4_proof

theorem pair_split_swap_universal_n2_m4 :
    ∃ (M : Mechanism 2 4),
      ∀ (q p : ℝ), 0 < q → q < p →
        Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) :=
  pair_split_swap_universal_n2_m4_proof

theorem serial_quota_universal_m_le_succ_n :
    ∀ (n m : ℕ), 1 ≤ n → m ≤ n + 1 →
      ∃ (M : Mechanism n m),
        ∀ (q p : ℝ), 0 < q → q < p →
          Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) :=
  serial_quota_universal_m_le_succ_n_proof

theorem balanced_high_ratio_recovery :
    ∀ (k : ℕ), 1 ≤ k →
      ∃ (M : Mechanism 2 (2 * k)),
        ∀ (q p : ℝ), 0 < q → q < p → ((k - 1 : ℕ) : ℝ) * p ≤ (k : ℝ) * q →
          Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) ∧
          UtilityNeutral q p M :=
  balanced_high_ratio_recovery_proof

theorem universal_balanced_n2_m6 :
    ∃ (M : Mechanism 2 6),
      ∀ (q p : ℝ), 0 < q → q < p →
        Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) :=
  universal_balanced_n2_m6_proof

end BivaluedEF1PO
