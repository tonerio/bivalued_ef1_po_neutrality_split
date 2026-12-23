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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Challenge: neutrality impossibility and recovery results for bi-valued DSIC + EF1 + PO

This file restates the model definitions of `BivaluedEF1PO/Model.lean` verbatim and states the
five target theorems with isolated placeholder proofs checked by `comparator.json`.
-/

@[expose] public section

namespace BivaluedEF1PO

/-- A complete deterministic allocation of `m` indivisible goods to `n` agents. -/
abbrev Allocation (n m : ℕ) := Fin m → Fin n

/-- A valuation profile specifying each agent's high-value set of goods. -/
abbrev Profile (n m : ℕ) := Fin n → Finset (Fin m)

/-- A deterministic allocation mechanism mapping valuation profiles to complete allocations. -/
abbrev Mechanism (n m : ℕ) := Profile n m → Allocation n m

/-- The bundle of goods allocated to agent `i` under allocation `A`. -/
def bundle {n m : ℕ} (A : Allocation n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => A g = i

/-- Agent value of good `g` given high-value set `H` and bi-valued levels `(q, p)`. -/
def itemVal {m : ℕ} (q p : ℝ) (H : Finset (Fin m)) (g : Fin m) : ℝ :=
  if g ∈ H then p else q

/-- Additive bi-valued valuation of a bundle `S` given high-value set `H`. -/
def bundleVal {m : ℕ} (q p : ℝ) (H S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, itemVal q p H g

/-- Realized utility of agent `i` at profile `H` under allocation `A`. -/
def agentUtil {n m : ℕ} (q p : ℝ) (H : Profile n m) (A : Allocation n m) (i : Fin n) : ℝ :=
  bundleVal q p (H i) (bundle A i)

/-- Envy-freeness up to one good (`EF1`) for allocation `A` at profile `H`. -/
def EF1 {n m : ℕ} (q p : ℝ) (H : Profile n m) (A : Allocation n m) : Prop :=
  ∀ i j : Fin n,
    bundleVal q p (H i) (bundle A j) ≤ bundleVal q p (H i) (bundle A i) ∨
    ∃ g ∈ bundle A j,
      bundleVal q p (H i) ((bundle A j).erase g) ≤ bundleVal q p (H i) (bundle A i)

/-- Pareto optimality of allocation `A` over all complete deterministic allocations. -/
def ParetoOptimal {n m : ℕ} (q p : ℝ) (H : Profile n m) (A : Allocation n m) : Prop :=
  ¬ ∃ B : Allocation n m,
    (∀ i : Fin n, agentUtil q p H A i ≤ agentUtil q p H B i) ∧
    (∃ i : Fin n, agentUtil q p H A i < agentUtil q p H B i)

/-- Dominant-strategy incentive compatibility (`Truthful`) over all high-set reports. -/
def Truthful {n m : ℕ} (q p : ℝ) (M : Mechanism n m) : Prop :=
  ∀ (H : Profile n m) (i : Fin n) (H' : Finset (Fin m)),
    bundleVal q p (H i) (bundle (M (Function.update H i H')) i) ≤
      bundleVal q p (H i) (bundle (M H) i)

/-- Demand-overlap counts `(|H_0 \ H_1|, |H_1 \ H_0|, |H_0 ∩ H_1|)` for two agents. -/
def DemandCounts {m : ℕ} (H : Profile 2 m) : ℕ × ℕ × ℕ :=
  ((H 0 \ H 1).card, (H 1 \ H 0).card, (H 0 ∩ H 1).card)

/-- Utility neutrality for two agents: realized utilities depend only on `DemandCounts`. -/
def UtilityNeutral {m : ℕ} (q p : ℝ) (M : Mechanism 2 m) : Prop :=
  ∀ H H' : Profile 2 m, DemandCounts H = DemandCounts H' →
    agentUtil q p H (M H) 0 = agentUtil q p H' (M H') 0 ∧
    agentUtil q p H (M H) 1 = agentUtil q p H' (M H') 1

set_option warn.sorry false

/-- Impossibility of utility-neutral truthful EF1+PO mechanisms at `n = 2, m = 4` for all
    `0 < q` and `2 * q < p`. -/
theorem utility_neutral_impossibility_n2_m4 :
    ∀ (q p : ℝ), 0 < q → 2 * q < p →
      ∀ (M : Mechanism 2 4),
        Truthful q p M →
        (∀ H, EF1 q p H (M H)) →
        (∀ H, ParetoOptimal q p H (M H)) →
        ¬ UtilityNeutral q p M := by
  sorry

/-- Universal (`q/p`-free) non-neutral Pair-Split + Pareto-Swap recovery at `n = 2, m = 4`
    for all real `0 < q < p`. -/
theorem pair_split_swap_universal_n2_m4 :
    ∃ (M : Mechanism 2 4),
      ∀ (q p : ℝ), 0 < q → q < p →
        Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) := by
  sorry

/-- General multi-agent universal quota recovery for all `n >= 1`, `m <= n + 1`, and all
    real `0 < q < p`. -/
theorem serial_quota_universal_m_le_succ_n :
    ∀ (n m : ℕ), 1 ≤ n → m ≤ n + 1 →
      ∃ (M : Mechanism n m),
        ∀ (q p : ℝ), 0 < q → q < p →
          Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) := by
  sorry

/-- High-ratio utility-neutral balanced recovery for `n = 2, m = 2 * k` (`k >= 1`)
    whenever `(k - 1) * p <= k * q`. -/
theorem balanced_high_ratio_recovery :
    ∀ (k : ℕ), 1 ≤ k →
      ∃ (M : Mechanism 2 (2 * k)),
        ∀ (q p : ℝ), 0 < q → q < p → ((k - 1 : ℕ) : ℝ) * p ≤ (k : ℝ) * q →
          Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) ∧
          UtilityNeutral q p M := by
  sorry

/-- Universal (`q/p`-free) balanced deterministic recovery at `n = 2, m = 6` across all
    `4,096` profiles and all real `0 < q < p`. -/
theorem universal_balanced_n2_m6 :
    ∃ (M : Mechanism 2 6),
      ∀ (q p : ℝ), 0 < q → q < p →
        Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) := by
  sorry

end BivaluedEF1PO
