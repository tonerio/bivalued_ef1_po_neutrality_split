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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bi-valued indivisible-goods allocation model

Textbook definitions for deterministic allocation mechanisms under additive bi-valued valuations
`{q, p}` (`0 < q < p`), envy-freeness up to one good (`EF1`), Pareto optimality (`ParetoOptimal`),
dominant-strategy incentive compatibility (`Truthful`), and two-agent utility neutrality
(`UtilityNeutral`), together with reusable algebraic lemmas and the exact two-agent universal
balanced bridge theorem.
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

/-! ### Reusable algebraic lemmas -/

theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  omega

theorem mem_bundle_iff {n m : ℕ} (A : Allocation n m) (i : Fin n) (g : Fin m) :
    g ∈ bundle A i ↔ A g = i := by
  simp [bundle]

theorem bundle_disjoint {n m : ℕ} (A : Allocation n m) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (bundle A i) (bundle A j) := by
  rw [Finset.disjoint_left]
  intro g hgi hgj
  rw [mem_bundle_iff] at hgi hgj
  exact hij (hgi.symm.trans hgj)

theorem sum_card_bundle {n m : ℕ} (A : Allocation n m) :
    ∑ i : Fin n, (bundle A i).card = m := by
  have hpart :
      (∑ i : Fin n, (bundle A i).card) =
        ∑ i : Fin n, ∑ g : Fin m, if A g = i then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bundle, Finset.card_filter]
  rw [hpart, Finset.sum_comm]
  have h1 : ∀ g : Fin m, (∑ i : Fin n, if A g = i then (1 : ℕ) else 0) = 1 := by
    intro g
    simp
  simp [h1]

theorem bundle1_eq_compl {m : ℕ} (A : Allocation 2 m) :
    bundle A 1 = Finset.univ \ bundle A 0 := by
  ext g
  simp only [mem_bundle_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  rcases fin2_eq_zero_or_one (A g) with h | h <;> simp [h]

theorem card_bundle0_add_card_bundle1 {m : ℕ} (A : Allocation 2 m) :
    (bundle A 0).card + (bundle A 1).card = m := by
  have h := sum_card_bundle A
  rw [Fin.sum_univ_two] at h
  exact h

theorem bundleVal_eq {m : ℕ} (q p : ℝ) (H S : Finset (Fin m)) :
    bundleVal q p H S = (S.card : ℝ) * q + ((S ∩ H).card : ℝ) * (p - q) := by
  unfold bundleVal itemVal
  have hsplit : ∀ g ∈ S, (if g ∈ H then p else q) = q + if g ∈ H then (p - q) else 0 := by
    intro g _
    by_cases hg : g ∈ H <;> simp [hg]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hq : (∑ _g ∈ S, q) = (S.card : ℝ) * q := by simp
  have hp : (∑ g ∈ S, if g ∈ H then (p - q) else 0) = ((S ∩ H).card : ℝ) * (p - q) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : S.filter (fun g => g ∈ H) = S ∩ H := by
      ext g; simp [Finset.mem_inter]
    rw [hfilt]
  rw [hq, hp]

theorem bundleVal_erase {m : ℕ} (q p : ℝ) (H S : Finset (Fin m)) {g : Fin m} (hg : g ∈ S) :
    bundleVal q p H (S.erase g) = bundleVal q p H S - itemVal q p H g := by
  unfold bundleVal
  have h := Finset.add_sum_erase S (itemVal q p H) hg
  linarith

theorem itemVal_le_p {m : ℕ} {q p : ℝ} (hqp : q ≤ p) (H : Finset (Fin m)) (g : Fin m) :
    itemVal q p H g ≤ p := by
  unfold itemVal
  by_cases hg : g ∈ H <;> simp [hg, hqp]

theorem itemVal_nonneg {m : ℕ} {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (H : Finset (Fin m))
    (g : Fin m) : 0 ≤ itemVal q p H g := by
  unfold itemVal
  by_cases hg : g ∈ H <;> simp [hg] <;> linarith

theorem bundleVal_nonneg {m : ℕ} {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (H S : Finset (Fin m)) :
    0 ≤ bundleVal q p H S := by
  unfold bundleVal
  exact Finset.sum_nonneg fun g _ => itemVal_nonneg hq hqp H g

theorem bundleVal_le_card_mul_p {m : ℕ} {q p : ℝ} (hqp : q ≤ p) (H S : Finset (Fin m)) :
    bundleVal q p H S ≤ (S.card : ℝ) * p := by
  unfold bundleVal
  calc
    (∑ g ∈ S, itemVal q p H g) ≤ ∑ _g ∈ S, p := Finset.sum_le_sum fun g _ => itemVal_le_p hqp H g
    _ = (S.card : ℝ) * p := by simp

theorem card_inter_le_card_bundle {m : ℕ} (H S : Finset (Fin m)) :
    (S ∩ H).card ≤ S.card :=
  Finset.card_le_card Finset.inter_subset_left

theorem sum_agentUtil_n2 {m : ℕ} (q p : ℝ) (H : Profile 2 m) (A : Allocation 2 m) :
    agentUtil q p H A 0 + agentUtil q p H A 1 =
      (m : ℝ) * q + (((bundle A 0 ∩ H 0).card + (bundle A 1 ∩ H 1).card : ℕ) : ℝ) * (p - q) := by
  unfold agentUtil
  rw [bundleVal_eq, bundleVal_eq]
  have hcard : (bundle A 0).card + (bundle A 1).card = m := card_bundle0_add_card_bundle1 A
  have hcardR : ((bundle A 0).card : ℝ) + ((bundle A 1).card : ℝ) = (m : ℝ) := by
    exact_mod_cast hcard
  push_cast
  rw [← hcardR]
  ring

theorem sum_high_n2_le_union {m : ℕ} (H : Profile 2 m) (A : Allocation 2 m) :
    (bundle A 0 ∩ H 0).card + (bundle A 1 ∩ H 1).card ≤ (H 0 ∪ H 1).card := by
  have hdisj : Disjoint (bundle A 0 ∩ H 0) (bundle A 1 ∩ H 1) :=
    (bundle_disjoint A (by decide : (0 : Fin 2) ≠ 1)).mono Finset.inter_subset_left
      Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hdisj]
  apply Finset.card_le_card
  intro g hg
  simp only [Finset.mem_union, Finset.mem_inter] at hg ⊢
  rcases hg with ⟨_, h0⟩ | ⟨_, h1⟩
  · exact Or.inl h0
  · exact Or.inr h1

theorem sum_high_n2_eq_union_of_subset {m : ℕ} (H : Profile 2 m) (A : Allocation 2 m)
    (hU : H 0 \ H 1 ⊆ bundle A 0) (hV : H 1 \ H 0 ⊆ bundle A 1) :
    (bundle A 0 ∩ H 0).card + (bundle A 1 ∩ H 1).card = (H 0 ∪ H 1).card := by
  have hdisj : Disjoint (bundle A 0 ∩ H 0) (bundle A 1 ∩ H 1) :=
    (bundle_disjoint A (by decide : (0 : Fin 2) ≠ 1)).mono Finset.inter_subset_left
      Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext g
  simp only [Finset.mem_union, Finset.mem_inter, mem_bundle_iff]
  constructor
  · rintro (⟨_, h0⟩ | ⟨_, h1⟩)
    · exact Or.inl h0
    · exact Or.inr h1
  · intro hg
    by_cases h0 : g ∈ H 0
    · by_cases h1 : g ∈ H 1
      · rcases fin2_eq_zero_or_one (A g) with hAg | hAg
        · exact Or.inl ⟨hAg, h0⟩
        · exact Or.inr ⟨hAg, h1⟩
      · have hmem : g ∈ H 0 \ H 1 := Finset.mem_sdiff.mpr ⟨h0, h1⟩
        have hA0 := hU hmem
        rw [mem_bundle_iff] at hA0
        exact Or.inl ⟨hA0, h0⟩
    · have h1 : g ∈ H 1 := hg.resolve_left h0
      have hmem : g ∈ H 1 \ H 0 := Finset.mem_sdiff.mpr ⟨h1, h0⟩
      have hA1 := hV hmem
      rw [mem_bundle_iff] at hA1
      exact Or.inr ⟨hA1, h1⟩

/-! ### Exact two-agent universal Pareto optimality characterization -/

/-- For two agents and any real `0 < q < p`, an allocation `(A_0, A_1)` is Pareto optimal whenever
    either (1) all exclusive high goods go to their respective agents (`H_0 \ H_1 ⊆ A_0` and
    `H_1 \ H_0 ⊆ A_1`), or (2) `A_0 ⊆ H_0 \ H_1`, or (3) `A_1 ⊆ H_1 \ H_0`. -/
theorem paretoOptimal_n2_of_comb {m : ℕ} {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    (H : Profile 2 m) (A : Allocation 2 m)
    (hcomb : (H 0 \ H 1 ⊆ bundle A 0 ∧ H 1 \ H 0 ⊆ bundle A 1) ∨
      bundle A 0 ⊆ H 0 \ H 1 ∨ bundle A 1 ⊆ H 1 \ H 0) :
    ParetoOptimal q p H A := by
  rintro ⟨B, hge, i0, hgt⟩
  have hge0 := hge 0
  have hge1 := hge 1
  have hsum_gt : agentUtil q p H A 0 + agentUtil q p H A 1 <
      agentUtil q p H B 0 + agentUtil q p H B 1 := by
    rcases fin2_eq_zero_or_one i0 with rfl | rfl <;> linarith
  rcases hcomb with ⟨hU, hV⟩ | hA0sub | hA1sub
  · rw [sum_agentUtil_n2, sum_agentUtil_n2] at hsum_gt
    have heq := sum_high_n2_eq_union_of_subset H A hU hV
    have hle := sum_high_n2_le_union H B
    have hleR : (((bundle B 0 ∩ H 0).card + (bundle B 1 ∩ H 1).card : ℕ) : ℝ) ≤
        (((bundle A 0 ∩ H 0).card + (bundle A 1 ∩ H 1).card : ℕ) : ℝ) := by
      exact_mod_cast (hle.trans_eq heq.symm)
    have hdiff : 0 < p - q := by linarith
    nlinarith
  · have hA0H0 : bundle A 0 ⊆ H 0 := hA0sub.trans Finset.sdiff_subset
    have hA0eq : agentUtil q p H A 0 = ((bundle A 0).card : ℝ) * p := by
      unfold agentUtil
      rw [bundleVal_eq, Finset.inter_eq_left.mpr hA0H0]
      ring
    have hB0le : agentUtil q p H B 0 ≤ ((bundle B 0).card : ℝ) * p :=
      bundleVal_le_card_mul_p (le_of_lt hqp) (H 0) (bundle B 0)
    have hp : 0 < p := by linarith
    have hcard0 : ((bundle A 0).card : ℝ) ≤ ((bundle B 0).card : ℝ) := by
      nlinarith
    have hcard1 : ((bundle B 1).card : ℝ) ≤ ((bundle A 1).card : ℝ) := by
      have hA := card_bundle0_add_card_bundle1 A
      have hB := card_bundle0_add_card_bundle1 B
      have hAR : ((bundle A 0).card : ℝ) + ((bundle A 1).card : ℝ) = (m : ℝ) := by exact_mod_cast hA
      have hBR : ((bundle B 0).card : ℝ) + ((bundle B 1).card : ℝ) = (m : ℝ) := by exact_mod_cast hB
      linarith
    have hH1subA1 : H 1 ⊆ bundle A 1 := by
      intro g hg
      rw [bundle1_eq_compl, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ g, fun h0 => ?_⟩
      exact (Finset.mem_sdiff.mp (hA0sub h0)).2 hg
    have hhi1 : ((bundle B 1 ∩ H 1).card : ℝ) ≤ ((bundle A 1 ∩ H 1).card : ℝ) := by
      have h1 : bundle A 1 ∩ H 1 = H 1 := Finset.inter_eq_right.mpr hH1subA1
      rw [h1]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hB1le : agentUtil q p H B 1 ≤ agentUtil q p H A 1 := by
      unfold agentUtil
      rw [bundleVal_eq, bundleVal_eq]
      nlinarith
    have hB1eq : agentUtil q p H B 1 = agentUtil q p H A 1 := le_antisymm hB1le hge1
    have hcard1_eq : ((bundle B 1).card : ℝ) = ((bundle A 1).card : ℝ) := by
      unfold agentUtil at hB1eq
      rw [bundleVal_eq, bundleVal_eq] at hB1eq
      nlinarith
    have hcard0_eq : ((bundle B 0).card : ℝ) = ((bundle A 0).card : ℝ) := by
      have hA := card_bundle0_add_card_bundle1 A
      have hB := card_bundle0_add_card_bundle1 B
      have hAR : ((bundle A 0).card : ℝ) + ((bundle A 1).card : ℝ) = (m : ℝ) := by exact_mod_cast hA
      have hBR : ((bundle B 0).card : ℝ) + ((bundle B 1).card : ℝ) = (m : ℝ) := by exact_mod_cast hB
      linarith
    have hB0leA0 : agentUtil q p H B 0 ≤ agentUtil q p H A 0 := by rw [hA0eq, ← hcard0_eq]; exact hB0le
    linarith
  · have hA1H1 : bundle A 1 ⊆ H 1 := hA1sub.trans Finset.sdiff_subset
    have hA1eq : agentUtil q p H A 1 = ((bundle A 1).card : ℝ) * p := by
      unfold agentUtil
      rw [bundleVal_eq, Finset.inter_eq_left.mpr hA1H1]
      ring
    have hB1le : agentUtil q p H B 1 ≤ ((bundle B 1).card : ℝ) * p :=
      bundleVal_le_card_mul_p (le_of_lt hqp) (H 1) (bundle B 1)
    have hp : 0 < p := by linarith
    have hcard1 : ((bundle A 1).card : ℝ) ≤ ((bundle B 1).card : ℝ) := by
      nlinarith
    have hcard0 : ((bundle B 0).card : ℝ) ≤ ((bundle A 0).card : ℝ) := by
      have hA := card_bundle0_add_card_bundle1 A
      have hB := card_bundle0_add_card_bundle1 B
      have hAR : ((bundle A 0).card : ℝ) + ((bundle A 1).card : ℝ) = (m : ℝ) := by exact_mod_cast hA
      have hBR : ((bundle B 0).card : ℝ) + ((bundle B 1).card : ℝ) = (m : ℝ) := by exact_mod_cast hB
      linarith
    have hH0subA0 : H 0 ⊆ bundle A 0 := by
      intro g hg
      by_contra hnot
      have hA1 : g ∈ bundle A 1 := by
        rw [bundle1_eq_compl, Finset.mem_sdiff]
        exact ⟨Finset.mem_univ g, hnot⟩
      exact (Finset.mem_sdiff.mp (hA1sub hA1)).2 hg
    have hhi0 : ((bundle B 0 ∩ H 0).card : ℝ) ≤ ((bundle A 0 ∩ H 0).card : ℝ) := by
      have h0 : bundle A 0 ∩ H 0 = H 0 := Finset.inter_eq_right.mpr hH0subA0
      rw [h0]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hB0le : agentUtil q p H B 0 ≤ agentUtil q p H A 0 := by
      unfold agentUtil
      rw [bundleVal_eq, bundleVal_eq]
      nlinarith
    have hB0eq : agentUtil q p H B 0 = agentUtil q p H A 0 := le_antisymm hB0le hge0
    have hcard0_eq : ((bundle B 0).card : ℝ) = ((bundle A 0).card : ℝ) := by
      unfold agentUtil at hB0eq
      rw [bundleVal_eq, bundleVal_eq] at hB0eq
      nlinarith
    have hcard1_eq : ((bundle B 1).card : ℝ) = ((bundle A 1).card : ℝ) := by
      have hA := card_bundle0_add_card_bundle1 A
      have hB := card_bundle0_add_card_bundle1 B
      have hAR : ((bundle A 0).card : ℝ) + ((bundle A 1).card : ℝ) = (m : ℝ) := by exact_mod_cast hA
      have hBR : ((bundle B 0).card : ℝ) + ((bundle B 1).card : ℝ) = (m : ℝ) := by exact_mod_cast hB
      linarith
    have hB1leA1 : agentUtil q p H B 1 ≤ agentUtil q p H A 1 := by rw [hA1eq, ← hcard1_eq]; exact hB1le
    linarith

/-! ### Exact two-agent universal balanced bridge theorem -/

/-- Universal balanced bridge theorem: for `n = 2` and `m = 2 * k`, any balanced deterministic
    mechanism satisfying the `(q, p)`-free combinatorial PO, EF1, and truthfulness conditions is
    simultaneously `Truthful`, `EF1`, and `ParetoOptimal` for every real `0 < q < p`. -/
theorem universal_balanced_n2_of_comb {k : ℕ} (M : Mechanism 2 (2 * k))
    (hbal : ∀ H, (bundle (M H) 0).card = k)
    (hpo : ∀ H, (H 0 \ H 1 ⊆ bundle (M H) 0 ∧ H 1 \ H 0 ⊆ bundle (M H) 1) ∨
      bundle (M H) 0 ⊆ H 0 \ H 1 ∨ bundle (M H) 1 ⊆ H 1 \ H 0)
    (hef1 : ∀ H,
      (bundle (M H) 1 ∩ H 0).card ≤ (bundle (M H) 0 ∩ H 0).card + 1 ∧
      (bundle (M H) 0 ∩ H 1).card ≤ (bundle (M H) 1 ∩ H 1).card + 1)
    (hic0 : ∀ H H0',
      (bundle (M (Function.update H 0 H0')) 0 ∩ H 0).card ≤ (bundle (M H) 0 ∩ H 0).card)
    (hic1 : ∀ H H1',
      (bundle (M (Function.update H 1 H1')) 1 ∩ H 1).card ≤ (bundle (M H) 1 ∩ H 1).card) :
    ∀ (q p : ℝ), 0 < q → q < p →
      Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) := by
  intro q p hq hqp
  have hbal1 : ∀ H, (bundle (M H) 1).card = k := by
    intro H
    have hs := card_bundle0_add_card_bundle1 (M H)
    have h0 := hbal H
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro H i H'
    rw [bundleVal_eq, bundleVal_eq]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [hbal, hbal]
      have hle : ((bundle (M (Function.update H 0 H')) 0 ∩ H 0).card : ℝ) ≤
          ((bundle (M H) 0 ∩ H 0).card : ℝ) := by exact_mod_cast hic0 H H'
      nlinarith
    · rw [hbal1, hbal1]
      have hle : ((bundle (M (Function.update H 1 H')) 1 ∩ H 1).card : ℝ) ≤
          ((bundle (M H) 1 ∩ H 1).card : ℝ) := by exact_mod_cast hic1 H H'
      nlinarith
  · intro H i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact Or.inl le_rfl
    · by_cases hne : (bundle (M H) 1 ∩ H 0).Nonempty
      · obtain ⟨g, hg⟩ := hne
        have hg1 : g ∈ bundle (M H) 1 := (Finset.mem_inter.mp hg).1
        have hgH : g ∈ H 0 := (Finset.mem_inter.mp hg).2
        refine Or.inr ⟨g, hg1, ?_⟩
        rw [bundleVal_erase q p (H 0) (bundle (M H) 1) hg1]
        rw [bundleVal_eq, bundleVal_eq, hbal, hbal1]
        have hitem : itemVal q p (H 0) g = p := by simp [itemVal, hgH]
        rw [hitem]
        have hle : ((bundle (M H) 1 ∩ H 0).card : ℝ) ≤ ((bundle (M H) 0 ∩ H 0).card : ℝ) + 1 := by
          exact_mod_cast (hef1 H).1
        nlinarith
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [bundleVal_eq, bundleVal_eq, hbal, hbal1, hne, Finset.card_empty, Nat.cast_zero]
        have hnonneg : (0 : ℝ) ≤ ((bundle (M H) 0 ∩ H 0).card : ℝ) := Nat.cast_nonneg _
        nlinarith
    · by_cases hne : (bundle (M H) 0 ∩ H 1).Nonempty
      · obtain ⟨g, hg⟩ := hne
        have hg0 : g ∈ bundle (M H) 0 := (Finset.mem_inter.mp hg).1
        have hgH : g ∈ H 1 := (Finset.mem_inter.mp hg).2
        refine Or.inr ⟨g, hg0, ?_⟩
        rw [bundleVal_erase q p (H 1) (bundle (M H) 0) hg0]
        rw [bundleVal_eq, bundleVal_eq, hbal, hbal1]
        have hitem : itemVal q p (H 1) g = p := by simp [itemVal, hgH]
        rw [hitem]
        have hle : ((bundle (M H) 0 ∩ H 1).card : ℝ) ≤ ((bundle (M H) 1 ∩ H 1).card : ℝ) + 1 := by
          exact_mod_cast (hef1 H).2
        nlinarith
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [bundleVal_eq, bundleVal_eq, hbal, hbal1, hne, Finset.card_empty, Nat.cast_zero]
        have hnonneg : (0 : ℝ) ≤ ((bundle (M H) 1 ∩ H 1).card : ℝ) := Nat.cast_nonneg _
        nlinarith
    · exact Or.inl le_rfl
  · intro H
    exact paretoOptimal_n2_of_comb hq hqp H (M H) (hpo H)

end BivaluedEF1PO
