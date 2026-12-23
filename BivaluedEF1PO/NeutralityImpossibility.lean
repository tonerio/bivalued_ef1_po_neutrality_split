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

public import BivaluedEF1PO.Model
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Impossibility of utility-neutral truthful EF1 mechanisms at n = 2, m = 4

We give a transparent finite-profile algebraic proof over `ℝ` that for `n = 2`, `m = 4`, and
every real `(q, p)` with `0 < q` and `2 * q < p` (`q / p < 1 / 2`), no deterministic mechanism
satisfies `Truthful`, `EF1`, and `UtilityNeutral` (and hence none satisfies `Truthful`, `EF1`,
`ParetoOptimal`, and `UtilityNeutral`).
-/

@[expose] public section

namespace BivaluedEF1PO

private def mkProf2 {m : ℕ} (H0 H1 : Finset (Fin m)) : Profile 2 m :=
  fun i => if i = 0 then H0 else H1

@[simp] private theorem mkProf2_zero {m : ℕ} (H0 H1 : Finset (Fin m)) :
    mkProf2 H0 H1 0 = H0 := rfl

@[simp] private theorem mkProf2_one {m : ℕ} (H0 H1 : Finset (Fin m)) :
    mkProf2 H0 H1 1 = H1 := rfl

private theorem update_mkProf2_zero {m : ℕ} (H0 H1 H0' : Finset (Fin m)) :
    Function.update (mkProf2 H0 H1) 0 H0' = mkProf2 H0' H1 := by
  ext i g
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [mkProf2]

private theorem update_mkProf2_one {m : ℕ} (H0 H1 H1' : Finset (Fin m)) :
    Function.update (mkProf2 H0 H1) 1 H1' = mkProf2 H0 H1' := by
  ext i g
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [mkProf2]

private def swapFin2 (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] private theorem swapFin2_zero : swapFin2 0 = 1 := rfl
@[simp] private theorem swapFin2_one : swapFin2 1 = 0 := rfl
@[simp] private theorem swapFin2_swapFin2 (i : Fin 2) : swapFin2 (swapFin2 i) = i := by
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl

private def swapMech {m : ℕ} (M : Mechanism 2 m) : Mechanism 2 m :=
  fun H g => swapFin2 (M (fun i => H (swapFin2 i)) g)

private theorem bundle_swapMech {m : ℕ} (M : Mechanism 2 m) (H : Profile 2 m) (i : Fin 2) :
    bundle (swapMech M H) i = bundle (M (fun j => H (swapFin2 j))) (swapFin2 i) := by
  ext g
  simp only [mem_bundle_iff, swapMech]
  constructor
  · intro h
    rw [← h, swapFin2_swapFin2]
  · intro h
    rw [h, swapFin2_swapFin2]

private theorem swapMech_truthful {m : ℕ} {q p : ℝ} {M : Mechanism 2 m} (hIC : Truthful q p M) :
    Truthful q p (swapMech M) := by
  intro H i H'
  rw [bundle_swapMech, bundle_swapMech]
  have hupd : (fun j => Function.update H i H' (swapFin2 j)) =
      Function.update (fun j => H (swapFin2 j)) (swapFin2 i) H' := by
    ext j g
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp
  rw [hupd]
  have h := hIC (fun j => H (swapFin2 j)) (swapFin2 i) H'
  simpa using h

private theorem swapMech_ef1 {m : ℕ} {q p : ℝ} {M : Mechanism 2 m}
    (hEF1 : ∀ H, EF1 q p H (M H)) : ∀ H, EF1 q p H (swapMech M H) := by
  intro H i j
  rw [bundle_swapMech, bundle_swapMech]
  have h := hEF1 (fun k => H (swapFin2 k)) (swapFin2 i) (swapFin2 j)
  simpa using h

private theorem swapMech_neutral {m : ℕ} {q p : ℝ} {M : Mechanism 2 m}
    (hUN : UtilityNeutral q p M) : UtilityNeutral q p (swapMech M) := by
  intro H H' hdc
  have hdc' : DemandCounts (fun i => H (swapFin2 i)) = DemandCounts (fun i => H' (swapFin2 i)) := by
    simp only [DemandCounts, swapFin2_zero, swapFin2_one, Finset.inter_comm] at hdc ⊢
    rcases Prod.mk.inj hdc with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext h2 (Prod.ext h1 h3)
  have h := hUN (fun i => H (swapFin2 i)) (fun i => H' (swapFin2 i)) hdc'
  unfold agentUtil at h ⊢
  rw [bundle_swapMech, bundle_swapMech, bundle_swapMech, bundle_swapMech]
  simpa using And.intro h.2 h.1

/-- Helper: under `EF1` with `q ≤ p`, erasing any single good drops bundle value by at most `p`,
    so `v(S) - p ≤ v(T)` whenever `S` and `T` are the bundles of `j` and `i`. -/
private theorem ef1_sub_p_le {m : ℕ} {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    {H : Profile 2 m} {A : Allocation 2 m} (hEF1 : EF1 q p H A) (i j : Fin 2) :
    bundleVal q p (H i) (bundle A j) - p ≤ bundleVal q p (H i) (bundle A i) := by
  rcases hEF1 i j with hle | ⟨g, hg, herase⟩
  · linarith
  · rw [bundleVal_erase q p (H i) (bundle A j) hg] at herase
    have hitem : itemVal q p (H i) g ≤ p := itemVal_le_p (le_of_lt hqp) (H i) g
    linarith

private theorem card_inter_add_card_inter_compl {m : ℕ} (A : Allocation 2 m) (S : Finset (Fin m)) :
    (bundle A 0 ∩ S).card + (bundle A 1 ∩ S).card = S.card := by
  have hdisj : Disjoint (bundle A 0 ∩ S) (bundle A 1 ∩ S) :=
    (bundle_disjoint A (by decide : (0 : Fin 2) ≠ 1)).mono Finset.inter_subset_left
      Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext g
  simp only [Finset.mem_union, Finset.mem_inter, mem_bundle_iff]
  constructor
  · rintro (⟨_, hg⟩ | ⟨_, hg⟩) <;> exact hg
  · intro hg
    rcases fin2_eq_zero_or_one (A g) with h | h
    · exact Or.inl ⟨h, hg⟩
    · exact Or.inr ⟨h, hg⟩

private theorem bundleVal_ge_of_inter_card {m : ℕ} (q p : ℝ) (hq : 0 < q)
    (H S : Finset (Fin m)) :
    ((S ∩ H).card : ℝ) * p ≤ bundleVal q p H S := by
  rw [bundleVal_eq]
  have hle : ((S ∩ H).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast card_inter_le_card_bundle H S
  nlinarith

private theorem bundleVal_le_of_inter_card_le {m : ℕ} {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    (H S : Finset (Fin m)) {k : ℕ} (hk : (S ∩ H).card ≤ k) :
    bundleVal q p H S ≤ (k : ℝ) * p + ((m - H.card : ℕ) : ℝ) * q := by
  rw [bundleVal_eq]
  have hsdiff : S.card = (S ∩ H).card + (S \ H).card := by
    have h := Finset.card_inter_add_card_sdiff S H
    omega
  have hsdiff_le : (S \ H).card ≤ m - H.card := by
    have hsub : S \ H ⊆ Finset.univ \ H := Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl H)
    have hc := Finset.card_le_card hsub
    have hu : (Finset.univ \ H).card = m - H.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hS : (S.card : ℝ) = ((S ∩ H).card : ℝ) + ((S \ H).card : ℝ) := by exact_mod_cast hsdiff
  have h1 : ((S ∩ H).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : ((S \ H).card : ℝ) ≤ ((m - H.card : ℕ) : ℝ) := by exact_mod_cast hsdiff_le
  nlinarith

/-- Core impossibility under the WLOG assumption that at `H = {0, 1, 2}` agent `0` receives
    `2` items from `H`. -/
private theorem impossibility_aux {q p : ℝ} (hq : 0 < q) (h2qp : 2 * q < p)
    (M : Mechanism 2 4) (hIC : Truthful q p M) (hEF1 : ∀ H, EF1 q p H (M H))
    (hUN : UtilityNeutral q p M)
    (h2 : (bundle (M (mkProf2 ({0, 1, 2} : Finset (Fin 4)) {0, 1, 2})) 0 ∩ {0, 1, 2}).card = 2) :
    False := by
  have hqp : q < p := by linarith
  let H3 : Finset (Fin 4) := {0, 1, 2}
  let P3 : Profile 2 4 := mkProf2 H3 H3
  let A := M P3
  have hH3card : H3.card = 3 := by decide
  have h3notH3 : (3 : Fin 4) ∉ H3 := by decide
  -- Step 1: Identify A_0 = {a, b} ⊂ H3 and A_1 = {c, 3}
  have hA1H3 : (bundle A 1 ∩ H3).card = 1 := by
    have hsum := card_inter_add_card_inter_compl A H3
    change (bundle A 0 ∩ H3).card = 2 at h2
    omega
  have h3notA0 : (3 : Fin 4) ∉ bundle A 0 := by
    intro h3in
    have hA0sub : bundle A 0 ∩ H3 ⊆ bundle A 0 := Finset.inter_subset_left
    have h3notInter : (3 : Fin 4) ∉ bundle A 0 ∩ H3 := fun h => h3notH3 (Finset.mem_inter.mp h).2
    have hA0card : 3 ≤ (bundle A 0).card := by
      have hsub : insert (3 : Fin 4) (bundle A 0 ∩ H3) ⊆ bundle A 0 :=
        Finset.insert_subset_iff.mpr ⟨h3in, hA0sub⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h3notInter] at hc
      change (bundle A 0 ∩ H3).card = 2 at h2
      omega
    have hA1card : (bundle A 1).card ≤ 1 := by
      have htot := card_bundle0_add_card_bundle1 A
      omega
    have hA1eq : (bundle A 1).card = 1 := by
      have hle := card_inter_le_card_bundle H3 (bundle A 1)
      omega
    have hv1A0 : 2 * p + q ≤ bundleVal q p H3 (bundle A 0) := by
      rw [bundleVal_eq]
      change (bundle A 0 ∩ H3).card = 2 at h2
      have hc0 : (3 : ℝ) ≤ ((bundle A 0).card : ℝ) := by exact_mod_cast hA0card
      rw [h2]
      push_cast
      nlinarith
    have hv1A1 : bundleVal q p H3 (bundle A 1) = p := by
      rw [bundleVal_eq, hA1eq, hA1H3]
      push_cast
      ring
    have hef := ef1_sub_p_le hq hqp (hEF1 P3) 1 0
    simp only [P3, mkProf2_one] at hef
    linarith
  have h3inA1 : (3 : Fin 4) ∈ bundle A 1 := by
    rw [bundle1_eq_compl, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ 3, h3notA0⟩
  have hA0subH3 : bundle A 0 ⊆ H3 := by
    intro g hg
    by_contra hnot
    have hg3 : g = 3 := by
      have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact (hnot (by decide)).elim
      · exact (hnot (by decide)).elim
      · exact (hnot (by decide)).elim
      · rfl
    subst hg3
    exact h3notA0 hg
  have hA0card : (bundle A 0).card = 2 := by
    rw [← Finset.inter_eq_left.mpr hA0subH3]
    exact h2
  -- Extract distinct a, b, c ∈ H3 with A_0 = {a, b} and A_1 = {c, 3}
  have hA1H3_card : (H3 \ bundle A 0).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA0subH3, hH3card, hA0card]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hA1H3_card
  have hc_mem_sdiff : c ∈ H3 \ bundle A 0 := by rw [hc_eq]; exact Finset.mem_singleton_self c
  have hcH3 : c ∈ H3 := (Finset.mem_sdiff.mp hc_mem_sdiff).1
  have hcnotA0 : c ∉ bundle A 0 := (Finset.mem_sdiff.mp hc_mem_sdiff).2
  have hcne3 : c ≠ 3 := fun h => h3notH3 (h ▸ hcH3)
  have hA0_ne : (bundle A 0).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haA0⟩ := hA0_ne
  have haH3 : a ∈ H3 := hA0subH3 haA0
  have hane3 : a ≠ 3 := fun h => h3notH3 (h ▸ haH3)
  have hanec : a ≠ c := fun h => hcnotA0 (h ▸ haA0)
  have hA0_erase_card : ((bundle A 0).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem haA0, hA0card]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hA0_erase_card
  have hb_mem_erase : b ∈ (bundle A 0).erase a := by rw [hb_eq]; exact Finset.mem_singleton_self b
  have hbnea : b ≠ a := (Finset.mem_erase.mp hb_mem_erase).1
  have hbA0 : b ∈ bundle A 0 := (Finset.mem_erase.mp hb_mem_erase).2
  have hbH3 : b ∈ H3 := hA0subH3 hbA0
  have hbne3 : b ≠ 3 := fun h => h3notH3 (h ▸ hbH3)
  have hbnec : b ≠ c := fun h => hcnotA0 (h ▸ hbA0)
  have hA0_eq : bundle A 0 = ({a, b} : Finset (Fin 4)) := by
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hg
      by_cases hga : g = a
      · exact Or.inl hga
      · right
        have hmem : g ∈ (bundle A 0).erase a := Finset.mem_erase.mpr ⟨hga, hg⟩
        rw [hb_eq] at hmem
        exact Finset.mem_singleton.mp hmem
    · rintro (rfl | rfl)
      · exact haA0
      · exact hbA0
  have hA1_eq : bundle A 1 = ({c, 3} : Finset (Fin 4)) := by
    ext g
    rw [bundle1_eq_compl, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hgnot
      by_cases hg3 : g = 3
      · exact Or.inr hg3
      · left
        have hgH3 : g ∈ H3 := by
          have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · exact (hg3 rfl).elim
        have hmem : g ∈ H3 \ bundle A 0 := Finset.mem_sdiff.mpr ⟨hgH3, hgnot⟩
        rw [hc_eq] at hmem
        exact Finset.mem_singleton.mp hmem
    · rintro (rfl | rfl)
      · exact hcnotA0
      · exact h3notA0
  have hH3_eq : H3 = ({a, b, c} : Finset (Fin 4)) := by
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hg
      by_cases hgA0 : g ∈ bundle A 0
      · rw [hA0_eq] at hgA0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hgA0
        rcases hgA0 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hmem : g ∈ H3 \ bundle A 0 := Finset.mem_sdiff.mpr ⟨hg, hgA0⟩
        rw [hc_eq] at hmem
        exact Or.inr (Or.inr (Finset.mem_singleton.mp hmem))
    · rintro (rfl | rfl | rfl)
      · exact haH3
      · exact hbH3
      · exact hcH3

  -- Step 2: Analyze P_ab_H = ({a, b}, H3) (Venn counts (0, 1, 2))
  let Sab : Finset (Fin 4) := {a, b}
  let PabH : Profile 2 4 := mkProf2 Sab H3
  let A' := M PabH
  have hSab_card : Sab.card = 2 := Finset.card_pair hbnea.symm
  have hIC0_ab : 2 * p ≤ bundleVal q p Sab (bundle A' 0) := by
    have h := hIC PabH 0 H3
    simp only [PabH, update_mkProf2_zero, mkProf2_zero] at h
    have hv : bundleVal q p Sab (bundle A 0) = 2 * p := by
      rw [hA0_eq]
      change bundleVal q p Sab Sab = 2 * p
      rw [bundleVal_eq, Finset.inter_self, hSab_card]
      push_cast
      ring
    exact hv ▸ h
  have hSab_sub_A'0 : Sab ⊆ bundle A' 0 := by
    have hcard_ge2 : 2 ≤ (bundle A' 0 ∩ Sab).card := by
      by_contra hlt
      have hle1 : (bundle A' 0 ∩ Sab).card ≤ 1 := by omega
      have hup := bundleVal_le_of_inter_card_le hq hqp Sab (bundle A' 0) hle1
      rw [hSab_card] at hup
      norm_num at hup
      linarith
    have hle : (bundle A' 0 ∩ Sab).card ≤ Sab.card := Finset.card_le_card Finset.inter_subset_right
    have heq : (bundle A' 0 ∩ Sab).card = Sab.card := by omega
    have hinter : bundle A' 0 ∩ Sab = Sab := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    intro g hg
    rw [← hinter] at hg
    exact (Finset.mem_inter.mp hg).1
  have hcnotA'0 : c ∉ bundle A' 0 := by
    intro hcin
    have hH3sub : H3 ⊆ bundle A' 0 := by
      rw [hH3_eq]
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact hSab_sub_A'0 (by simp [Sab])
      · exact hSab_sub_A'0 (by simp [Sab])
      · exact hcin
    have hv0 : 3 * p ≤ bundleVal q p H3 (bundle A' 0) := by
      have hge := bundleVal_ge_of_inter_card q p hq H3 (bundle A' 0)
      rw [Finset.inter_eq_right.mpr hH3sub, hH3card] at hge
      push_cast at hge
      exact hge
    have hA'1sub3 : bundle A' 1 ⊆ ({3} : Finset (Fin 4)) := by
      intro g hg
      rw [bundle1_eq_compl, Finset.mem_sdiff] at hg
      rw [Finset.mem_singleton]
      by_contra hgne3
      have hgH3 : g ∈ H3 := by
        have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact (hgne3 rfl).elim
      exact hg.2 (hH3sub hgH3)
    have hA'1_inter : bundle A' 1 ∩ H3 = ∅ := by
      ext g
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hg1 hgH3
      have hg3 : g = 3 := Finset.mem_singleton.mp (hA'1sub3 hg1)
      exact h3notH3 (hg3 ▸ hgH3)
    have hA'1_card : (bundle A' 1).card ≤ 1 := by
      have h := Finset.card_le_card hA'1sub3
      simpa using h
    have hv1 : bundleVal q p H3 (bundle A' 1) ≤ q := by
      rw [bundleVal_eq, hA'1_inter, Finset.card_empty]
      have hc : ((bundle A' 1).card : ℝ) ≤ 1 := by exact_mod_cast hA'1_card
      push_cast
      nlinarith
    have hef := ef1_sub_p_le hq hqp (hEF1 PabH) 1 0
    simp only [PabH, mkProf2_one] at hef
    linarith
  have h3notA'0 : (3 : Fin 4) ∉ bundle A' 0 := by
    intro h3in
    have hA'0_eq : bundle A' 0 = ({a, b, 3} : Finset (Fin 4)) := by
      ext g
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hg
        have : g ∈ H3 ∨ g = 3 := by
          have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inr rfl
        rcases this with hgH3 | rfl
        · rw [hH3_eq] at hgH3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hgH3
          rcases hgH3 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hcnotA'0 hg).elim
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact hSab_sub_A'0 (by simp [Sab])
        · exact hSab_sub_A'0 (by simp [Sab])
        · exact h3in
    have hA'1_eq : bundle A' 1 = ({c} : Finset (Fin 4)) := by
      ext g
      rw [bundle1_eq_compl, Finset.mem_sdiff, hA'0_eq]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hga, hgb, hg3⟩
        have hgH3 : g ∈ H3 := by
          have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · exact (hg3 rfl).elim
        rw [hH3_eq] at hgH3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hgH3
        rcases hgH3 with rfl | rfl | rfl
        · exact (hga rfl).elim
        · exact (hgb rfl).elim
        · rfl
      · rintro rfl
        exact ⟨hanec.symm, hbnec.symm, hcne3⟩
    have hv0 : bundleVal q p H3 (bundle A' 0) = 2 * p + q := by
      rw [hA'0_eq, bundleVal_eq]
      have hcard3 : ({a, b, (3 : Fin 4)} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbne3]
        · simp [hbnea.symm, hane3]
      have hinter : ({a, b, (3 : Fin 4)} : Finset (Fin 4)) ∩ H3 = {a, b} := by
        ext g
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hgH3⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (h3notH3 hgH3).elim
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, haH3⟩
          · exact ⟨Or.inr (Or.inl rfl), hbH3⟩
      rw [hcard3, hinter, Finset.card_pair hbnea.symm]
      push_cast
      ring
    have hv1 : bundleVal q p H3 (bundle A' 1) = p := by
      rw [hA'1_eq, bundleVal_eq, Finset.card_singleton]
      have hinter : ({c} : Finset (Fin 4)) ∩ H3 = {c} :=
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hcH3)
      rw [hinter, Finset.card_singleton]
      push_cast
      ring
    have hef := ef1_sub_p_le hq hqp (hEF1 PabH) 1 0
    simp only [PabH, mkProf2_one] at hef
    linarith
  have hA'1_eq : bundle A' 1 = ({c, 3} : Finset (Fin 4)) := by
    ext g
    rw [bundle1_eq_compl, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hgnot
      by_cases hg3 : g = 3
      · exact Or.inr hg3
      · left
        have hgH3 : g ∈ H3 := by
          have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · exact (hg3 rfl).elim
        rw [hH3_eq] at hgH3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hgH3
        rcases hgH3 with rfl | rfl | rfl
        · exact (hgnot (hSab_sub_A'0 (by simp [Sab]))).elim
        · exact (hgnot (hSab_sub_A'0 (by simp [Sab]))).elim
        · rfl
    · rintro (rfl | rfl)
      · exact hcnotA'0
      · exact h3notA'0
  have hu1_PabH : agentUtil q p PabH A' 1 = p + q := by
    unfold agentUtil
    simp only [PabH, mkProf2_one]
    rw [hA'1_eq, bundleVal_eq, Finset.card_pair hcne3]
    have hinter : ({c, (3 : Fin 4)} : Finset (Fin 4)) ∩ H3 = {c} := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hgH3⟩
        · rfl
        · exact (h3notH3 hgH3).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hcH3⟩
    rw [hinter, Finset.card_singleton]
    push_cast
    ring
  have hDC_PabH : DemandCounts PabH = (0, 1, 2) := by
    unfold DemandCounts
    simp only [PabH, mkProf2_zero, mkProf2_one]
    have hsub : Sab ⊆ H3 := by
      intro g hg
      simp only [Sab, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact haH3
      · exact hbH3
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hH3card, hSab_card]

  -- Step 3: Analyze S = {a, c} at (S, S), (S, H3), and (S, {a, c, 3})
  let Sac : Finset (Fin 4) := {a, c}
  let PSS : Profile 2 4 := mkProf2 Sac Sac
  let B := M PSS
  have hSac_card : Sac.card = 2 := Finset.card_pair hanec
  have hbnotSac : b ∉ Sac := by simp [Sac, hbnea, hbnec]
  have h3notSac : (3 : Fin 4) ∉ Sac := by simp [Sac, hane3.symm, hcne3.symm]
  -- EF1 at (S, S) implies both agents receive at least one item from S
  have hB1S_pos : 1 ≤ (bundle B 1 ∩ Sac).card := by
    by_contra hlt
    have hzero : (bundle B 1 ∩ Sac).card = 0 := by omega
    have hB0S : (bundle B 0 ∩ Sac).card = 2 := by
      have hsum := card_inter_add_card_inter_compl B Sac
      omega
    have hv0 : 2 * p ≤ bundleVal q p Sac (bundle B 0) := by
      have hge := bundleVal_ge_of_inter_card q p hq Sac (bundle B 0)
      rw [hB0S] at hge
      push_cast at hge
      exact hge
    have hv1 : bundleVal q p Sac (bundle B 1) ≤ 2 * q := by
      have hup := bundleVal_le_of_inter_card_le hq hqp Sac (bundle B 1) (le_of_eq hzero)
      rw [hSac_card] at hup
      norm_num at hup
      exact hup
    have hef := ef1_sub_p_le hq hqp (hEF1 PSS) 1 0
    simp only [PSS, mkProf2_one] at hef
    linarith
  have hB0S_pos : 1 ≤ (bundle B 0 ∩ Sac).card := by
    by_contra hlt
    have hzero : (bundle B 0 ∩ Sac).card = 0 := by omega
    have hB1S : (bundle B 1 ∩ Sac).card = 2 := by
      have hsum := card_inter_add_card_inter_compl B Sac
      omega
    have hv1 : 2 * p ≤ bundleVal q p Sac (bundle B 1) := by
      have hge := bundleVal_ge_of_inter_card q p hq Sac (bundle B 1)
      rw [hB1S] at hge
      push_cast at hge
      exact hge
    have hv0 : bundleVal q p Sac (bundle B 0) ≤ 2 * q := by
      have hup := bundleVal_le_of_inter_card_le hq hqp Sac (bundle B 0) (le_of_eq hzero)
      rw [hSac_card] at hup
      norm_num at hup
      exact hup
    have hef := ef1_sub_p_le hq hqp (hEF1 PSS) 0 1
    simp only [PSS, mkProf2_zero] at hef
    linarith
  -- Neutrality + Truthfulness at (S, H3) forces b ∉ B_1
  let PSH : Profile 2 4 := mkProf2 Sac H3
  have hDC_PSH : DemandCounts PSH = DemandCounts PabH := by
    rw [hDC_PabH]
    unfold DemandCounts
    simp only [PSH, mkProf2_zero, mkProf2_one]
    have hsub : Sac ⊆ H3 := by
      intro g hg
      simp only [Sac, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact haH3
      · exact hcH3
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hH3card, hSac_card]
  have hu1_PSH : agentUtil q p PSH (M PSH) 1 = p + q := by
    have h := (hUN PSH PabH hDC_PSH).2
    linarith
  have hbnotB1 : b ∉ bundle B 1 := by
    intro hbin
    have hIC1 := hIC PSH 1 Sac
    simp only [PSH, update_mkProf2_one, mkProf2_one] at hIC1
    have hle : bundleVal q p H3 (bundle B 1) ≤ p + q := by
      change bundleVal q p H3 (bundle B 1) ≤ agentUtil q p PSH (M PSH) 1 at hIC1
      linarith
    have hsub : insert b (bundle B 1 ∩ Sac) ⊆ bundle B 1 ∩ H3 := by
      rw [Finset.insert_subset_iff]
      refine ⟨Finset.mem_inter.mpr ⟨hbin, hbH3⟩, ?_⟩
      intro g hg
      rw [Finset.mem_inter] at hg ⊢
      refine ⟨hg.1, ?_⟩
      simp only [Sac, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg.2 with rfl | rfl
      · exact haH3
      · exact hcH3
    have hbnotInter : b ∉ bundle B 1 ∩ Sac := fun h => hbnotSac (Finset.mem_inter.mp h).2
    have hcard2 : 2 ≤ (bundle B 1 ∩ H3).card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hbnotInter] at hc
      omega
    have hge := bundleVal_ge_of_inter_card q p hq H3 (bundle B 1)
    have hcR : (2 : ℝ) ≤ ((bundle B 1 ∩ H3).card : ℝ) := by exact_mod_cast hcard2
    nlinarith
  have hbinB0 : b ∈ bundle B 0 := by
    by_contra hnot
    have h1 : b ∈ bundle B 1 := by
      rw [bundle1_eq_compl, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ b, hnot⟩
    exact hbnotB1 h1
  -- Neutrality + Truthfulness at (S, {a, c, 3}) forces 3 ∉ B_1
  let H3' : Finset (Fin 4) := insert 3 Sac
  let PS3 : Profile 2 4 := mkProf2 Sac H3'
  have hH3'card : H3'.card = 3 := by
    rw [Finset.card_insert_of_notMem h3notSac, hSac_card]
  have hDC_PS3 : DemandCounts PS3 = DemandCounts PabH := by
    rw [hDC_PabH]
    unfold DemandCounts
    simp only [PS3, mkProf2_zero, mkProf2_one]
    have hsub : Sac ⊆ H3' := Finset.subset_insert 3 Sac
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hH3'card, hSac_card]
  have hu1_PS3 : agentUtil q p PS3 (M PS3) 1 = p + q := by
    have h := (hUN PS3 PabH hDC_PS3).2
    linarith
  have h3notB1 : (3 : Fin 4) ∉ bundle B 1 := by
    intro h3in
    have hIC1 := hIC PS3 1 Sac
    simp only [PS3, update_mkProf2_one, mkProf2_one] at hIC1
    have hle : bundleVal q p H3' (bundle B 1) ≤ p + q := by
      change bundleVal q p H3' (bundle B 1) ≤ agentUtil q p PS3 (M PS3) 1 at hIC1
      linarith
    have hsub : insert (3 : Fin 4) (bundle B 1 ∩ Sac) ⊆ bundle B 1 ∩ H3' := by
      rw [Finset.insert_subset_iff]
      refine ⟨Finset.mem_inter.mpr ⟨h3in, Finset.mem_insert_self 3 Sac⟩, ?_⟩
      exact Finset.inter_subset_inter_left (Finset.subset_insert 3 Sac)
    have h3notInter : (3 : Fin 4) ∉ bundle B 1 ∩ Sac := fun h => h3notSac (Finset.mem_inter.mp h).2
    have hcard2 : 2 ≤ (bundle B 1 ∩ H3').card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h3notInter] at hc
      omega
    have hge := bundleVal_ge_of_inter_card q p hq H3' (bundle B 1)
    have hcR : (2 : ℝ) ≤ ((bundle B 1 ∩ H3').card : ℝ) := by exact_mod_cast hcard2
    nlinarith
  have h3inB0 : (3 : Fin 4) ∈ bundle B 0 := by
    by_contra hnot
    have h1 : (3 : Fin 4) ∈ bundle B 1 := by
      rw [bundle1_eq_compl, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ 3, hnot⟩
    exact h3notB1 h1
  -- Hence B_0 contains b, 3, and at least one element of S, giving v_0(H3; B_0) ≥ 2p + q
  have hB0_H3_ge2 : 2 ≤ (bundle B 0 ∩ H3).card := by
    have hsub : insert b (bundle B 0 ∩ Sac) ⊆ bundle B 0 ∩ H3 := by
      rw [Finset.insert_subset_iff]
      refine ⟨Finset.mem_inter.mpr ⟨hbinB0, hbH3⟩, ?_⟩
      intro g hg
      rw [Finset.mem_inter] at hg ⊢
      refine ⟨hg.1, ?_⟩
      simp only [Sac, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg.2 with rfl | rfl
      · exact haH3
      · exact hcH3
    have hbnotInter : b ∉ bundle B 0 ∩ Sac := fun h => hbnotSac (Finset.mem_inter.mp h).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hbnotInter] at hc
    omega
  have hB0_card_ge : (bundle B 0 ∩ H3).card + 1 ≤ (bundle B 0).card := by
    have hsub : insert (3 : Fin 4) (bundle B 0 ∩ H3) ⊆ bundle B 0 :=
      Finset.insert_subset_iff.mpr ⟨h3inB0, Finset.inter_subset_left⟩
    have h3notInter : (3 : Fin 4) ∉ bundle B 0 ∩ H3 := fun h => h3notH3 (Finset.mem_inter.mp h).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h3notInter] at hc
    exact hc
  have hv0_B0 : 2 * p + q ≤ bundleVal q p H3 (bundle B 0) := by
    rw [bundleVal_eq]
    have h1 : (2 : ℝ) ≤ ((bundle B 0 ∩ H3).card : ℝ) := by exact_mod_cast hB0_H3_ge2
    have h2 : ((bundle B 0 ∩ H3).card : ℝ) + 1 ≤ ((bundle B 0).card : ℝ) := by
      exact_mod_cast hB0_card_ge
    nlinarith

  -- Step 4: Welfare sum contradiction at (H3, S)
  let PHS : Profile 2 4 := mkProf2 H3 Sac
  let C := M PHS
  have hC0 : 2 * p + q ≤ agentUtil q p PHS C 0 := by
    have h := hIC PHS 0 Sac
    simp only [PHS, update_mkProf2_zero, mkProf2_zero] at h
    unfold agentUtil
    simp only [PHS, mkProf2_zero]
    linarith
  have hC1 : p + q ≤ agentUtil q p PHS C 1 := by
    have h := hIC PHS 1 H3
    simp only [PHS, update_mkProf2_one, mkProf2_one] at h
    have hv : bundleVal q p Sac (bundle A 1) = p + q := by
      rw [hA1_eq, bundleVal_eq, Finset.card_pair hcne3]
      have hinter : ({c, (3 : Fin 4)} : Finset (Fin 4)) ∩ Sac = {c} := by
        ext g
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Sac]
        constructor
        · rintro ⟨rfl | rfl, hmem⟩
          · rfl
          · exfalso
            rcases hmem with h3a | h3c
            · exact hane3 h3a.symm
            · exact hcne3 h3c.symm
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inr rfl⟩
      rw [hinter, Finset.card_singleton]
      push_cast
      ring
    unfold agentUtil
    simp only [PHS, mkProf2_one]
    linarith
  have hsum := sum_agentUtil_n2 q p PHS C
  have hle_union := sum_high_n2_le_union PHS C
  have hunion : PHS 0 ∪ PHS 1 = H3 := by
    simp only [PHS, mkProf2_zero, mkProf2_one]
    apply Finset.union_eq_left.mpr
    intro g hg
    simp only [Sac, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact haH3
    · exact hcH3
  rw [hunion, hH3card] at hle_union
  have hle_unionR : (((bundle C 0 ∩ PHS 0).card + (bundle C 1 ∩ PHS 1).card : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast hle_union
  norm_num at hsum
  push_cast at hle_unionR
  nlinarith

/-- Stronger impossibility theorem without Pareto optimality: for `n = 2`, `m = 4`, and every
    real `0 < q` and `2 * q < p`, no deterministic mechanism satisfies `Truthful`, `EF1`, and
    `UtilityNeutral`. -/
theorem utility_neutral_impossibility_n2_m4_no_po :
    ∀ (q p : ℝ), 0 < q → 2 * q < p →
      ∀ (M : Mechanism 2 4),
        Truthful q p M →
        (∀ H, EF1 q p H (M H)) →
        ¬ UtilityNeutral q p M := by
  intro q p hq h2qp M hIC hEF1 hUN
  have hqp : q < p := by linarith
  let H3 : Finset (Fin 4) := {0, 1, 2}
  let P3 : Profile 2 4 := mkProf2 H3 H3
  have hH3card : H3.card = 3 := by decide
  have hsum := card_inter_add_card_inter_compl (M P3) H3
  rw [hH3card] at hsum
  have h0pos : 1 ≤ (bundle (M P3) 0 ∩ H3).card := by
    by_contra hlt
    have h0z : (bundle (M P3) 0 ∩ H3).card = 0 := by omega
    have h1three : (bundle (M P3) 1 ∩ H3).card = 3 := by omega
    have hv1 : 3 * p ≤ bundleVal q p H3 (bundle (M P3) 1) := by
      have hge := bundleVal_ge_of_inter_card q p hq H3 (bundle (M P3) 1)
      rw [h1three] at hge
      push_cast at hge
      exact hge
    have hv0 : bundleVal q p H3 (bundle (M P3) 0) ≤ q := by
      have hup := bundleVal_le_of_inter_card_le hq hqp H3 (bundle (M P3) 0) (le_of_eq h0z)
      rw [hH3card] at hup
      norm_num at hup
      exact hup
    have hef := ef1_sub_p_le hq hqp (hEF1 P3) 0 1
    simp only [P3, mkProf2_zero] at hef
    linarith
  have h1pos : 1 ≤ (bundle (M P3) 1 ∩ H3).card := by
    by_contra hlt
    have h1z : (bundle (M P3) 1 ∩ H3).card = 0 := by omega
    have h0three : (bundle (M P3) 0 ∩ H3).card = 3 := by omega
    have hv0 : 3 * p ≤ bundleVal q p H3 (bundle (M P3) 0) := by
      have hge := bundleVal_ge_of_inter_card q p hq H3 (bundle (M P3) 0)
      rw [h0three] at hge
      push_cast at hge
      exact hge
    have hv1 : bundleVal q p H3 (bundle (M P3) 1) ≤ q := by
      have hup := bundleVal_le_of_inter_card_le hq hqp H3 (bundle (M P3) 1) (le_of_eq h1z)
      rw [hH3card] at hup
      norm_num at hup
      exact hup
    have hef := ef1_sub_p_le hq hqp (hEF1 P3) 1 0
    simp only [P3, mkProf2_one] at hef
    linarith
  have hcases : (bundle (M P3) 0 ∩ H3).card = 2 ∨ (bundle (M P3) 1 ∩ H3).card = 2 := by omega
  rcases hcases with h2 | h2
  · exact impossibility_aux hq h2qp M hIC hEF1 hUN h2
  · apply impossibility_aux hq h2qp (swapMech M)
      (swapMech_truthful hIC) (swapMech_ef1 hEF1) (swapMech_neutral hUN)
    have hP3_sym : (fun i => P3 (swapFin2 i)) = P3 := by
      ext i g
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
    change (bundle (swapMech M P3) 0 ∩ H3).card = 2
    rw [bundle_swapMech, swapFin2_zero, hP3_sym]
    exact h2

/-- Main impossibility theorem: for `n = 2`, `m = 4`, and every real `0 < q` and `2 * q < p`,
    there is no deterministic mechanism satisfying `Truthful`, `EF1`, `ParetoOptimal`, and
    `UtilityNeutral`. -/
theorem utility_neutral_impossibility_n2_m4_proof :
    ∀ (q p : ℝ), 0 < q → 2 * q < p →
      ∀ (M : Mechanism 2 4),
        Truthful q p M →
        (∀ H, EF1 q p H (M H)) →
        (∀ H, ParetoOptimal q p H (M H)) →
        ¬ UtilityNeutral q p M :=
  fun q p hq h2qp M hIC hEF1 _hPO =>
    utility_neutral_impossibility_n2_m4_no_po q p hq h2qp M hIC hEF1

end BivaluedEF1PO
