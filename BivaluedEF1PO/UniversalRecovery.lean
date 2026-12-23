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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal and high-ratio recovery mechanisms

This module proves three recovery theorems complementing the utility-neutrality impossibility:

1. `pair_split_swap_universal_n2_m4_proof`: Explicit non-neutral Pair-Split + 1-for-1 Pareto-Swap
   deterministic mechanism at `n = 2, m = 4`, verified `Truthful ∧ EF1 ∧ ParetoOptimal`
   simultaneously for all real `0 < q < p` (no `native_decide`).
2. `balanced_high_ratio_recovery_proof`: For `n = 2`, `m = 2 * k` (`k ≥ 1`), explicit balanced
   lexicographic allocation is `Truthful ∧ EF1 ∧ ParetoOptimal ∧ UtilityNeutral` whenever
   `(k - 1) * p ≤ k * q` (matching the exact `q / p = 1 / 2` phase boundary at `k = 2`).
3. `serial_quota_universal_m_le_succ_n_proof`: For all `n ≥ 1` and `m ≤ n + 1`, lexicographic
   fixed-quota maximization with quotas `(1, ..., 1, 0, ..., 0)` (for `m ≤ n`) or `(1, ..., 1, 2)`
   (for `m = n + 1`) is `Truthful ∧ EF1 ∧ ParetoOptimal` simultaneously for all real `0 < q < p`.
-/

@[expose] public section

namespace BivaluedEF1PO

/-! ### Part 1: Explicit non-neutral Pair-Split + Pareto-Swap at n = 2, m = 4 -/

section PairSplitM4

/-- Four-bit mask representing a subset of `Fin 4` as pure booleans for fast kernel reduction. -/
private structure B4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq

private def B4.get (x : B4) (g : Fin 4) : Bool :=
  match g.val with
  | 0 => x.b0
  | 1 => x.b1
  | 2 => x.b2
  | _ => x.b3

private def B4.not (x : B4) : B4 :=
  ⟨!x.b0, !x.b1, !x.b2, !x.b3⟩

private def B4.and (x y : B4) : B4 :=
  ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2, x.b3 && y.b3⟩

private def B4.sdiff (x y : B4) : B4 :=
  x.and y.not

private def B4.subset (x y : B4) : Bool :=
  (!x.b0 || y.b0) && (!x.b1 || y.b1) && (!x.b2 || y.b2) && (!x.b3 || y.b3)

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def B4.pop (x : B4) : Nat :=
  b2n x.b0 + b2n x.b1 + b2n x.b2 + b2n x.b3

private def B4.firstBit (x : B4) : Option (Fin 4) :=
  if x.b0 then some 0
  else if x.b1 then some 1
  else if x.b2 then some 2
  else if x.b3 then some 3
  else none

private def B4.set (x : B4) (g : Fin 4) (v : Bool) : B4 :=
  match g.val with
  | 0 => { x with b0 := v }
  | 1 => { x with b1 := v }
  | 2 => { x with b2 := v }
  | _ => { x with b3 := v }

/-- Phase 1 (Pair-Split): pair `{0, 1}` uses agent 0 priority; pair `{2, 3}` uses agent 1 priority. -/
private def pairSplitInit (r0 r1 : B4) : B4 :=
  let s01NormW := b2n r0.b0 + b2n r1.b1
  let s01SwapW := b2n r0.b1 + b2n r1.b0
  let pick0 : Bool :=
    s01NormW > s01SwapW || (s01NormW == s01SwapW && b2n r0.b0 >= b2n r0.b1)
  let s23NormW := b2n r0.b2 + b2n r1.b3
  let s23SwapW := b2n r0.b3 + b2n r1.b2
  let pick2 : Bool :=
    s23NormW > s23SwapW || (s23NormW == s23SwapW && b2n r1.b3 >= b2n r1.b2)
  ⟨pick0, !pick0, pick2, !pick2⟩

private def trySwapMask (a0 m0 m1 : B4) : Option B4 :=
  match m0.firstBit, m1.firstBit with
  | some g, some h => some ((a0.set g false).set h true)
  | _, _ => none

/-- Single 1-for-1 Pareto-improving swap step in fixed deterministic priority order. -/
private def paretoSwapStep (r0 r1 a0 : B4) : B4 :=
  let a1 := a0.not
  let nr0 := r0.not
  let nr1 := r1.not
  let candidates : List (B4 × B4) :=
    [ (a0.and (nr0.and r1), a1.and (r0.and nr1))
    , (a0.and (nr0.and nr1), a1.and (r0.and nr1))
    , (a0.and (nr0.and r1), a1.and (r0.and r1))
    , (a0.and (nr0.and r1), a1.and (nr0.and nr1))
    , (a0.and (r0.and r1), a1.and (r0.and nr1)) ]
  match candidates.findSome? fun (m0, m1) => trySwapMask a0 m0 m1 with
  | some a0' => a0'
  | none => a0

/-- Explicit universal Pair-Split + 1-for-1 Pareto-Swap allocation on `B4`. -/
private def pairSplitSwapB4 (r0 r1 : B4) : B4 :=
  let s0 := pairSplitInit r0 r1
  let s1 := paretoSwapStep r0 r1 s0
  paretoSwapStep r0 r1 s1

private def allB4 : List B4 :=
  [false, true].flatMap fun b0 =>
    [false, true].flatMap fun b1 =>
      [false, true].flatMap fun b2 =>
        [false, true].map fun b3 => ⟨b0, b1, b2, b3⟩

private theorem mem_allB4 (x : B4) : x ∈ allB4 := by
  cases x with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private def checkRow4 (r0 r1 : B4) : Bool :=
  let a0 := pairSplitSwapB4 r0 r1
  let a1 := a0.not
  let u := r0.sdiff r1
  let v := r1.sdiff r0
  let bal := a0.pop == 2
  let po := (u.subset a0 && v.subset a1) || a0.subset u || a1.subset v
  let ef1 := ((a1.and r0).pop <= (a0.and r0).pop + 1) &&
             ((a0.and r1).pop <= (a1.and r1).pop + 1)
  let ic0 := allB4.all fun r0' => (pairSplitSwapB4 r0' r1 |>.and r0).pop <= (a0.and r0).pop
  let ic1 := allB4.all fun r1' => ((pairSplitSwapB4 r0 r1').not.and r1).pop <= (a1.and r1).pop
  bal && po && ef1 && ic0 && ic1

private theorem checkAll4_true :
    (allB4.all fun r0 => allB4.all fun r1 => checkRow4 r0 r1) = true := by
  rfl

private def ofFinset4 (S : Finset (Fin 4)) : B4 :=
  ⟨decide ((0 : Fin 4) ∈ S), decide ((1 : Fin 4) ∈ S),
   decide ((2 : Fin 4) ∈ S), decide ((3 : Fin 4) ∈ S)⟩

private def toAlloc4 (a : B4) : Allocation 2 4 :=
  fun g => if a.get g then 0 else 1

private theorem fin4_cases (g : Fin 4) : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega

private theorem ofFinset4_get (S : Finset (Fin 4)) (g : Fin 4) :
    (ofFinset4 S).get g = true ↔ g ∈ S := by
  rcases fin4_cases g with rfl | rfl | rfl | rfl <;> simp [ofFinset4, B4.get]

private theorem toAlloc4_mem_bundle0 (a : B4) (g : Fin 4) :
    g ∈ bundle (toAlloc4 a) 0 ↔ a.get g = true := by
  rw [mem_bundle_iff]
  unfold toAlloc4
  cases h : a.get g <;> simp

private theorem toAlloc4_mem_bundle1 (a : B4) (g : Fin 4) :
    g ∈ bundle (toAlloc4 a) 1 ↔ a.not.get g = true := by
  rw [mem_bundle_iff]
  unfold toAlloc4
  cases a with | mk b0 b1 b2 b3 =>
  rcases fin4_cases g with rfl | rfl | rfl | rfl <;> simp [B4.get, B4.not]

private theorem B4_and_get (x y : B4) (g : Fin 4) :
    (x.and y).get g = (x.get g && y.get g) := by
  rcases fin4_cases g with rfl | rfl | rfl | rfl <;> rfl

private theorem B4_sdiff_get (x y : B4) (g : Fin 4) :
    (x.sdiff y).get g = (x.get g && !y.get g) := by
  rcases fin4_cases g with rfl | rfl | rfl | rfl <;> rfl

private theorem B4_subset_iff (x y : B4) :
    x.subset y = true ↔ ∀ g : Fin 4, x.get g = true → y.get g = true := by
  cases x with | mk x0 x1 x2 x3 =>
  cases y with | mk y0 y1 y2 y3 =>
  constructor
  · intro h g hg
    rcases fin4_cases g with rfl | rfl | rfl | rfl <;>
      simp only [B4.get, B4.subset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h hg ⊢
    · cases x0 <;> cases y0 <;> simp_all
    · cases x1 <;> cases y1 <;> simp_all
    · cases x2 <;> cases y2 <;> simp_all
    · cases x3 <;> cases y3 <;> simp_all
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [B4.get] at h0 h1 h2 h3
    simp only [B4.subset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · cases x0 <;> cases y0 <;> simp_all
    · cases x1 <;> cases y1 <;> simp_all
    · cases x2 <;> cases y2 <;> simp_all
    · cases x3 <;> cases y3 <;> simp_all

private theorem card_filter_eq_B4_pop (x : B4) (S : Finset (Fin 4))
    (hS : ∀ g : Fin 4, g ∈ S ↔ x.get g = true) : S.card = x.pop := by
  have h1 : S.card = ∑ g : Fin 4, if g ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1; ext g; simp
  rw [h1, Fin.sum_univ_four]
  have he : ∀ g : Fin 4, (if g ∈ S then 1 else 0) = b2n (x.get g) := by
    intro g
    by_cases hg : g ∈ S
    · simp only [hg, ite_true, (hS g).mp hg]; rfl
    · simp only [hg, ite_false]
      cases hb : x.get g
      · rfl
      · exact (hg ((hS g).mpr hb)).elim
  rw [he 0, he 1, he 2, he 3]
  rfl

private def pairSplitSwapM4 : Mechanism 2 4 :=
  fun H => toAlloc4 (pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 (H 1)))

theorem pair_split_swap_universal_n2_m4_proof :
    ∃ (M : Mechanism 2 4),
      ∀ (q p : ℝ), 0 < q → q < p →
        Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) := by
  refine ⟨pairSplitSwapM4, universal_balanced_n2_of_comb (k := 2) pairSplitSwapM4 ?_ ?_ ?_ ?_ ?_⟩
  · intro H
    have hrow : checkRow4 (ofFinset4 (H 0)) (ofFinset4 (H 1)) = true := by
      have h1 := List.all_eq_true.mp checkAll4_true (ofFinset4 (H 0)) (mem_allB4 _)
      exact List.all_eq_true.mp h1 (ofFinset4 (H 1)) (mem_allB4 _)
    simp only [checkRow4, Bool.and_eq_true, beq_iff_eq] at hrow
    rw [card_filter_eq_B4_pop (pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 (H 1)))
      (bundle (pairSplitSwapM4 H) 0) (fun g => toAlloc4_mem_bundle0 _ g)]
    exact hrow.1.1.1.1
  · intro H
    have hrow : checkRow4 (ofFinset4 (H 0)) (ofFinset4 (H 1)) = true := by
      have h1 := List.all_eq_true.mp checkAll4_true (ofFinset4 (H 0)) (mem_allB4 _)
      exact List.all_eq_true.mp h1 (ofFinset4 (H 1)) (mem_allB4 _)
    simp only [checkRow4, Bool.and_eq_true, Bool.or_eq_true] at hrow
    have hpo := hrow.1.1.1.2
    rcases hpo with (⟨hu, hv⟩ | ha0) | ha1
    · left
      rw [B4_subset_iff] at hu hv
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩
      · rw [Finset.mem_sdiff] at hg
        rw [pairSplitSwapM4, toAlloc4_mem_bundle0]
        apply hu g
        rw [B4_sdiff_get, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨(ofFinset4_get (H 0) g).mpr hg.1, ?_⟩
        cases hb : (ofFinset4 (H 1)).get g
        · rfl
        · exact (hg.2 ((ofFinset4_get (H 1) g).mp hb)).elim
      · rw [Finset.mem_sdiff] at hg
        rw [pairSplitSwapM4, toAlloc4_mem_bundle1]
        apply hv g
        rw [B4_sdiff_get, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨(ofFinset4_get (H 1) g).mpr hg.1, ?_⟩
        cases hb : (ofFinset4 (H 0)).get g
        · rfl
        · exact (hg.2 ((ofFinset4_get (H 0) g).mp hb)).elim
    · right; left
      rw [B4_subset_iff] at ha0
      intro g hg
      rw [pairSplitSwapM4, toAlloc4_mem_bundle0] at hg
      have hu := ha0 g hg
      rw [B4_sdiff_get, Bool.and_eq_true, Bool.not_eq_true'] at hu
      rw [Finset.mem_sdiff]
      exact ⟨(ofFinset4_get (H 0) g).mp hu.1, fun h1 => by rw [(ofFinset4_get (H 1) g).mpr h1] at hu; exact Bool.false_ne_true hu.2.symm⟩
    · right; right
      rw [B4_subset_iff] at ha1
      intro g hg
      rw [pairSplitSwapM4, toAlloc4_mem_bundle1] at hg
      have hv := ha1 g hg
      rw [B4_sdiff_get, Bool.and_eq_true, Bool.not_eq_true'] at hv
      rw [Finset.mem_sdiff]
      exact ⟨(ofFinset4_get (H 1) g).mp hv.1, fun h0 => by rw [(ofFinset4_get (H 0) g).mpr h0] at hv; exact Bool.false_ne_true hv.2.symm⟩
  · intro H
    have hrow : checkRow4 (ofFinset4 (H 0)) (ofFinset4 (H 1)) = true := by
      have h1 := List.all_eq_true.mp checkAll4_true (ofFinset4 (H 0)) (mem_allB4 _)
      exact List.all_eq_true.mp h1 (ofFinset4 (H 1)) (mem_allB4 _)
    simp only [checkRow4, Bool.and_eq_true, decide_eq_true_eq] at hrow
    have h00 : (bundle (pairSplitSwapM4 H) 0 ∩ H 0).card =
        ((pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 (H 1))).and (ofFinset4 (H 0))).pop := by
      apply card_filter_eq_B4_pop
      intro g
      rw [Finset.mem_inter, pairSplitSwapM4, toAlloc4_mem_bundle0, B4_and_get, Bool.and_eq_true,
        ofFinset4_get]
    have h10 : (bundle (pairSplitSwapM4 H) 1 ∩ H 0).card =
        ((pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 (H 1))).not.and (ofFinset4 (H 0))).pop := by
      apply card_filter_eq_B4_pop
      intro g
      rw [Finset.mem_inter, pairSplitSwapM4, toAlloc4_mem_bundle1, B4_and_get, Bool.and_eq_true,
        ofFinset4_get]
    have h11 : (bundle (pairSplitSwapM4 H) 1 ∩ H 1).card =
        ((pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 (H 1))).not.and (ofFinset4 (H 1))).pop := by
      apply card_filter_eq_B4_pop
      intro g
      rw [Finset.mem_inter, pairSplitSwapM4, toAlloc4_mem_bundle1, B4_and_get, Bool.and_eq_true,
        ofFinset4_get]
    have h01 : (bundle (pairSplitSwapM4 H) 0 ∩ H 1).card =
        ((pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 (H 1))).and (ofFinset4 (H 1))).pop := by
      apply card_filter_eq_B4_pop
      intro g
      rw [Finset.mem_inter, pairSplitSwapM4, toAlloc4_mem_bundle0, B4_and_get, Bool.and_eq_true,
        ofFinset4_get]
    rw [h00, h10, h11, h01]
    exact hrow.1.1.2
  · intro H H0'
    have hrow : checkRow4 (ofFinset4 (H 0)) (ofFinset4 (H 1)) = true := by
      have h1 := List.all_eq_true.mp checkAll4_true (ofFinset4 (H 0)) (mem_allB4 _)
      exact List.all_eq_true.mp h1 (ofFinset4 (H 1)) (mem_allB4 _)
    simp only [checkRow4, Bool.and_eq_true] at hrow
    have hic := List.all_eq_true.mp hrow.1.2 (ofFinset4 H0') (mem_allB4 _)
    rw [decide_eq_true_eq] at hic
    have hupd0 : Function.update H 0 H0' 0 = H0' := by simp
    have hupd1 : Function.update H 0 H0' 1 = H 1 := by simp
    have hlhs : (bundle (pairSplitSwapM4 (Function.update H 0 H0')) 0 ∩ H 0).card =
        ((pairSplitSwapB4 (ofFinset4 H0') (ofFinset4 (H 1))).and (ofFinset4 (H 0))).pop := by
      apply card_filter_eq_B4_pop
      intro g
      rw [Finset.mem_inter, pairSplitSwapM4, hupd0, hupd1, toAlloc4_mem_bundle0, B4_and_get,
        Bool.and_eq_true, ofFinset4_get]
    have hrhs : (bundle (pairSplitSwapM4 H) 0 ∩ H 0).card =
        ((pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 (H 1))).and (ofFinset4 (H 0))).pop := by
      apply card_filter_eq_B4_pop
      intro g
      rw [Finset.mem_inter, pairSplitSwapM4, toAlloc4_mem_bundle0, B4_and_get,
        Bool.and_eq_true, ofFinset4_get]
    rw [hlhs, hrhs]
    exact hic
  · intro H H1'
    have hrow : checkRow4 (ofFinset4 (H 0)) (ofFinset4 (H 1)) = true := by
      have h1 := List.all_eq_true.mp checkAll4_true (ofFinset4 (H 0)) (mem_allB4 _)
      exact List.all_eq_true.mp h1 (ofFinset4 (H 1)) (mem_allB4 _)
    simp only [checkRow4, Bool.and_eq_true] at hrow
    have hic := List.all_eq_true.mp hrow.2 (ofFinset4 H1') (mem_allB4 _)
    rw [decide_eq_true_eq] at hic
    have hupd0 : Function.update H 1 H1' 0 = H 0 := by simp
    have hupd1 : Function.update H 1 H1' 1 = H1' := by simp
    have hlhs : (bundle (pairSplitSwapM4 (Function.update H 1 H1')) 1 ∩ H 1).card =
        ((pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 H1')).not.and (ofFinset4 (H 1))).pop := by
      apply card_filter_eq_B4_pop
      intro g
      rw [Finset.mem_inter, pairSplitSwapM4, hupd0, hupd1, toAlloc4_mem_bundle1, B4_and_get,
        Bool.and_eq_true, ofFinset4_get]
    have hrhs : (bundle (pairSplitSwapM4 H) 1 ∩ H 1).card =
        ((pairSplitSwapB4 (ofFinset4 (H 0)) (ofFinset4 (H 1))).not.and (ofFinset4 (H 1))).pop := by
      apply card_filter_eq_B4_pop
      intro g
      rw [Finset.mem_inter, pairSplitSwapM4, toAlloc4_mem_bundle1, B4_and_get,
        Bool.and_eq_true, ofFinset4_get]
    rw [hlhs, hrhs]
    exact hic

end PairSplitM4

/-! ### Part 2: Balanced high-ratio utility-neutral recovery (`n = 2`, `m = 2 * k`) -/

section BalancedHighRatio

private def balLexOrder {k : ℕ} (H : Profile 2 (2 * k)) : List (Fin (2 * k)) :=
  let all := List.finRange (2 * k)
  let lU := all.filter fun g => decide (g ∈ H 0 ∧ g ∉ H 1)
  let lW := all.filter fun g => decide (g ∈ H 0 ∧ g ∈ H 1)
  let lZ := all.filter fun g => decide (g ∉ H 0 ∧ g ∉ H 1)
  let lV := all.filter fun g => decide (g ∉ H 0 ∧ g ∈ H 1)
  lU ++ lW ++ lZ ++ lV

private theorem balLexOrder_nodup {k : ℕ} (H : Profile 2 (2 * k)) :
    (balLexOrder H).Nodup := by
  unfold balLexOrder
  have hnd := List.nodup_finRange (2 * k)
  have hU := hnd.filter (fun g => decide (g ∈ H 0 ∧ g ∉ H 1))
  have hW := hnd.filter (fun g => decide (g ∈ H 0 ∧ g ∈ H 1))
  have hZ := hnd.filter (fun g => decide (g ∉ H 0 ∧ g ∉ H 1))
  have hV := hnd.filter (fun g => decide (g ∉ H 0 ∧ g ∈ H 1))
  have hUW : ∀ a ∈ (List.finRange (2 * k) |>.filter fun g => decide (g ∈ H 0 ∧ g ∉ H 1)),
      ∀ b ∈ (List.finRange (2 * k) |>.filter fun g => decide (g ∈ H 0 ∧ g ∈ H 1)), a ≠ b := by
    intro a ha b hb hab; subst hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact ha.2.2 hb.2.2
  have hUW_nd := List.nodup_append.mpr ⟨hU, hW, hUW⟩
  have hUW_Z : ∀ a ∈ ((List.finRange (2 * k) |>.filter fun g => decide (g ∈ H 0 ∧ g ∉ H 1)) ++
      (List.finRange (2 * k) |>.filter fun g => decide (g ∈ H 0 ∧ g ∈ H 1))),
      ∀ b ∈ (List.finRange (2 * k) |>.filter fun g => decide (g ∉ H 0 ∧ g ∉ H 1)), a ≠ b := by
    intro a ha b hb hab; subst hab
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at ha hb
    rcases ha with h | h
    · exact hb.2.1 h.2.1
    · exact hb.2.1 h.2.1
  have hUWZ_nd := List.nodup_append.mpr ⟨hUW_nd, hZ, hUW_Z⟩
  have hUWZ_V : ∀ a ∈ (((List.finRange (2 * k) |>.filter fun g => decide (g ∈ H 0 ∧ g ∉ H 1)) ++
      (List.finRange (2 * k) |>.filter fun g => decide (g ∈ H 0 ∧ g ∈ H 1))) ++
      (List.finRange (2 * k) |>.filter fun g => decide (g ∉ H 0 ∧ g ∉ H 1))),
      ∀ b ∈ (List.finRange (2 * k) |>.filter fun g => decide (g ∉ H 0 ∧ g ∈ H 1)), a ≠ b := by
    intro a ha b hb hab; subst hab
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at ha hb
    rcases ha with (h | h) | h
    · exact hb.2.1 h.2.1
    · exact hb.2.1 h.2.1
    · exact h.2.2 hb.2.2
  exact List.nodup_append.mpr ⟨hUWZ_nd, hV, hUWZ_V⟩

private theorem mem_balLexOrder {k : ℕ} (H : Profile 2 (2 * k)) (g : Fin (2 * k)) :
    g ∈ balLexOrder H := by
  unfold balLexOrder
  simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  by_cases h0 : g ∈ H 0 <;> by_cases h1 : g ∈ H 1
  · exact Or.inl (Or.inl (Or.inr ⟨h0, h1⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨h0, h1⟩))
  · exact Or.inr ⟨h0, h1⟩
  · exact Or.inl (Or.inr ⟨h0, h1⟩)

private theorem balLexOrder_length {k : ℕ} (H : Profile 2 (2 * k)) :
    (balLexOrder H).length = 2 * k := by
  have hto : (balLexOrder H).toFinset = Finset.univ := by
    ext g
    simp [mem_balLexOrder]
  have hcard := List.toFinset_card_of_nodup (balLexOrder_nodup H)
  rw [hto, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

private def balLexMech (k : ℕ) : Mechanism 2 (2 * k) :=
  fun H g => if g ∈ (balLexOrder H).take k then 0 else 1

private theorem bundle0_balLexMech {k : ℕ} (H : Profile 2 (2 * k)) :
    bundle (balLexMech k H) 0 = ((balLexOrder H).take k).toFinset := by
  ext g
  simp only [mem_bundle_iff, balLexMech, List.mem_toFinset]
  by_cases h : g ∈ (balLexOrder H).take k <;> simp [h]

private theorem card_bundle0_balLexMech {k : ℕ} (H : Profile 2 (2 * k)) :
    (bundle (balLexMech k H) 0).card = k := by
  rw [bundle0_balLexMech, List.toFinset_card_of_nodup ((balLexOrder_nodup H).take)]
  rw [List.length_take, balLexOrder_length]
  omega

private theorem list_take_inter_prefix {α : Type*} [DecidableEq α]
    (l1 l2 : List α) (hnd : (l1 ++ l2).Nodup) (k : ℕ) :
    (((l1 ++ l2).take k).toFinset ∩ l1.toFinset).card = min k l1.length := by
  have hnd1 : l1.Nodup := (List.nodup_append.mp hnd).1
  by_cases hk : k ≤ l1.length
  · have htake : (l1 ++ l2).take k = l1.take k := List.take_append_of_le_length hk
    rw [htake]
    have hsub : (l1.take k).toFinset ⊆ l1.toFinset := fun x hx =>
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    rw [Finset.inter_eq_left.mpr hsub, List.toFinset_card_of_nodup hnd1.take, List.length_take]
  · have hk' : l1.length ≤ k := by omega
    have hsub : l1.toFinset ⊆ ((l1 ++ l2).take k).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      rw [List.take_append]
      exact List.mem_append_left _ (by rw [List.take_of_length_le hk']; exact hx)
    rw [Finset.inter_eq_right.mpr hsub, List.toFinset_card_of_nodup hnd1]
    omega

private theorem card_bundle0_inter_H0_balLex {k : ℕ} (H : Profile 2 (2 * k)) :
    (bundle (balLexMech k H) 0 ∩ H 0).card = min k (H 0).card := by
  rw [bundle0_balLexMech]
  let all := List.finRange (2 * k)
  let lU := all.filter fun g => decide (g ∈ H 0 ∧ g ∉ H 1)
  let lW := all.filter fun g => decide (g ∈ H 0 ∧ g ∈ H 1)
  let lZ := all.filter fun g => decide (g ∉ H 0 ∧ g ∉ H 1)
  let lV := all.filter fun g => decide (g ∉ H 0 ∧ g ∈ H 1)
  have hord : balLexOrder H = (lU ++ lW) ++ (lZ ++ lV) := by
    simp [balLexOrder, all, lU, lW, lZ, lV, List.append_assoc]
  have hH0 : (lU ++ lW).toFinset = H 0 := by
    ext g
    simp only [List.mem_toFinset, List.mem_append, lU, lW, all, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    by_cases h1 : g ∈ H 1 <;> simp [h1]
  have hnd := balLexOrder_nodup H
  rw [hord] at hnd ⊢
  have hlen : (lU ++ lW).length = (H 0).card := by
    rw [← hH0, List.toFinset_card_of_nodup (List.nodup_append.mp hnd).1]
  rw [← hlen, ← hH0]
  exact list_take_inter_prefix (lU ++ lW) (lZ ++ lV) hnd k

private theorem card_bundle1_inter_H1_balLex {k : ℕ} (H : Profile 2 (2 * k)) :
    (bundle (balLexMech k H) 1 ∩ H 1).card =
      if k ≤ (H 0).card then
        (H 1 \ H 0).card + (H 0 ∩ H 1).card - (k - min k (H 0 \ H 1).card)
      else
        min k (H 1 \ H 0).card := by
  let all := List.finRange (2 * k)
  let lU := all.filter fun g => decide (g ∈ H 0 ∧ g ∉ H 1)
  let lW := all.filter fun g => decide (g ∈ H 0 ∧ g ∈ H 1)
  let lZ := all.filter fun g => decide (g ∉ H 0 ∧ g ∉ H 1)
  let lV := all.filter fun g => decide (g ∉ H 0 ∧ g ∈ H 1)
  have hU_set : lU.toFinset = H 0 \ H 1 := by
    ext g; simp [lU, all, Finset.mem_sdiff]
  have hV_set : lV.toFinset = H 1 \ H 0 := by
    ext g; simp [lV, all, Finset.mem_sdiff, and_comm]
  have hU_len : lU.length = (H 0 \ H 1).card := by
    rw [← hU_set, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have hV_len : lV.length = (H 1 \ H 0).card := by
    rw [← hV_set, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have hnd := balLexOrder_nodup H
  have hord1 : balLexOrder H = lU ++ (lW ++ lZ ++ lV) := by
    simp [balLexOrder, all, lU, lW, lZ, lV, List.append_assoc]
  have hord3 : balLexOrder H = (lU ++ lW ++ lZ) ++ lV := by
    simp [balLexOrder, all, lU, lW, lZ, lV, List.append_assoc]
  have htot_H1 : (bundle (balLexMech k H) 0 ∩ H 1).card +
      (bundle (balLexMech k H) 1 ∩ H 1).card = (H 1).card := by
    have hdisj : Disjoint (bundle (balLexMech k H) 0 ∩ H 1) (bundle (balLexMech k H) 1 ∩ H 1) :=
      (bundle_disjoint (balLexMech k H) (by decide : (0 : Fin 2) ≠ 1)).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext g
    simp only [Finset.mem_union, Finset.mem_inter, mem_bundle_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hg
      rcases fin2_eq_zero_or_one (balLexMech k H g) with h | h
      · exact Or.inl ⟨h, hg⟩
      · exact Or.inr ⟨h, hg⟩
  have hH1_split : (H 1).card = (H 1 \ H 0).card + (H 0 ∩ H 1).card := by
    have h := Finset.card_inter_add_card_sdiff (H 1) (H 0)
    rw [Finset.inter_comm] at h
    omega
  split_ifs with hk
  · have h0sub : bundle (balLexMech k H) 0 ⊆ H 0 := by
      have hcard := card_bundle0_inter_H0_balLex H
      have hb0 := card_bundle0_balLexMech H
      have hmin : min k (H 0).card = k := Nat.min_eq_left hk
      rw [hmin] at hcard
      have heq : bundle (balLexMech k H) 0 ∩ H 0 = bundle (balLexMech k H) 0 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      intro g hg
      rw [← heq] at hg
      exact (Finset.mem_inter.mp hg).2
    have hb0U : (bundle (balLexMech k H) 0 ∩ (H 0 \ H 1)).card = min k (H 0 \ H 1).card := by
      rw [bundle0_balLexMech, ← hU_len, ← hU_set]
      have hnd1 := hnd; rw [hord1] at hnd1 ⊢
      exact list_take_inter_prefix lU (lW ++ lZ ++ lV) hnd1 k
    have hb0_split : (bundle (balLexMech k H) 0 ∩ (H 0 \ H 1)).card +
        (bundle (balLexMech k H) 0 ∩ H 1).card = (bundle (balLexMech k H) 0).card := by
      have hdisj : Disjoint (bundle (balLexMech k H) 0 ∩ (H 0 \ H 1))
          (bundle (balLexMech k H) 0 ∩ H 1) := by
        rw [Finset.disjoint_left]
        intro g h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext g
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
      · intro hg
        by_cases h1 : g ∈ H 1
        · exact Or.inr ⟨hg, h1⟩
        · exact Or.inl ⟨hg, h0sub hg, h1⟩
    have hb0 := card_bundle0_balLexMech H
    omega
  · have hH0sub : H 0 ⊆ bundle (balLexMech k H) 0 := by
      have hcard := card_bundle0_inter_H0_balLex H
      have hmin : min k (H 0).card = (H 0).card := Nat.min_eq_right (by omega)
      rw [hmin] at hcard
      have heq : bundle (balLexMech k H) 0 ∩ H 0 = H 0 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro g hg
      rw [← heq] at hg
      exact (Finset.mem_inter.mp hg).1
    have hlen3 : (lU ++ lW ++ lZ).length + (H 1 \ H 0).card = 2 * k := by
      have hl := balLexOrder_length H
      rw [hord3, List.length_append, hV_len] at hl
      exact hl
    have hUZ : (bundle (balLexMech k H) 0 ∩ (lU ++ lW ++ lZ).toFinset).card =
        min k (lU ++ lW ++ lZ).length := by
      rw [bundle0_balLexMech]
      have hnd3 := hnd; rw [hord3] at hnd3 ⊢
      exact list_take_inter_prefix (lU ++ lW ++ lZ) lV hnd3 k
    have hcompl_V : (lU ++ lW ++ lZ).toFinset = Finset.univ \ (H 1 \ H 0) := by
      ext g
      simp only [List.mem_toFinset, List.mem_append, lU, lW, lZ, all, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_univ]
      by_cases h0 : g ∈ H 0 <;> by_cases h1 : g ∈ H 1 <;> simp [h0, h1]
    have hb0_V_split : (bundle (balLexMech k H) 0 ∩ (lU ++ lW ++ lZ).toFinset).card +
        (bundle (balLexMech k H) 0 ∩ (H 1 \ H 0)).card = (bundle (balLexMech k H) 0).card := by
      have hdisj : Disjoint (bundle (balLexMech k H) 0 ∩ (lU ++ lW ++ lZ).toFinset)
          (bundle (balLexMech k H) 0 ∩ (H 1 \ H 0)) := by
        rw [hcompl_V, Finset.disjoint_left]
        intro g h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext g
      rw [hcompl_V]
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases h0 : g ∈ H 0 <;> by_cases h1 : g ∈ H 1 <;> simp [h0, h1]
    have hb0_card := card_bundle0_balLexMech H
    have hb1_H1_eq : bundle (balLexMech k H) 1 ∩ H 1 = bundle (balLexMech k H) 1 ∩ (H 1 \ H 0) := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hg1, h1⟩
        refine ⟨hg1, h1, fun h0 => ?_⟩
        have hg0 := hH0sub h0
        exact Finset.disjoint_left.mp (bundle_disjoint (balLexMech k H) (by decide : (0 : Fin 2) ≠ 1)) hg0 hg1
      · rintro ⟨hg1, h1, _⟩
        exact ⟨hg1, h1⟩
    have hV_tot : (bundle (balLexMech k H) 0 ∩ (H 1 \ H 0)).card +
        (bundle (balLexMech k H) 1 ∩ (H 1 \ H 0)).card = (H 1 \ H 0).card := by
      have hdisj : Disjoint (bundle (balLexMech k H) 0 ∩ (H 1 \ H 0))
          (bundle (balLexMech k H) 1 ∩ (H 1 \ H 0)) :=
        (bundle_disjoint (balLexMech k H) (by decide : (0 : Fin 2) ≠ 1)).mono
          Finset.inter_subset_left Finset.inter_subset_left
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext g
      simp only [Finset.mem_union, Finset.mem_inter, mem_bundle_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hg
        rcases fin2_eq_zero_or_one (balLexMech k H g) with h | h
        · exact Or.inl ⟨h, hg⟩
        · exact Or.inr ⟨h, hg⟩
    rw [hb1_H1_eq]
    omega

theorem balanced_high_ratio_recovery_proof :
    ∀ (k : ℕ), 1 ≤ k →
      ∃ (M : Mechanism 2 (2 * k)),
        ∀ (q p : ℝ), 0 < q → q < p → ((k - 1 : ℕ) : ℝ) * p ≤ (k : ℝ) * q →
          Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) ∧
          UtilityNeutral q p M := by
  intro k hk
  refine ⟨balLexMech k, fun q p hq hqp hratio => ?_⟩
  have hbal0 : ∀ H, (bundle (balLexMech k H) 0).card = k := card_bundle0_balLexMech
  have hbal1 : ∀ H, (bundle (balLexMech k H) 1).card = k := fun H => by
    have hs := card_bundle0_add_card_bundle1 (balLexMech k H)
    have h0 := hbal0 H
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H i H'
    rw [bundleVal_eq, bundleVal_eq]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [hbal0, hbal0, card_bundle0_inter_H0_balLex]
      have hle1 : (bundle (balLexMech k (Function.update H 0 H')) 0 ∩ H 0).card ≤ k := by
        calc (bundle (balLexMech k (Function.update H 0 H')) 0 ∩ H 0).card
            ≤ (bundle (balLexMech k (Function.update H 0 H')) 0).card := Finset.card_le_card Finset.inter_subset_left
          _ = k := hbal0 _
      have hle2 : (bundle (balLexMech k (Function.update H 0 H')) 0 ∩ H 0).card ≤ (H 0).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hle : ((bundle (balLexMech k (Function.update H 0 H')) 0 ∩ H 0).card : ℝ) ≤
          ((min k (H 0).card : ℕ) : ℝ) := by exact_mod_cast le_min hle1 hle2
      nlinarith
    · rw [hbal1, hbal1, card_bundle1_inter_H1_balLex]
      let Hupd := Function.update H 1 H'
      have hHupd0 : Hupd 0 = H 0 := by simp [Hupd]
      have hcard_int : (bundle (balLexMech k Hupd) 1 ∩ H 1).card ≤
          if k ≤ (H 0).card then
            (H 1 \ H 0).card + (H 0 ∩ H 1).card - (k - min k (H 0 \ H 1).card)
          else
            min k (H 1 \ H 0).card := by
        split_ifs with hkle
        · have hb0_H0 : (bundle (balLexMech k Hupd) 0 ∩ H 0).card = k := by
            have hc := card_bundle0_inter_H0_balLex Hupd
            rw [hHupd0, Nat.min_eq_left hkle] at hc
            exact hc
          have hb0_sub_H0 : bundle (balLexMech k Hupd) 0 ⊆ H 0 := by
            have heq : bundle (balLexMech k Hupd) 0 ∩ H 0 = bundle (balLexMech k Hupd) 0 :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hb0_H0, hbal0])
            intro g hg; rw [← heq] at hg; exact (Finset.mem_inter.mp hg).2
          have hb0_split : (bundle (balLexMech k Hupd) 0 ∩ (H 0 \ H 1)).card +
              (bundle (balLexMech k Hupd) 0 ∩ H 1).card = (bundle (balLexMech k Hupd) 0).card := by
            have hdisj : Disjoint (bundle (balLexMech k Hupd) 0 ∩ (H 0 \ H 1))
                (bundle (balLexMech k Hupd) 0 ∩ H 1) := by
              rw [Finset.disjoint_left]
              intro g h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext g
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
            · intro hg
              by_cases h1 : g ∈ H 1
              · exact Or.inr ⟨hg, h1⟩
              · exact Or.inl ⟨hg, hb0_sub_H0 hg, h1⟩
          have hb0_eq_k := hbal0 Hupd
          have hb0_U_le : (bundle (balLexMech k Hupd) 0 ∩ (H 0 \ H 1)).card ≤ (H 0 \ H 1).card :=
            Finset.card_le_card Finset.inter_subset_right
          have htot : (bundle (balLexMech k Hupd) 0 ∩ H 1).card +
              (bundle (balLexMech k Hupd) 1 ∩ H 1).card = (H 1).card := by
            have hdisj : Disjoint (bundle (balLexMech k Hupd) 0 ∩ H 1)
                (bundle (balLexMech k Hupd) 1 ∩ H 1) :=
              (bundle_disjoint (balLexMech k Hupd) (by decide : (0 : Fin 2) ≠ 1)).mono
                Finset.inter_subset_left Finset.inter_subset_left
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext g
            simp only [Finset.mem_union, Finset.mem_inter, mem_bundle_iff]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro hg
              rcases fin2_eq_zero_or_one (balLexMech k Hupd g) with h | h
              · exact Or.inl ⟨h, hg⟩
              · exact Or.inr ⟨h, hg⟩
          have hH1_split : (H 1).card = (H 1 \ H 0).card + (H 0 ∩ H 1).card := by
            have h := Finset.card_inter_add_card_sdiff (H 1) (H 0)
            rw [Finset.inter_comm] at h
            omega
          omega
        · have hb0_H0 : (bundle (balLexMech k Hupd) 0 ∩ H 0).card = (H 0).card := by
            have hc := card_bundle0_inter_H0_balLex Hupd
            rw [hHupd0, Nat.min_eq_right (by omega)] at hc
            exact hc
          have hH0_sub_b0 : H 0 ⊆ bundle (balLexMech k Hupd) 0 := by
            have heq : bundle (balLexMech k Hupd) 0 ∩ H 0 = H 0 :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            intro g hg; rw [← heq] at hg; exact (Finset.mem_inter.mp hg).1
          have hb1_sub : bundle (balLexMech k Hupd) 1 ∩ H 1 ⊆ H 1 \ H 0 := by
            intro g hg
            rw [Finset.mem_inter] at hg
            rw [Finset.mem_sdiff]
            refine ⟨hg.2, fun h0 => ?_⟩
            exact Finset.disjoint_left.mp
              (bundle_disjoint (balLexMech k Hupd) (by decide : (0 : Fin 2) ≠ 1))
              (hH0_sub_b0 h0) hg.1
          have hle1 : (bundle (balLexMech k Hupd) 1 ∩ H 1).card ≤ k := by
            calc (bundle (balLexMech k Hupd) 1 ∩ H 1).card
                ≤ (bundle (balLexMech k Hupd) 1).card := Finset.card_le_card Finset.inter_subset_left
              _ = k := hbal1 _
          have hle2 : (bundle (balLexMech k Hupd) 1 ∩ H 1).card ≤ (H 1 \ H 0).card :=
            Finset.card_le_card hb1_sub
          exact le_min hle1 hle2
      have hcardR : ((bundle (balLexMech k Hupd) 1 ∩ H 1).card : ℝ) ≤
          ((if k ≤ (H 0).card then
              (H 1 \ H 0).card + (H 0 ∩ H 1).card - (k - min k (H 0 \ H 1).card)
            else min k (H 1 \ H 0).card : ℕ) : ℝ) := by exact_mod_cast hcard_int
      nlinarith
  · intro H i j
    have hcard_i : (bundle (balLexMech k H) i).card = k := by
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact hbal0 H
      · exact hbal1 H
    have hcard_j : (bundle (balLexMech k H) j).card = k := by
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · exact hbal0 H
      · exact hbal1 H
    have hne : (bundle (balLexMech k H) j).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g, hg⟩ := hne
    refine Or.inr ⟨g, hg, ?_⟩
    have herase_card : ((bundle (balLexMech k H) j).erase g).card = k - 1 := by
      rw [Finset.card_erase_of_mem hg, hcard_j]
    have hup : bundleVal q p (H i) ((bundle (balLexMech k H) j).erase g) ≤ ((k - 1 : ℕ) : ℝ) * p := by
      have h := bundleVal_le_card_mul_p (le_of_lt hqp) (H i) ((bundle (balLexMech k H) j).erase g)
      rw [herase_card] at h
      exact h
    have hlo : (k : ℝ) * q ≤ bundleVal q p (H i) (bundle (balLexMech k H) i) := by
      rw [bundleVal_eq, hcard_i]
      have hnn : (0 : ℝ) ≤ ((bundle (balLexMech k H) i ∩ H i).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  · intro H
    apply paretoOptimal_n2_of_comb hq hqp H (balLexMech k H)
    let all := List.finRange (2 * k)
    let lU := all.filter fun g => decide (g ∈ H 0 ∧ g ∉ H 1)
    let lW := all.filter fun g => decide (g ∈ H 0 ∧ g ∈ H 1)
    let lZ := all.filter fun g => decide (g ∉ H 0 ∧ g ∉ H 1)
    let lV := all.filter fun g => decide (g ∉ H 0 ∧ g ∈ H 1)
    have hU_set : lU.toFinset = H 0 \ H 1 := by ext g; simp [lU, all, Finset.mem_sdiff]
    have hV_set : lV.toFinset = H 1 \ H 0 := by ext g; simp [lV, all, Finset.mem_sdiff, and_comm]
    have hord1 : balLexOrder H = lU ++ (lW ++ lZ ++ lV) := by
      simp [balLexOrder, all, lU, lW, lZ, lV, List.append_assoc]
    have hord3 : balLexOrder H = (lU ++ lW ++ lZ) ++ lV := by
      simp [balLexOrder, all, lU, lW, lZ, lV, List.append_assoc]
    by_cases hkU : k ≤ lU.length
    · right; left
      intro g hg
      rw [bundle0_balLexMech, List.mem_toFinset, hord1, List.take_append_of_le_length hkU] at hg
      have hgU : g ∈ lU := List.mem_of_mem_take hg
      rw [← hU_set, List.mem_toFinset]
      exact hgU
    · by_cases hkUZ : k ≤ (lU ++ lW ++ lZ).length
      · left
        refine ⟨?_, ?_⟩
        · intro g hg
          rw [bundle0_balLexMech, List.mem_toFinset, hord1, List.take_append]
          rw [← hU_set, List.mem_toFinset] at hg
          exact List.mem_append_left _ (by rw [List.take_of_length_le (by omega)]; exact hg)
        · intro g hg
          rw [bundle1_eq_compl, Finset.mem_sdiff]
          refine ⟨Finset.mem_univ g, fun hg0 => ?_⟩
          rw [bundle0_balLexMech, List.mem_toFinset, hord3, List.take_append_of_le_length hkUZ] at hg0
          have hg_in := List.mem_of_mem_take hg0
          have hdisj : ∀ a ∈ lU ++ lW ++ lZ, ∀ b ∈ lV, a ≠ b := by
            have hnd := balLexOrder_nodup H
            rw [hord3] at hnd
            exact (List.nodup_append.mp hnd).2.2
          rw [← hV_set, List.mem_toFinset] at hg
          exact hdisj g hg_in g hg rfl
      · right; right
        intro g hg
        rw [bundle1_eq_compl, Finset.mem_sdiff] at hg
        by_contra hnotV
        have hg_in : g ∈ lU ++ lW ++ lZ := by
          have hall := mem_balLexOrder H g
          rw [hord3, List.mem_append] at hall
          rcases hall with h | h
          · exact h
          · exact (hnotV (by rw [← hV_set, List.mem_toFinset]; exact h)).elim
        apply hg.2
        rw [bundle0_balLexMech, List.mem_toFinset, hord3, List.take_append]
        exact List.mem_append_left _ (by rw [List.take_of_length_le (by omega)]; exact hg_in)
  · intro H H' hdc
    simp only [DemandCounts] at hdc
    rcases Prod.mk.inj hdc with ⟨hU, hVW⟩
    rcases Prod.mk.inj hVW with ⟨hV, hW⟩
    have hH0eq : (H 0).card = (H' 0).card := by
      have h1 := Finset.card_inter_add_card_sdiff (H 0) (H 1)
      have h2 := Finset.card_inter_add_card_sdiff (H' 0) (H' 1)
      omega
    unfold agentUtil
    rw [bundleVal_eq, bundleVal_eq, bundleVal_eq, bundleVal_eq,
      hbal0, hbal0, hbal1, hbal1,
      card_bundle0_inter_H0_balLex, card_bundle0_inter_H0_balLex,
      card_bundle1_inter_H1_balLex, card_bundle1_inter_H1_balLex,
      hH0eq, hU, hV, hW]
    exact ⟨rfl, rfl⟩

end BalancedHighRatio

/-! ### Part 3: General multi-agent universal quota recovery (`n ≥ 1`, `m ≤ n + 1`) -/

section SerialQuota

private def serialQuota (n m : ℕ) (i : Fin n) : ℕ :=
  if m ≤ n then
    if i.val < m then 1 else 0
  else
    if i.val + 1 < n then 1 else 2

private theorem sum_serialQuota {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n + 1) :
    ∑ i : Fin n, serialQuota n m i = m := by
  by_cases hle : m ≤ n
  · have hq : ∀ i : Fin n, serialQuota n m i = if i.val < m then 1 else 0 := fun i => by
      simp [serialQuota, hle]
    rw [Finset.sum_congr rfl fun i _ => hq i, ← Finset.card_filter]
    have heq : (Finset.univ.filter fun i : Fin n => i.val < m) =
        (Finset.univ : Finset (Fin m)).image (fun j : Fin m => (⟨j.val, by omega⟩ : Fin n)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    have hinj : Function.Injective (fun j : Fin m => (⟨j.val, by omega⟩ : Fin n)) := fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · have hmeq : m = n + 1 := by omega
    have hsplit : ∀ i : Fin n, serialQuota n m i = 1 + if i.val = n - 1 then 1 else 0 := by
      intro i
      unfold serialQuota
      simp only [hle, ite_false]
      by_cases h : i.val + 1 < n
      · have hne : i.val ≠ n - 1 := by omega
        simp [h, hne]
      · have heq : i.val = n - 1 := by omega
        simp only [h, ite_false]
        simp [heq]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
    have hones : (∑ _i : Fin n, (1 : ℕ)) = n := by simp
    have hlast : (∑ i : Fin n, if i.val = n - 1 then 1 else 0) = 1 := by
      have hlast_idx : (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp
      · intro i _ hne
        have : i.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
        simp [this]
      · intro h; exact (h hlast_idx).elim
    omega

private def quotaSet (n m : ℕ) : Finset (Allocation n m) :=
  Finset.univ.filter fun A => ∀ i : Fin n, (bundle A i).card = serialQuota n m i

private theorem quotaSet_nonempty {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n + 1) :
    (quotaSet n m).Nonempty := by
  by_cases hle : m ≤ n
  · let A : Allocation n m := fun g => ⟨g.val, by omega⟩
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, fun i => ?_⟩⟩
    unfold serialQuota; simp only [hle, ite_true]
    by_cases hi : i.val < m
    · simp only [hi, ite_true]
      have hb : bundle A i = {⟨i.val, hi⟩} := by
        ext g; simp only [mem_bundle_iff, A, Finset.mem_singleton, Fin.ext_iff]
      rw [hb, Finset.card_singleton]
    · simp only [hi, ite_false]
      have hb : bundle A i = ∅ := by
        ext g; simp only [mem_bundle_iff, A, Finset.notMem_empty, iff_false, Fin.ext_iff]; omega
      rw [hb, Finset.card_empty]
  · have hmeq : m = n + 1 := by omega
    let A : Allocation n m := fun g => if hg : g.val + 1 < n then ⟨g.val, by omega⟩ else ⟨n - 1, by omega⟩
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, fun i => ?_⟩⟩
    unfold serialQuota; simp only [hle, ite_false]
    by_cases hi : i.val + 1 < n
    · simp only [hi, ite_true]
      have hb : bundle A i = {⟨i.val, by omega⟩} := by
        ext g; simp only [mem_bundle_iff, A, Finset.mem_singleton, Fin.ext_iff]
        by_cases hg : g.val + 1 < n
        · simp only [hg, dite_true]
        · simp only [hg, dite_false]; omega
      rw [hb, Finset.card_singleton]
    · simp only [hi, ite_false]
      have hb : bundle A i = {⟨n - 1, by omega⟩, ⟨n, by omega⟩} := by
        ext g; simp only [mem_bundle_iff, A, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        by_cases hg : g.val + 1 < n
        · simp only [hg, dite_true]; omega
        · simp only [hg, dite_false]; omega
      rw [hb, Finset.card_pair]
      intro h; have hv := congrArg Fin.val h; simp at hv; omega

private def lexScore {n m : ℕ} (H : Profile n m) (A : Allocation n m) : ℕ :=
  ∑ i : Fin n, (bundle A i ∩ H i).card * (m + 1) ^ (n - 1 - i.val)

private theorem lexScore_strict_of_prefix_eq {n m : ℕ} (H : Profile n m)
    (A B : Allocation n m) (i0 : Fin n)
    (hpref : ∀ j : Fin n, j.val < i0.val → (bundle A j ∩ H j).card = (bundle B j ∩ H j).card)
    (hlt : (bundle A i0 ∩ H i0).card < (bundle B i0 ∩ H i0).card) :
    lexScore H A < lexScore H B := by
  have htail_bound : ∀ (k : ℕ),
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val),
        m * (m + 1) ^ (n - 1 - j.val)) < (m + 1) ^ k := by
    intro k
    induction k with
    | zero =>
      have hempty : (Finset.univ.filter fun j : Fin n => n - 0 ≤ j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hempty, Finset.sum_empty]
      exact Nat.pow_pos (Nat.succ_pos m)
    | succ k ih =>
      by_cases hkn : k + 1 ≤ n
      · let j0 : Fin n := ⟨n - (k + 1), by omega⟩
        have hpart : (Finset.univ.filter fun j : Fin n => n - (k + 1) ≤ j.val) =
            insert j0 (Finset.univ.filter fun j : Fin n => n - k ≤ j.val) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j0]
          omega
        have hnot : j0 ∉ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, j0]; omega
        rw [hpart, Finset.sum_insert hnot]
        have hexp : n - 1 - j0.val = k := by simp [j0]; omega
        rw [hexp]
        have hpow : (m + 1) ^ (k + 1) = m * (m + 1) ^ k + (m + 1) ^ k := by
          rw [Nat.pow_succ]; ring
        omega
      · have heq : (Finset.univ.filter fun j : Fin n => n - (k + 1) ≤ j.val) =
            (Finset.univ.filter fun j : Fin n => n - k ≤ j.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq]
        have hle : (m + 1) ^ k ≤ (m + 1) ^ (k + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ k)
        omega
  let Slt := Finset.univ.filter fun j : Fin n => j.val < i0.val
  let Sgt := Finset.univ.filter fun j : Fin n => i0.val < j.val
  have hpart_univ : ∀ (f : Fin n → ℕ),
      ∑ j : Fin n, f j = (∑ j ∈ Slt, f j) + f i0 + (∑ j ∈ Sgt, f j) := by
    intro f
    have hdisj1 : Disjoint Slt {i0} := by
      rw [Finset.disjoint_singleton_right]
      simp [Slt]
    have hdisj2 : Disjoint (Slt ∪ {i0}) Sgt := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Slt, Sgt] at hj1 hj2
      rcases hj1 with h | rfl <;> omega
    have hunion : (Slt ∪ {i0}) ∪ Sgt = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, Slt, Sgt]
      rcases lt_trichotomy j.val i0.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  unfold lexScore
  rw [hpart_univ, hpart_univ]
  have hlt_eq : (∑ j ∈ Slt, (bundle A j ∩ H j).card * (m + 1) ^ (n - 1 - j.val)) =
      ∑ j ∈ Slt, (bundle B j ∩ H j).card * (m + 1) ^ (n - 1 - j.val) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hpref j (Finset.mem_filter.mp hj).2]
  have hgt_eq : Sgt = Finset.univ.filter (fun j : Fin n => n - (n - 1 - i0.val) ≤ j.val) := by
    ext j
    simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hA_tail_le : (∑ j ∈ Sgt, (bundle A j ∩ H j).card * (m + 1) ^ (n - 1 - j.val)) <
      (m + 1) ^ (n - 1 - i0.val) := by
    calc (∑ j ∈ Sgt, (bundle A j ∩ H j).card * (m + 1) ^ (n - 1 - j.val))
        ≤ ∑ j ∈ Sgt, m * (m + 1) ^ (n - 1 - j.val) := by
          refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
          calc (bundle A j ∩ H j).card ≤ (Finset.univ : Finset (Fin m)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = m := by simp
      _ < (m + 1) ^ (n - 1 - i0.val) := by rw [hgt_eq]; exact htail_bound (n - 1 - i0.val)
  have hmid : (bundle A i0 ∩ H i0).card * (m + 1) ^ (n - 1 - i0.val) + (m + 1) ^ (n - 1 - i0.val) ≤
      (bundle B i0 ∩ H i0).card * (m + 1) ^ (n - 1 - i0.val) := by
    have h1 : (bundle A i0 ∩ H i0).card + 1 ≤ (bundle B i0 ∩ H i0).card := hlt
    calc (bundle A i0 ∩ H i0).card * (m + 1) ^ (n - 1 - i0.val) + (m + 1) ^ (n - 1 - i0.val)
        = ((bundle A i0 ∩ H i0).card + 1) * (m + 1) ^ (n - 1 - i0.val) := by ring
      _ ≤ (bundle B i0 ∩ H i0).card * (m + 1) ^ (n - 1 - i0.val) := Nat.mul_le_mul_right _ h1
  omega

/-- Bipartite augmenting-path exchange lemma on finite slot-to-good partial matchings. -/
private theorem matching_augment {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop)
    (SA SB : Finset α) (fA fB : α → β)
    (hinjA : Set.InjOn fA (SA : Set α)) (hinjB : Set.InjOn fB (SB : Set α))
    (hEA : ∀ s ∈ SA, E s (fA s)) (hEB : ∀ s ∈ SB, E s (fB s))
    (hlt : SA.card < SB.card) :
    ∃ s0 ∈ SB \ SA, ∃ f' : α → β,
      Set.InjOn f' ((insert s0 SA : Finset α) : Set α) ∧
      (∀ s ∈ insert s0 SA, E s (f' s)) := by
  classical
  let step : α → Option α := fun u =>
    if _hu : u ∈ SB then
      if hv : ∃ v ∈ SA, fA v = fB u then some (Classical.choose hv) else none
    else none
  have hstep_spec : ∀ u v, step u = some v → u ∈ SB ∧ v ∈ SA ∧ fA v = fB u := by
    intro u v h
    unfold step at h
    split_ifs at h with hu hv
    · injection h with hveq
      subst hveq
      have hc := Classical.choose_spec hv
      exact ⟨hu, hc.1, hc.2⟩
  have hstep_none : ∀ u, u ∈ SB → step u = none → ∀ v ∈ SA, fA v ≠ fB u := by
    intro u hu hnone v hv heq
    unfold step at hnone
    have hex : ∃ w ∈ SA, fA w = fB u := ⟨v, hv, heq⟩
    simp [hu, hex] at hnone
  have hstep_inj : ∀ u1 u2 v, step u1 = some v → step u2 = some v → u1 = u2 := by
    intro u1 u2 v h1 h2
    obtain ⟨hu1, _, hf1⟩ := hstep_spec u1 v h1
    obtain ⟨hu2, _, hf2⟩ := hstep_spec u2 v h2
    exact hinjB hu1 hu2 (hf1.symm.trans hf2)
  let walk : ℕ → α → Option α := fun k u =>
    Nat.rec (some u) (fun _ acc => acc.bind step) k
  have hwalk_zero : ∀ u, walk 0 u = some u := fun _ => rfl
  have hwalk_succ : ∀ k u, walk (k + 1) u = (walk k u).bind step := fun _ _ => rfl
  have hwalk_pos_mem_SA : ∀ k u v, walk (k + 1) u = some v → v ∈ SA := by
    intro k u v h
    rw [hwalk_succ] at h
    cases hw : walk k u with
    | none => rw [hw] at h; cases h
    | some w =>
      rw [hw] at h
      exact (hstep_spec w v h).2.1
  have hwalk_inj_along : ∀ s, s ∉ SA → ∀ i j x,
      walk i s = some x → walk j s = some x → i = j := by
    intro s hs i
    induction i with
    | zero =>
      intro j x hi hj
      rw [hwalk_zero] at hi
      injection hi with hxs
      subst hxs
      cases j with
      | zero => rfl
      | succ j' => exact (hs (hwalk_pos_mem_SA j' s s hj)).elim
    | succ i' ih =>
      intro j x hi hj
      cases j with
      | zero =>
        rw [hwalk_zero] at hj
        injection hj with hxs
        subst hxs
        exact (hs (hwalk_pos_mem_SA i' s s hi)).elim
      | succ j' =>
        rw [hwalk_succ] at hi hj
        cases hwi : walk i' s with
        | none => rw [hwi] at hi; cases hi
        | some wi =>
          cases hwj : walk j' s with
          | none => rw [hwj] at hj; cases hj
          | some wj =>
            rw [hwi] at hi; rw [hwj] at hj
            have hweq := hstep_inj wi wj x hi hj
            subst hweq
            exact congrArg Nat.succ (ih j' wi hwi hwj)
  have hterm : ∀ s ∈ SB \ SA, ∃ k u, walk k s = some u ∧ step u = none := by
    intro s hs
    have hsnotA : s ∉ SA := (Finset.mem_sdiff.mp hs).2
    have hnone_ex : ∃ n, walk n s = none := by
      by_contra hall
      push Not at hall
      let g : Fin (Fintype.card α + 1) → α := fun i =>
        Option.get (walk i.val s) (Option.isSome_iff_ne_none.mpr (hall i.val))
      have hginj : Function.Injective g := by
        intro i j hij
        have hi : walk i.val s = some (g i) := (Option.some_get _).symm
        have hj : walk j.val s = some (g j) := (Option.some_get _).symm
        rw [hij] at hi
        exact Fin.ext (hwalk_inj_along s hsnotA i.val j.val (g j) hi hj)
      have hcard := Fintype.card_le_of_injective g hginj
      rw [Fintype.card_fin] at hcard
      omega
    let m := @Nat.find (fun n => walk n s = none) (Classical.decPred _) hnone_ex
    have hm_none : walk m s = none := @Nat.find_spec (fun n => walk n s = none) (Classical.decPred _) hnone_ex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, hwalk_zero] at hm_none
      cases hm_none
    have hprev : walk (m - 1) s ≠ none := @Nat.find_min (fun n => walk n s = none) (Classical.decPred _) hnone_ex (m - 1) (by omega)
    cases hw : walk (m - 1) s with
    | none => exact (hprev hw).elim
    | some u =>
      refine ⟨m - 1, u, hw, ?_⟩
      have hstep_m : walk ((m - 1) + 1) s = none := by
        have hm_eq : m - 1 + 1 = m := by omega
        rw [hm_eq]; exact hm_none
      rw [hwalk_succ, hw] at hstep_m
      exact hstep_m
  have hex_good : ∃ s0 ∈ SB \ SA, ∃ k u, walk k s0 = some u ∧ step u = none ∧ u ∈ SB := by
    by_contra hnone
    push Not at hnone
    let endpoint : α → α := fun s =>
      if hs : s ∈ SB \ SA then Classical.choose (Classical.choose_spec (hterm s hs)) else s
    have hend_maps : Set.MapsTo endpoint ((SB \ SA : Finset α) : Set α) ((SA \ SB : Finset α) : Set α) := by
      intro s hs
      have hs' : s ∈ SB \ SA := hs
      simp only [endpoint, hs', dite_true]
      let k := Classical.choose (hterm s hs')
      let u := Classical.choose (Classical.choose_spec (hterm s hs'))
      have hu_spec : walk k s = some u ∧ step u = none :=
        Classical.choose_spec (Classical.choose_spec (hterm s hs'))
      have hunotB : u ∉ SB := hnone s hs' k u hu_spec.1 hu_spec.2
      have hkpos : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        have hw0 : walk 0 s = some u := hk' ▸ hu_spec.1
        rw [hwalk_zero] at hw0
        injection hw0 with hsu
        exact hunotB (hsu ▸ (Finset.mem_sdiff.mp hs').1)
      have huA : u ∈ SA := by
        have hk_eq : (k - 1) + 1 = k := by omega
        have hwk : walk ((k - 1) + 1) s = some u := hk_eq.symm ▸ hu_spec.1
        exact hwalk_pos_mem_SA (k - 1) s u hwk
      exact Finset.mem_sdiff.mpr ⟨huA, hunotB⟩
    have hend_inj : Set.InjOn endpoint ((SB \ SA : Finset α) : Set α) := by
      intro s1 hs1 s2 hs2 heq
      have hs1' : s1 ∈ SB \ SA := hs1
      have hs2' : s2 ∈ SB \ SA := hs2
      simp only [endpoint, hs1', hs2', dite_true] at heq
      let k1 := Classical.choose (hterm s1 hs1')
      let k2 := Classical.choose (hterm s2 hs2')
      have hw1 : walk k1 s1 = some (Classical.choose (Classical.choose_spec (hterm s1 hs1'))) :=
        (Classical.choose_spec (Classical.choose_spec (hterm s1 hs1'))).1
      have hw2 : walk k2 s2 = some (Classical.choose (Classical.choose_spec (hterm s2 hs2'))) :=
        (Classical.choose_spec (Classical.choose_spec (hterm s2 hs2'))).1
      rw [← heq] at hw2
      have hback : ∀ d a1 a2 x, a1 ∉ SA → a2 ∉ SA → walk d a1 = some x →
          ∀ d2, walk d2 a2 = some x → a1 = a2 := by
        intro d
        induction d with
        | zero =>
          intro a1 a2 x ha1 _ h1 d2 h2
          rw [hwalk_zero] at h1; injection h1 with hx; subst hx
          cases d2 with
          | zero => rw [hwalk_zero] at h2; injection h2 with h; exact h.symm
          | succ d2' => exact (ha1 (hwalk_pos_mem_SA d2' a2 a1 h2)).elim
        | succ d' ih =>
          intro a1 a2 x ha1 ha2 h1 d2 h2
          cases d2 with
          | zero =>
            rw [hwalk_zero] at h2; injection h2 with hx; subst hx
            exact (ha2 (hwalk_pos_mem_SA d' a1 a2 h1)).elim
          | succ d2' =>
            rw [hwalk_succ] at h1 h2
            cases hw1' : walk d' a1 with
            | none => rw [hw1'] at h1; cases h1
            | some w1 =>
              cases hw2' : walk d2' a2 with
              | none => rw [hw2'] at h2; cases h2
              | some w2 =>
                rw [hw1'] at h1; rw [hw2'] at h2
                have hweq := hstep_inj w1 w2 x h1 h2
                subst hweq
                exact ih a1 a2 w1 ha1 ha2 hw1' d2' hw2'
      exact hback k1 s1 s2 _ (Finset.mem_sdiff.mp hs1').2 (Finset.mem_sdiff.mp hs2').2 hw1 k2 hw2
    have hcard_le : (SB \ SA).card ≤ (SA \ SB).card :=
      Finset.card_le_card_of_injOn endpoint hend_maps hend_inj
    have h1 := Finset.card_inter_add_card_sdiff SB SA
    have h2 := Finset.card_inter_add_card_sdiff SA SB
    rw [Finset.inter_comm] at h1
    omega
  obtain ⟨s0, hs0, k, u, hwk, hstep_u, huB⟩ := hex_good
  have hwalk_some_le : ∀ j ≤ k, ∃ x, walk j s0 = some x := by
    intro j hj
    cases hw : walk j s0 with
    | some x => exact ⟨x, rfl⟩
    | none =>
      exfalso
      have hprop : ∀ d, walk (j + d) s0 = none := by
        intro d
        induction d with
        | zero => exact hw
        | succ d' ih => rw [← Nat.add_assoc, hwalk_succ, ih]; rfl
      have hkeq : j + (k - j) = k := by omega
      have hn := hprop (k - j)
      rw [hkeq, hwk] at hn
      cases hn
  let P : Finset α := (Finset.range (k + 1)).biUnion fun j => (walk j s0).toFinset
  have hmemP : ∀ x, x ∈ P ↔ ∃ j ≤ k, walk j s0 = some x := by
    intro x
    simp only [P, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset, Option.mem_def, Nat.lt_succ_iff]
  have hP_sub_SB : P ⊆ SB := by
    intro x hx
    obtain ⟨j, hjk, hwj⟩ := (hmemP x).mp hx
    by_cases hjeq : j = k
    · subst hjeq; rw [hwk] at hwj; injection hwj with hxu; subst hxu; exact huB
    · have hjlt : j + 1 ≤ k := by omega
      obtain ⟨y, hwy⟩ := hwalk_some_le (j + 1) hjlt
      rw [hwalk_succ, hwj] at hwy
      exact (hstep_spec x y hwy).1
  let f' : α → β := fun x => if x ∈ P then fB x else fA x
  refine ⟨s0, hs0, f', ?_, ?_⟩
  · intro x hx y hy hxy
    have hs0_in_P : s0 ∈ P := (hmemP s0).mpr ⟨0, Nat.zero_le k, rfl⟩
    have hx_mem : x ∈ P ∨ x ∈ SA := by
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact Or.inl hs0_in_P
      · exact Or.inr hxA
    have hy_mem : y ∈ P ∨ y ∈ SA := by
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact Or.inl hs0_in_P
      · exact Or.inr hyA
    by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
    · simp only [f', hxP, hyP, ite_true] at hxy
      exact hinjB (hP_sub_SB hxP) (hP_sub_SB hyP) hxy
    · exfalso
      simp only [f', hxP, hyP, ite_true, ite_false] at hxy
      have hyA : y ∈ SA := hy_mem.resolve_left hyP
      obtain ⟨j, hjk, hwj⟩ := (hmemP x).mp hxP
      by_cases hjeq : j = k
      · subst hjeq; rw [hwk] at hwj; injection hwj with hxu; subst hxu
        exact hstep_none u huB hstep_u y hyA hxy.symm
      · have hjlt : j + 1 ≤ k := by omega
        obtain ⟨z, hwz⟩ := hwalk_some_le (j + 1) hjlt
        rw [hwalk_succ, hwj] at hwz
        obtain ⟨_, hzA, hfz⟩ := hstep_spec x z hwz
        have hzy : z = y := hinjA hzA hyA (hfz.trans hxy)
        subst hzy
        have hzP : z ∈ P := (hmemP z).mpr ⟨j + 1, hjlt, by rw [hwalk_succ, hwj]; exact hwz⟩
        exact hyP hzP
    · exfalso
      simp only [f', hxP, hyP, ite_true, ite_false] at hxy
      have hxA : x ∈ SA := hx_mem.resolve_left hxP
      obtain ⟨j, hjk, hwj⟩ := (hmemP y).mp hyP
      by_cases hjeq : j = k
      · subst hjeq; rw [hwk] at hwj; injection hwj with hyu; subst hyu
        exact hstep_none u huB hstep_u x hxA hxy
      · have hjlt : j + 1 ≤ k := by omega
        obtain ⟨z, hwz⟩ := hwalk_some_le (j + 1) hjlt
        rw [hwalk_succ, hwj] at hwz
        obtain ⟨_, hzA, hfz⟩ := hstep_spec y z hwz
        have hzx : z = x := hinjA hzA hxA (hfz.trans hxy.symm)
        subst hzx
        have hzP : z ∈ P := (hmemP z).mpr ⟨j + 1, hjlt, by rw [hwalk_succ, hwj]; exact hwz⟩
        exact hxP hzP
    · simp only [f', hxP, hyP, ite_false] at hxy
      exact hinjA (hx_mem.resolve_left hxP) (hy_mem.resolve_left hyP) hxy
  · intro s hs
    have hs0_in_P : s0 ∈ P := (hmemP s0).mpr ⟨0, Nat.zero_le k, rfl⟩
    by_cases hsP : s ∈ P
    · simp only [f', hsP, ite_true]
      exact hEB s (hP_sub_SB hsP)
    · simp only [f', hsP, ite_false]
      rcases Finset.mem_insert.mp hs with rfl | hsA
      · exact (hsP hs0_in_P).elim
      · exact hEA s hsA

/-- Any partial slot-to-good matching on `Σ i : Fin n, Fin (serialQuota n m i)` extends to a
    complete allocation `A ∈ quotaSet n m` preserving all matched high-value pairs. -/
private theorem extend_matching_to_quotaSet {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n + 1)
    (H : Profile n m)
    (S : Finset (Σ i : Fin n, Fin (serialQuota n m i)))
    (f : (Σ i : Fin n, Fin (serialQuota n m i)) → Fin m)
    (hinj : Set.InjOn f (S : Set (Σ i : Fin n, Fin (serialQuota n m i))))
    (hH : ∀ s ∈ S, f s ∈ H s.1) :
    ∃ A ∈ quotaSet n m, ∀ i : Fin n,
      (S.filter fun s => s.1 = i).card ≤ (bundle A i ∩ H i).card := by
  classical
  let Slots := Σ i : Fin n, Fin (serialQuota n m i)
  have hcard_slots : Fintype.card Slots = m := by
    change Fintype.card (Σ i : Fin n, Fin (serialQuota n m i)) = m
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact sum_serialQuota hn hm
  let img := S.image f
  have himg_card : img.card = S.card := Finset.card_image_of_injOn hinj
  have hrem_card : (Finset.univ \ S).card = (Finset.univ \ img).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_slots,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg_card]
  have hequiv_rem : (Finset.univ \ S : Finset Slots) ≃ (Finset.univ \ img : Finset (Fin m)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hrem_card)
  let F : Slots → Fin m := fun s =>
    if hs : s ∈ S then f s
    else (hequiv_rem ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩).val
  have hFinj : Function.Injective F := by
    intro s1 s2 heq
    by_cases h1 : s1 ∈ S <;> by_cases h2 : s2 ∈ S
    · simp only [F, h1, h2, dite_true] at heq
      exact hinj h1 h2 heq
    · exfalso
      simp only [F, h1, h2, dite_true, dite_false] at heq
      have hmem := (hequiv_rem ⟨s2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s2, h2⟩⟩).property
      rw [← heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem f h1)
    · exfalso
      simp only [F, h1, h2, dite_true, dite_false] at heq
      have hmem := (hequiv_rem ⟨s1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s1, h1⟩⟩).property
      rw [heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem f h2)
    · simp only [F, h1, h2, dite_false] at heq
      have hsub := hequiv_rem.injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  have hFbij : Function.Bijective F :=
    (Fintype.bijective_iff_injective_and_card F).mpr ⟨hFinj, by rw [hcard_slots, Fintype.card_fin]⟩
  let e : Slots ≃ Fin m := Equiv.ofBijective F hFbij
  let A : Allocation n m := fun g => (e.symm g).1
  refine ⟨A, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ A, fun i => ?_⟩
    have hbe : bundle A i = (Finset.univ : Finset (Fin (serialQuota n m i))).image
        (fun r => e ⟨i, r⟩) := by
      ext g
      simp only [mem_bundle_iff, A, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hpair : ∃ r : Fin (serialQuota n m i), (⟨i, r⟩ : Slots) = e.symm g := by
          rcases hs : e.symm g with ⟨i', r'⟩
          simp only [hs] at h
          subst h
          exact ⟨r', rfl⟩
        obtain ⟨r, hr⟩ := hpair
        exact ⟨r, by rw [hr, Equiv.apply_symm_apply]⟩
      · rintro ⟨r, rfl⟩
        simp
    rw [hbe, Finset.card_image_of_injective _ (fun r1 r2 hr => by
      have h := e.injective hr
      exact eq_of_heq (Sigma.mk.inj h).2), Finset.card_univ, Fintype.card_fin]
  · intro i
    have himg_sub : (S.filter fun s => s.1 = i).image f ⊆ bundle A i ∩ H i := by
      intro g hg
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hsS, hsi⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_inter, mem_bundle_iff]
      refine ⟨?_, hsi ▸ hH s hsS⟩
      have hefs : e s = f s := by
        change F s = f s
        simp [F, hsS]
      simp only [A, ← hefs, Equiv.symm_apply_apply, hsi]
    have hcard_le := Finset.card_le_card himg_sub
    have hinj_sub : Set.InjOn f ((S.filter fun s => s.1 = i : Finset Slots) : Set Slots) :=
      hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    rw [Finset.card_image_of_injOn hinj_sub] at hcard_le
    exact hcard_le

/-- Build a partial slot matching from any allocation whose high counts respect `serialQuota`. -/
private theorem build_partial_matching {n m : ℕ} (H : Profile n m) (X : Allocation n m)
    (hm_pos : 0 < m)
    (hXq : ∀ i : Fin n, (bundle X i ∩ H i).card ≤ serialQuota n m i) :
    ∃ (SX : Finset (Σ i : Fin n, Fin (serialQuota n m i)))
      (fX : (Σ i : Fin n, Fin (serialQuota n m i)) → Fin m),
      Set.InjOn fX (SX : Set (Σ i : Fin n, Fin (serialQuota n m i))) ∧
      (∀ s ∈ SX, fX s ∈ H s.1) ∧
      (∀ i : Fin n, (SX.filter fun s => s.1 = i).card = (bundle X i ∩ H i).card) ∧
      SX.card = ∑ i : Fin n, (bundle X i ∩ H i).card := by
  classical
  let Slots := Σ i : Fin n, Fin (serialQuota n m i)
  let eX : ∀ i : Fin n, Fin (bundle X i ∩ H i).card ≃ ↥(bundle X i ∩ H i) := fun i =>
    (Finset.equivFin (bundle X i ∩ H i)).symm
  let SX : Finset Slots := Finset.univ.filter fun s => s.2.val < (bundle X s.1 ∩ H s.1).card
  let fX : Slots → Fin m := fun s =>
    if hs : s.2.val < (bundle X s.1 ∩ H s.1).card then
      (eX s.1 ⟨s.2.val, hs⟩).val
    else ⟨0, hm_pos⟩
  have hcnt : ∀ i : Fin n, (SX.filter fun s => s.1 = i).card = (bundle X i ∩ H i).card := by
    intro i
    have heq : (SX.filter fun s => s.1 = i) =
        (Finset.univ : Finset (Fin (bundle X i ∩ H i).card)).image
          (fun r => (⟨i, ⟨r.val, by have := hXq i; omega⟩⟩ : Slots)) := by
      ext s
      simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hlt_s, rfl⟩
        exact ⟨⟨s.2.val, hlt_s⟩, by cases s; rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨r.isLt, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
      have h := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hab).2)
      exact Fin.ext h), Finset.card_univ, Fintype.card_fin]
  refine ⟨SX, fX, ?_, ?_, hcnt, ?_⟩
  · intro s1 hs1 s2 hs2 heq
    have h1 : s1.2.val < (bundle X s1.1 ∩ H s1.1).card := (Finset.mem_filter.mp hs1).2
    have h2 : s2.2.val < (bundle X s2.1 ∩ H s2.1).card := (Finset.mem_filter.mp hs2).2
    simp only [fX, h1, h2, dite_true] at heq
    have hm1 := (Finset.mem_inter.mp (eX s1.1 ⟨s1.2.val, h1⟩).property).1
    have hm2 := (Finset.mem_inter.mp (eX s2.1 ⟨s2.2.val, h2⟩).property).1
    rw [mem_bundle_iff] at hm1 hm2
    have hi_eq : s1.1 = s2.1 := by rw [← hm1, heq, hm2]
    cases s1 with | mk i1 r1 =>
    cases s2 with | mk i2 r2 =>
    simp only at hi_eq heq h1 h2
    subst hi_eq
    have hr := (eX i1).injective (Subtype.ext heq)
    have hval : r1.val = r2.val := by simpa using congrArg Fin.val hr
    exact congrArg (Sigma.mk i1) (Fin.ext hval)
  · intro s hs
    have h1 : s.2.val < (bundle X s.1 ∩ H s.1).card := (Finset.mem_filter.mp hs).2
    simp only [fX, h1, dite_true]
    exact (Finset.mem_inter.mp (eX s.1 ⟨s.2.val, h1⟩).property).2
  · have hpart : SX.card = ∑ i : Fin n, (SX.filter fun s => s.1 = i).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext s; simp
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    exact Finset.sum_congr rfl fun i _ => hcnt i

/-- Every lexicographic maximizer in `quotaSet n m` also maximizes total high-value assignments
    across all quota-respecting partial matchings. -/
private theorem lexMax_maximizes_total_high {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n + 1)
    (H : Profile n m) (A : Allocation n m)
    (hAQ : A ∈ quotaSet n m) (hmax : ∀ B ∈ quotaSet n m, lexScore H B ≤ lexScore H A)
    (B : Allocation n m) (hBq : ∀ i : Fin n, (bundle B i ∩ H i).card ≤ serialQuota n m i) :
    ∑ i : Fin n, (bundle B i ∩ H i).card ≤ ∑ i : Fin n, (bundle A i ∩ H i).card := by
  classical
  by_contra hlt
  push Not at hlt
  let Slots := Σ i : Fin n, Fin (serialQuota n m i)
  have hm_pos : 0 < m := by
    have hle : ∑ i : Fin n, (bundle B i ∩ H i).card ≤ m := by
      calc ∑ i : Fin n, (bundle B i ∩ H i).card
          ≤ ∑ i : Fin n, (bundle B i).card :=
            Finset.sum_le_sum fun i _ => Finset.card_le_card Finset.inter_subset_left
        _ = m := sum_card_bundle B
    omega
  have hAQ' : ∀ i, (bundle A i).card = serialQuota n m i := (Finset.mem_filter.mp hAQ).2
  have hcardA_le : ∀ i, (bundle A i ∩ H i).card ≤ serialQuota n m i := fun i => by
    calc (bundle A i ∩ H i).card ≤ (bundle A i).card := Finset.card_le_card Finset.inter_subset_left
      _ = serialQuota n m i := hAQ' i
  obtain ⟨SA, fA, hinjA, hHA, hcntA, hcardA⟩ := build_partial_matching H A hm_pos hcardA_le
  obtain ⟨SB, fB, hinjB, hHB, _, hcardB⟩ := build_partial_matching H B hm_pos hBq
  have hltS : SA.card < SB.card := by omega
  obtain ⟨s0, hs0, f', hinj', hH'⟩ :=
    matching_augment (fun (s : Slots) (g : Fin m) => g ∈ H s.1) SA SB fA fB hinjA hinjB hHA hHB hltS
  obtain ⟨A', hA'Q, hA'ge⟩ :=
    extend_matching_to_quotaSet hn hm H (insert s0 SA) f' hinj' hH'
  have hs0notA : s0 ∉ SA := (Finset.mem_sdiff.mp hs0).2
  have hge_all : ∀ i : Fin n, (bundle A i ∩ H i).card ≤ (bundle A' i ∩ H i).card := by
    intro i
    calc (bundle A i ∩ H i).card = (SA.filter fun s => s.1 = i).card := (hcntA i).symm
      _ ≤ ((insert s0 SA).filter fun s => s.1 = i).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert s0 SA))
      _ ≤ (bundle A' i ∩ H i).card := hA'ge i
  have hgt_s0 : (bundle A s0.1 ∩ H s0.1).card < (bundle A' s0.1 ∩ H s0.1).card := by
    have hfilt : ((insert s0 SA).filter fun s => s.1 = s0.1) =
        insert s0 (SA.filter fun s => s.1 = s0.1) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hs, hsi⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hs, hsi⟩
      · rintro (rfl | ⟨hs, hsi⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr hs, hsi⟩
    have hnot_filt : s0 ∉ SA.filter (fun s => s.1 = s0.1) := fun h => hs0notA (Finset.mem_filter.mp h).1
    have hge := hA'ge s0.1
    rw [hfilt, Finset.card_insert_of_notMem hnot_filt, hcntA s0.1] at hge
    omega
  have hex_nat : ∃ k : ℕ, ∃ hk : k < n, (bundle A ⟨k, hk⟩ ∩ H ⟨k, hk⟩).card <
      (bundle A' ⟨k, hk⟩ ∩ H ⟨k, hk⟩).card := ⟨s0.1.val, s0.1.isLt, hgt_s0⟩
  let k0 := Nat.find hex_nat
  obtain ⟨hk0, hlt0⟩ := Nat.find_spec hex_nat
  have hpref : ∀ j : Fin n, j.val < k0 →
      (bundle A j ∩ H j).card = (bundle A' j ∩ H j).card := by
    intro j hj
    have hnot := Nat.find_min hex_nat hj
    push Not at hnot
    exact le_antisymm (hge_all j) (hnot j.isLt)
  have hscore := lexScore_strict_of_prefix_eq H A A' ⟨k0, hk0⟩ hpref hlt0
  have hle := hmax A' hA'Q
  omega

/-- General multi-agent universal recovery theorem for `n ≥ 1`, `m ≤ n + 1`:
    a single `(q, p)`-independent lexicographic fixed-quota mechanism satisfies
    `Truthful ∧ EF1 ∧ ParetoOptimal` simultaneously for every real `0 < q < p`. -/
theorem serial_quota_universal_m_le_succ_n_proof :
    ∀ (n m : ℕ), 1 ≤ n → m ≤ n + 1 →
      ∃ (M : Mechanism n m),
        ∀ (q p : ℝ), 0 < q → q < p →
          Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) := by
  classical
  intro n m hn hm
  have hne := quotaSet_nonempty hn hm
  let M : Mechanism n m := fun H =>
    Classical.choose (Finset.exists_max_image (quotaSet n m) (lexScore H) hne)
  have hMQ : ∀ H, M H ∈ quotaSet n m := fun H =>
    (Classical.choose_spec (Finset.exists_max_image (quotaSet n m) (lexScore H) hne)).1
  have hMmax : ∀ H B, B ∈ quotaSet n m → lexScore H B ≤ lexScore H (M H) := fun H B hB =>
    (Classical.choose_spec (Finset.exists_max_image (quotaSet n m) (lexScore H) hne)).2 B hB
  have hMcard : ∀ H i, (bundle (M H) i).card = serialQuota n m i := fun H i =>
    (Finset.mem_filter.mp (hMQ H)).2 i
  refine ⟨M, fun q p hq hqp => ⟨?_, ?_, ?_⟩⟩
  · -- Truthful
    intro H i H'
    let Hupd := Function.update H i H'
    have hpref_eq : ∀ k (hk : k < i.val),
        (bundle (M Hupd) ⟨k, by omega⟩ ∩ H ⟨k, by omega⟩).card =
          (bundle (M H) ⟨k, by omega⟩ ∩ H ⟨k, by omega⟩).card := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        let j : Fin n := ⟨k, by omega⟩
        have hHupd_le : ∀ r : Fin n, r.val ≤ k → Hupd r = H r := by
          intro r hr
          have hrne : r ≠ i := fun h => by subst h; omega
          simp [Hupd, hrne]
        have hpref : ∀ r : Fin n, r.val < k →
            (bundle (M Hupd) r ∩ H r).card = (bundle (M H) r ∩ H r).card := fun r hr =>
          ih r.val hr (by omega)
        have hle1 : (bundle (M Hupd) j ∩ H j).card ≤ (bundle (M H) j ∩ H j).card := by
          by_contra hgt
          push Not at hgt
          have hs := lexScore_strict_of_prefix_eq H (M H) (M Hupd) j
            (fun r hr => (hpref r hr).symm) hgt
          have hm1 := hMmax H (M Hupd) (hMQ Hupd)
          omega
        have hle2 : (bundle (M H) j ∩ H j).card ≤ (bundle (M Hupd) j ∩ H j).card := by
          by_contra hgt
          push Not at hgt
          have hpref' : ∀ r : Fin n, r.val < j.val →
              (bundle (M Hupd) r ∩ Hupd r).card = (bundle (M H) r ∩ Hupd r).card := by
            intro r hr
            have hrk : r.val ≤ k := by simp only [j] at hr; omega
            rw [hHupd_le r hrk]
            exact hpref r hr
          have hgt' : (bundle (M Hupd) j ∩ Hupd j).card < (bundle (M H) j ∩ Hupd j).card := by
            rw [hHupd_le j (le_refl k)]
            exact hgt
          have hs := lexScore_strict_of_prefix_eq Hupd (M Hupd) (M H) j hpref' hgt'
          have hm2 := hMmax Hupd (M H) (hMQ H)
          omega
        exact le_antisymm hle1 hle2
    have hi_le : (bundle (M Hupd) i ∩ H i).card ≤ (bundle (M H) i ∩ H i).card := by
      by_contra hgt
      push Not at hgt
      have hs := lexScore_strict_of_prefix_eq H (M H) (M Hupd) i
        (fun r hr => (hpref_eq r.val hr).symm) hgt
      have hm1 := hMmax H (M Hupd) (hMQ Hupd)
      omega
    rw [bundleVal_eq, bundleVal_eq, hMcard, hMcard]
    have hiR : ((bundle (M Hupd) i ∩ H i).card : ℝ) ≤ ((bundle (M H) i ∩ H i).card : ℝ) := by
      exact_mod_cast hi_le
    nlinarith
  · -- EF1
    intro H i j
    by_cases hij : i = j
    · subst hij; exact Or.inl le_rfl
    by_cases hqj1 : serialQuota n m j ≤ 1
    · by_cases hqj0 : (bundle (M H) j).card = 0
      · left
        have hemp : bundle (M H) j = ∅ := Finset.card_eq_zero.mp hqj0
        rw [hemp, bundleVal, Finset.sum_empty]
        exact bundleVal_nonneg (le_of_lt hq) (le_of_lt hqp) (H i) (bundle (M H) i)
      · have hqj_eq1 : (bundle (M H) j).card = 1 := by have := hMcard H j; omega
        obtain ⟨g, hgeq⟩ := Finset.card_eq_one.mp hqj_eq1
        refine Or.inr ⟨g, by rw [hgeq]; exact Finset.mem_singleton_self g, ?_⟩
        rw [hgeq, Finset.erase_singleton, bundleVal, Finset.sum_empty]
        exact bundleVal_nonneg (le_of_lt hq) (le_of_lt hqp) (H i) (bundle (M H) i)
    · have hm_gt : ¬ m ≤ n := by
        intro hle
        have hqdef : serialQuota n m j ≤ 1 := by
          unfold serialQuota; simp only [hle, ite_true]; split_ifs <;> omega
        exact hqj1 hqdef
      have hj_last : j.val = n - 1 := by
        unfold serialQuota at hqj1
        simp only [hm_gt, ite_false] at hqj1
        by_cases hlt : j.val + 1 < n
        · simp only [hlt, ite_true] at hqj1; omega
        · omega
      have hi_lt : i.val + 1 < n := by
        have hne : i.val ≠ n - 1 := fun hv => hij (Fin.ext (hv.trans hj_last.symm))
        omega
      have hqi : (bundle (M H) i).card = 1 := by
        rw [hMcard H i]; unfold serialQuota; simp [hm_gt, hi_lt]
      have hqj : (bundle (M H) j).card = 2 := by
        rw [hMcard H j]; unfold serialQuota
        have hnot : ¬ j.val + 1 < n := by omega
        simp [hm_gt, hnot]
      obtain ⟨gi, hgi_eq⟩ := Finset.card_eq_one.mp hqi
      have hne_j : (bundle (M H) j).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨gj, hgj⟩ := hne_j
      by_cases hgiH : gi ∈ H i
      · refine Or.inr ⟨gj, hgj, ?_⟩
        have hcard1 : ((bundle (M H) j).erase gj).card = 1 := by
          rw [Finset.card_erase_of_mem hgj, hqj]
        have hup : bundleVal q p (H i) ((bundle (M H) j).erase gj) ≤ p := by
          have h := bundleVal_le_card_mul_p (le_of_lt hqp) (H i) ((bundle (M H) j).erase gj)
          rw [hcard1] at h; simpa using h
        have hlo : bundleVal q p (H i) (bundle (M H) i) = p := by
          rw [hgi_eq, bundleVal, Finset.sum_singleton, itemVal]; simp [hgiH]
        linarith
      · have hdisj_Hi : ∀ g ∈ bundle (M H) j, g ∉ H i := by
          intro g hg hgH
          let A' : Allocation n m := fun x =>
            if x = g then i else if x = gi then j else M H x
          have hgi_mem : gi ∈ bundle (M H) i := by rw [hgi_eq]; exact Finset.mem_singleton_self gi
          have hg_ne_gi : g ≠ gi := by
            intro h
            have hi_eq := (mem_bundle_iff (M H) i gi).mp hgi_mem
            have hj_eq := (mem_bundle_iff (M H) j g).mp hg
            rw [h] at hj_eq
            exact hij (hi_eq.symm.trans hj_eq)
          have hA'_bundle : ∀ r : Fin n,
              bundle A' r =
                if r = i then {g}
                else if r = j then insert gi ((bundle (M H) j).erase g)
                else bundle (M H) r := by
            intro r
            ext x
            simp only [mem_bundle_iff, A']
            by_cases hri : r = i
            · subst hri
              simp only [ite_true, Finset.mem_singleton]
              by_cases hxg : x = g
              · simp [hxg]
              · by_cases hxgi : x = gi
                · subst hxgi; simp [hg_ne_gi.symm, Ne.symm hij]
                · simp only [hxg, hxgi, ite_false]
                  constructor
                  · intro h
                    have hx_in : x ∈ bundle (M H) r := (mem_bundle_iff (M H) r x).mpr h
                    rw [hgi_eq, Finset.mem_singleton] at hx_in
                    exact (hxgi hx_in).elim
                  · intro h; exact False.elim h
            · by_cases hrj : r = j
              · subst hrj
                simp only [hri, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase, mem_bundle_iff]
                by_cases hxg : x = g
                · simp [hxg, Ne.symm hri, hg_ne_gi]
                · by_cases hxgi : x = gi
                  · simp [hxgi, hg_ne_gi.symm]
                  · simp [hxg, hxgi]
              · simp only [hri, hrj, ite_false, mem_bundle_iff]
                by_cases hxg : x = g
                · subst hxg
                  have hjx := (mem_bundle_iff (M H) j x).mp hg
                  simp [Ne.symm hri, hjx, Ne.symm hrj]
                · by_cases hxgi : x = gi
                  · subst hxgi
                    have hix := (mem_bundle_iff (M H) i x).mp hgi_mem
                    simp [hxg, Ne.symm hrj, hix, Ne.symm hri]
                  · simp [hxg, hxgi]
          have hA'Q : A' ∈ quotaSet n m := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ A', fun r => ?_⟩
            rw [hA'_bundle r]
            by_cases hri : r = i
            · subst hri; simp [Finset.card_singleton, ← hqi, hMcard]
            · by_cases hrj : r = j
              · subst hrj
                have hgi_not_j : gi ∉ (bundle (M H) r).erase g := fun h =>
                  Finset.disjoint_left.mp (bundle_disjoint (M H) hij) hgi_mem (Finset.mem_erase.mp h).2
                simp only [hri, ite_false, ite_true]
                rw [Finset.card_insert_of_notMem hgi_not_j, Finset.card_erase_of_mem hg, hqj, ← hMcard H r, hqj]
              · simp [hri, hrj, hMcard H r]
          have hpref : ∀ r : Fin n, r.val < i.val →
              (bundle (M H) r ∩ H r).card = (bundle A' r ∩ H r).card := by
            intro r hr
            have hri : r ≠ i := fun h => by subst h; omega
            have hrj : r ≠ j := fun h => by subst h; omega
            rw [hA'_bundle r]; simp [hri, hrj]
          have hlt_i : (bundle (M H) i ∩ H i).card < (bundle A' i ∩ H i).card := by
            rw [hgi_eq, hA'_bundle i]; simp only [ite_true]
            have h0 : ({gi} ∩ H i : Finset (Fin m)) = ∅ := by
              ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro rfl; exact hgiH
            have h1 : ({g} ∩ H i : Finset (Fin m)) = {g} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
              exact ⟨And.left, fun h => ⟨h, h ▸ hgH⟩⟩
            rw [h0, h1, Finset.card_empty, Finset.card_singleton]
            omega
          have hscore := lexScore_strict_of_prefix_eq H (M H) A' i hpref hlt_i
          have hle := hMmax H A' hA'Q
          omega
        refine Or.inr ⟨gj, hgj, ?_⟩
        have hinter_empty : ((bundle (M H) j).erase gj) ∩ H i = ∅ := by
          ext g
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          intro ⟨_, hgj_mem⟩ hgH
          exact hdisj_Hi g hgj_mem hgH
        have hcard1 : ((bundle (M H) j).erase gj).card = 1 := by
          rw [Finset.card_erase_of_mem hgj, hqj]
        have hval_j : bundleVal q p (H i) ((bundle (M H) j).erase gj) = q := by
          rw [bundleVal_eq, hcard1, hinter_empty, Finset.card_empty]
          push_cast; ring
        have hval_i : bundleVal q p (H i) (bundle (M H) i) = q := by
          rw [hgi_eq, bundleVal, Finset.sum_singleton, itemVal]; simp [hgiH]
        linarith
  · -- ParetoOptimal
    intro H
    rintro ⟨B, hge, i0, hgt⟩
    have hsum_gt : ∑ i : Fin n, (bundle (M H) i ∩ H i).card <
        ∑ i : Fin n, (bundle B i ∩ H i).card := by
      have hu_sum : ∑ i : Fin n, agentUtil q p H (M H) i < ∑ i : Fin n, agentUtil q p H B i :=
        Finset.sum_lt_sum (fun i _ => hge i) ⟨i0, Finset.mem_univ i0, hgt⟩
      have heq_sum : ∀ A : Allocation n m,
          ∑ i : Fin n, agentUtil q p H A i =
            (m : ℝ) * q + ((∑ i : Fin n, (bundle A i ∩ H i).card : ℕ) : ℝ) * (p - q) := by
        intro A
        have h1 : ∑ i : Fin n, agentUtil q p H A i =
            ∑ i : Fin n, (((bundle A i).card : ℝ) * q + ((bundle A i ∩ H i).card : ℝ) * (p - q)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact bundleVal_eq q p (H i) (bundle A i)
        rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have hc : (∑ i : Fin n, ((bundle A i).card : ℝ)) = (m : ℝ) := by
          exact_mod_cast sum_card_bundle A
        rw [hc]
        push_cast
        rfl
      rw [heq_sum (M H), heq_sum B] at hu_sum
      have hltR : ((∑ i : Fin n, (bundle (M H) i ∩ H i).card : ℕ) : ℝ) <
          ((∑ i : Fin n, (bundle B i ∩ H i).card : ℕ) : ℝ) := by nlinarith
      exact_mod_cast hltR
    have hB_pos : ∀ i : Fin n, 1 ≤ serialQuota n m i → 1 ≤ (bundle B i).card := by
      intro i hqi
      by_contra h0
      have hcard0 : (bundle B i).card = 0 := by omega
      have hemp : bundle B i = ∅ := Finset.card_eq_zero.mp hcard0
      have huB0 : agentUtil q p H B i = 0 := by
        unfold agentUtil; rw [hemp, bundleVal, Finset.sum_empty]
      have huA_pos : 0 < agentUtil q p H (M H) i := by
        unfold agentUtil; rw [bundleVal_eq, hMcard H i]
        have h1 : (1 : ℝ) ≤ (serialQuota n m i : ℝ) := by exact_mod_cast hqi
        have hnn : (0 : ℝ) ≤ ((bundle (M H) i ∩ H i).card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hgei := hge i
      linarith
    by_cases hle : m ≤ n
    · have hB_eq : ∀ i : Fin n, (bundle B i).card = serialQuota n m i := by
        have hge_q : ∀ i : Fin n, serialQuota n m i ≤ (bundle B i).card := by
          intro i
          unfold serialQuota; simp only [hle, ite_true]
          by_cases hi : i.val < m
          · simp only [hi, ite_true]
            exact hB_pos i (by unfold serialQuota; simp [hle, hi])
          · simp only [hi, ite_false]; exact Nat.zero_le _
        have hsum_eq : ∑ i : Fin n, (bundle B i).card = ∑ i : Fin n, serialQuota n m i := by
          rw [sum_card_bundle, sum_serialQuota hn hm]
        intro i
        by_contra hne_i
        have hgt_i : serialQuota n m i < (bundle B i).card := Nat.lt_of_le_of_ne (hge_q i) (Ne.symm hne_i)
        have hlt_sum := Finset.sum_lt_sum (fun j _ => hge_q j) ⟨i, Finset.mem_univ i, hgt_i⟩
        omega
      have hBq : ∀ i : Fin n, (bundle B i ∩ H i).card ≤ serialQuota n m i := fun i => by
        rw [← hB_eq i]; exact Finset.card_le_card Finset.inter_subset_left
      have hmax_sum := lexMax_maximizes_total_high hn hm H (M H) (hMQ H) (hMmax H) B hBq
      omega
    · have hmeq : m = n + 1 := by omega
      let last : Fin n := ⟨n - 1, by omega⟩
      have hq_last : serialQuota n m last = 2 := by
        unfold serialQuota; simp only [hle, ite_false]
        have hnot : ¬ last.val + 1 < n := by simp [last]; omega
        simp [hnot]
      have hq_other : ∀ i : Fin n, i ≠ last → serialQuota n m i = 1 := by
        intro i hi
        have hne : i.val ≠ n - 1 := fun hv => hi (Fin.ext hv)
        unfold serialQuota; simp only [hle, ite_false]
        have hlt : i.val + 1 < n := by omega
        simp [hlt]
      have hB_other_pos : ∀ i : Fin n, i ≠ last → 1 ≤ (bundle B i).card := fun i hi =>
        hB_pos i (by rw [hq_other i hi])
      by_cases hBlast2 : 2 ≤ (bundle B last).card
      · have hge_q : ∀ i : Fin n, serialQuota n m i ≤ (bundle B i).card := by
          intro i
          by_cases hi : i = last
          · subst hi; rw [hq_last]; exact hBlast2
          · rw [hq_other i hi]; exact hB_other_pos i hi
        have hsum_eq : ∑ i : Fin n, (bundle B i).card = ∑ i : Fin n, serialQuota n m i := by
          rw [sum_card_bundle, sum_serialQuota hn hm]
        have hB_eq : ∀ i : Fin n, (bundle B i).card = serialQuota n m i := by
          intro i
          by_contra hne_i
          have hgt_i : serialQuota n m i < (bundle B i).card := Nat.lt_of_le_of_ne (hge_q i) (Ne.symm hne_i)
          have hlt_sum := Finset.sum_lt_sum (fun j _ => hge_q j) ⟨i, Finset.mem_univ i, hgt_i⟩
          omega
        have hBq : ∀ i : Fin n, (bundle B i ∩ H i).card ≤ serialQuota n m i := fun i => by
          rw [← hB_eq i]; exact Finset.card_le_card Finset.inter_subset_left
        have hmax_sum := lexMax_maximizes_total_high hn hm H (M H) (hMQ H) (hMmax H) B hBq
        omega
      · have hBlast_pos : 1 ≤ (bundle B last).card := hB_pos last (by rw [hq_last]; omega)
        have hBlast1 : (bundle B last).card = 1 := by omega
        have hAlast_h0 : (bundle (M H) last ∩ H last).card = 0 := by
          by_contra hpos
          have hge1 : 1 ≤ (bundle (M H) last ∩ H last).card := by omega
          have huA : p + q ≤ agentUtil q p H (M H) last := by
            unfold agentUtil; rw [bundleVal_eq, hMcard H last, hq_last]
            have h1 : (1 : ℝ) ≤ ((bundle (M H) last ∩ H last).card : ℝ) := by exact_mod_cast hge1
            push_cast; nlinarith
          have huB : agentUtil q p H B last ≤ p := by
            have h := bundleVal_le_card_mul_p (le_of_lt hqp) (H last) (bundle B last)
            rw [hBlast1] at h; simpa [agentUtil] using h
          have hgel := hge last
          linarith
        have hBlast_h1 : (bundle B last ∩ H last).card = 1 := by
          by_contra hne1
          have hle1 : (bundle B last ∩ H last).card ≤ 1 := by
            rw [← hBlast1]; exact Finset.card_le_card Finset.inter_subset_left
          have hz : (bundle B last ∩ H last).card = 0 := by omega
          have huB : agentUtil q p H B last = q := by
            unfold agentUtil; rw [bundleVal_eq, hBlast1, hz]; push_cast; ring
          have huA : agentUtil q p H (M H) last = 2 * q := by
            unfold agentUtil; rw [bundleVal_eq, hMcard H last, hq_last, hAlast_h0]; push_cast; ring
          have hgel := hge last
          linarith
        have hex_iStar : ∃ iStar : Fin n, iStar ≠ last ∧ 2 ≤ (bundle B iStar).card := by
          by_contra hnone
          push Not at hnone
          have hle1 : ∀ i : Fin n, (bundle B i).card ≤ 1 := by
            intro i
            by_cases hi : i = last
            · subst hi; omega
            · have := hnone i hi; omega
          have hsum_le : ∑ i : Fin n, (bundle B i).card ≤ n := by
            calc ∑ i : Fin n, (bundle B i).card ≤ ∑ _i : Fin n, (1 : ℕ) :=
                  Finset.sum_le_sum fun i _ => hle1 i
              _ = n := by simp
          have hsum_eq := sum_card_bundle B
          omega
        obtain ⟨iStar, hiStar_ne, hiStar_ge2⟩ := hex_iStar
        have hB_cards : (bundle B iStar).card = 2 ∧ ∀ i : Fin n, i ≠ iStar → (bundle B i).card = 1 := by
          have hge_vec : ∀ i : Fin n, (if i = iStar then 2 else 1) ≤ (bundle B i).card := by
            intro i
            by_cases hi : i = iStar
            · subst hi; simp [hiStar_ge2]
            · simp only [hi, ite_false]
              by_cases hl : i = last
              · subst hl; omega
              · exact hB_other_pos i hl
          have hsum_vec : (∑ i : Fin n, if i = iStar then 2 else 1) = n + 1 := by
            have hsp : ∀ i : Fin n, (if i = iStar then 2 else 1) = 1 + if i = iStar then 1 else 0 := by
              intro i; by_cases h : i = iStar <;> simp [h]
            rw [Finset.sum_congr rfl fun i _ => hsp i, Finset.sum_add_distrib]
            simp
          have heq_all : ∀ i : Fin n, (bundle B i).card = if i = iStar then 2 else 1 := by
            intro i
            by_contra hne_i
            have hgt_i : (if i = iStar then 2 else 1) < (bundle B i).card :=
              Nat.lt_of_le_of_ne (hge_vec i) (Ne.symm hne_i)
            have hlt_sum := Finset.sum_lt_sum (fun j _ => hge_vec j) ⟨i, Finset.mem_univ i, hgt_i⟩
            have hsum_B := sum_card_bundle B
            omega
          exact ⟨by simpa using heq_all iStar, fun i hi => by simpa [hi] using heq_all i⟩
        by_cases hBiStar0 : (bundle B iStar ∩ H iStar).card = 0
        · have hBq : ∀ i : Fin n, (bundle B i ∩ H i).card ≤ serialQuota n m i := by
            intro i
            by_cases hi : i = iStar
            · subst hi; rw [hBiStar0]; exact Nat.zero_le _
            · by_cases hl : i = last
              · subst hl; rw [hq_last, hBlast_h1]; omega
              · rw [hq_other i hl]
                calc (bundle B i ∩ H i).card ≤ (bundle B i).card := Finset.card_le_card Finset.inter_subset_left
                  _ = 1 := hB_cards.2 i hi
          have hmax_sum := lexMax_maximizes_total_high hn hm H (M H) (hMQ H) (hMmax H) B hBq
          omega
        · have hne_hi : (bundle B iStar ∩ H iStar).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨g_keep, hg_keep⟩ := hne_hi
          have hg_keep_B : g_keep ∈ bundle B iStar := (Finset.mem_inter.mp hg_keep).1
          have hg_keep_H : g_keep ∈ H iStar := (Finset.mem_inter.mp hg_keep).2
          have herase_card : ((bundle B iStar).erase g_keep).card = 1 := by
            rw [Finset.card_erase_of_mem hg_keep_B, hB_cards.1]
          obtain ⟨g_move, hg_move_eq⟩ := Finset.card_eq_one.mp herase_card
          have hg_move_mem : g_move ∈ (bundle B iStar).erase g_keep := by
            rw [hg_move_eq]; exact Finset.mem_singleton_self g_move
          have hg_ne : g_move ≠ g_keep := (Finset.mem_erase.mp hg_move_mem).1
          have hg_move_B : g_move ∈ bundle B iStar := (Finset.mem_erase.mp hg_move_mem).2
          let B' : Allocation n m := fun x => if x = g_move then last else B x
          have hB'_bundle : ∀ i : Fin n,
              bundle B' i =
                if i = iStar then {g_keep}
                else if i = last then insert g_move (bundle B last)
                else bundle B i := by
            intro i
            ext x
            simp only [mem_bundle_iff, B']
            by_cases hi : i = iStar
            · subst hi
              simp only [ite_true, Finset.mem_singleton]
              by_cases hxm : x = g_move
              · simp [hxm, hiStar_ne.symm, hg_ne]
              · simp only [hxm, ite_false]
                constructor
                · intro h
                  have hxB : x ∈ bundle B i := (mem_bundle_iff B i x).mpr h
                  by_contra hxk
                  have hme : x ∈ (bundle B i).erase g_keep := Finset.mem_erase.mpr ⟨hxk, hxB⟩
                  rw [hg_move_eq, Finset.mem_singleton] at hme
                  exact hxm hme
                · rintro rfl
                  exact (mem_bundle_iff B i x).mp hg_keep_B
            · by_cases hl : i = last
              · subst hl
                simp only [hi, ite_false, ite_true, Finset.mem_insert, mem_bundle_iff]
                by_cases hxm : x = g_move
                · simp [hxm]
                · simp [hxm]
              · simp only [hi, hl, ite_false, mem_bundle_iff]
                by_cases hxm : x = g_move
                · subst hxm
                  have hx_iStar := (mem_bundle_iff B iStar x).mp hg_move_B
                  simp [Ne.symm hl, hx_iStar, Ne.symm hi]
                · simp [hxm]
          have hg_move_not_last : g_move ∉ bundle B last := fun h =>
            Finset.disjoint_left.mp (bundle_disjoint B hiStar_ne) hg_move_B h
          have hB'Q : B' ∈ quotaSet n m := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ B', fun i => ?_⟩
            rw [hB'_bundle i]
            by_cases hi : i = iStar
            · subst hi; simp [Finset.card_singleton, hq_other i hiStar_ne]
            · by_cases hl : i = last
              · subst hl; simp only [hi, ite_false, ite_true]
                rw [Finset.card_insert_of_notMem hg_move_not_last, hBlast1, hq_last]
              · simp only [hi, hl, ite_false]; rw [hB_cards.2 i hi, hq_other i hl]
          have hB'_ge_A : ∀ i : Fin n, (bundle (M H) i ∩ H i).card ≤ (bundle B' i ∩ H i).card := by
            intro i
            rw [hB'_bundle i]
            by_cases hi : i = iStar
            · subst hi
              simp only [ite_true]
              have h1 : ({g_keep} ∩ H i : Finset (Fin m)) = {g_keep} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
                exact ⟨And.left, fun h => ⟨h, h ▸ hg_keep_H⟩⟩
              rw [h1, Finset.card_singleton]
              calc (bundle (M H) i ∩ H i).card ≤ (bundle (M H) i).card :=
                    Finset.card_le_card Finset.inter_subset_left
                _ = 1 := by rw [hMcard H i, hq_other i hiStar_ne]
            · by_cases hl : i = last
              · subst hl
                simp only [hi, ite_false, ite_true]
                rw [hAlast_h0]; exact Nat.zero_le _
              · simp only [hi, hl, ite_false]
                have hu := hge i
                unfold agentUtil at hu
                rw [bundleVal_eq, bundleVal_eq, hMcard H i, hq_other i hl, hB_cards.2 i hi] at hu
                have hleR : ((bundle (M H) i ∩ H i).card : ℝ) ≤ ((bundle B i ∩ H i).card : ℝ) := by
                  nlinarith
                exact_mod_cast hleR
          have hB'_last_gt : (bundle (M H) last ∩ H last).card < (bundle B' last ∩ H last).card := by
            rw [hAlast_h0, hB'_bundle last]; simp only [hiStar_ne.symm, ite_false, ite_true]
            have hsub : bundle B last ∩ H last ⊆ insert g_move (bundle B last) ∩ H last :=
              Finset.inter_subset_inter_right (Finset.subset_insert g_move _)
            have hc := Finset.card_le_card hsub
            omega
          have hex_nat : ∃ k : ℕ, ∃ hk : k < n, (bundle (M H) ⟨k, hk⟩ ∩ H ⟨k, hk⟩).card <
              (bundle B' ⟨k, hk⟩ ∩ H ⟨k, hk⟩).card := ⟨last.val, last.isLt, hB'_last_gt⟩
          let k0 := Nat.find hex_nat
          obtain ⟨hk0, hlt0⟩ := Nat.find_spec hex_nat
          have hpref : ∀ j : Fin n, j.val < k0 →
              (bundle (M H) j ∩ H j).card = (bundle B' j ∩ H j).card := by
            intro j hj
            have hnot := Nat.find_min hex_nat hj
            push Not at hnot
            exact le_antisymm (hB'_ge_A j) (hnot j.isLt)
          have hscore := lexScore_strict_of_prefix_eq H (M H) B' ⟨k0, hk0⟩ hpref hlt0
          have hle_max := hMmax H B' hB'Q
          omega

end SerialQuota

end BivaluedEF1PO
