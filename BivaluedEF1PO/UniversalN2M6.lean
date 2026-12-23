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
import Mathlib.Data.Finset.Card

/-!
# Universal (q/p-free) balanced deterministic mechanism at n = 2, m = 6

Bu and Tao (arXiv:2407.13634v3, Section 7.1) showed that Maximum Nash Welfare fails truthfulness
at `n = 2, m = 6, q = 1, p = 2` and conjectured general impossibility. Here we construct an
explicit non-neutral, agent-swap-symmetric balanced `(3, 3)` deterministic mechanism on `n = 2`,
`m = 6` (`4,096` valuation profiles) together with its Taxation-Principle menu certificate, and
verify purely in the Lean kernel (without `native_decide`) using depth-6 binary boolean trees
that it is simultaneously `Truthful`, `EF1`, and `ParetoOptimal` for every real `0 < q < p`.
-/

@[expose] public section

namespace BivaluedEF1PO

section UniversalN2M6

/-- Six-bit mask representing a subset of `Fin 6` as pure booleans for fast kernel reduction. -/
private structure B6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

private def B6.get (x : B6) (g : Fin 6) : Bool :=
  match g.val with
  | 0 => x.b0
  | 1 => x.b1
  | 2 => x.b2
  | 3 => x.b3
  | 4 => x.b4
  | _ => x.b5

private def B6.not (x : B6) : B6 :=
  ⟨!x.b0, !x.b1, !x.b2, !x.b3, !x.b4, !x.b5⟩

private def B6.and (x y : B6) : B6 :=
  ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2, x.b3 && y.b3, x.b4 && y.b4, x.b5 && y.b5⟩

private def B6.sdiff (x y : B6) : B6 :=
  x.and y.not

private def B6.subset (x y : B6) : Bool :=
  (!x.b0 || y.b0) && (!x.b1 || y.b1) && (!x.b2 || y.b2) &&
  (!x.b3 || y.b3) && (!x.b4 || y.b4) && (!x.b5 || y.b5)

private def B6.swapH (x : B6) : B6 :=
  ⟨x.b3, x.b4, x.b5, x.b0, x.b1, x.b2⟩

private def b2n6 (b : Bool) : Nat := if b then 1 else 0

private def B6.pop (x : B6) : Nat :=
  b2n6 x.b0 + b2n6 x.b1 + b2n6 x.b2 + b2n6 x.b3 + b2n6 x.b4 + b2n6 x.b5

/-- The `C(6, 3) = 20` balanced size-3 bundles of `Fin 6`. -/
private inductive B3_20 where
  | b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9
  | b10 | b11 | b12 | b13 | b14 | b15 | b16 | b17 | b18 | b19
  deriving DecidableEq

private def B3_20.toB6 : B3_20 → B6
  | .b0 => ⟨true, true, true, false, false, false⟩
  | .b1 => ⟨true, true, false, true, false, false⟩
  | .b2 => ⟨true, false, true, true, false, false⟩
  | .b3 => ⟨false, true, true, true, false, false⟩
  | .b4 => ⟨true, true, false, false, true, false⟩
  | .b5 => ⟨true, false, true, false, true, false⟩
  | .b6 => ⟨false, true, true, false, true, false⟩
  | .b7 => ⟨true, false, false, true, true, false⟩
  | .b8 => ⟨false, true, false, true, true, false⟩
  | .b9 => ⟨false, false, true, true, true, false⟩
  | .b10 => ⟨true, true, false, false, false, true⟩
  | .b11 => ⟨true, false, true, false, false, true⟩
  | .b12 => ⟨false, true, true, false, false, true⟩
  | .b13 => ⟨true, false, false, true, false, true⟩
  | .b14 => ⟨false, true, false, true, false, true⟩
  | .b15 => ⟨false, false, true, true, false, true⟩
  | .b16 => ⟨true, false, false, false, true, true⟩
  | .b17 => ⟨false, true, false, false, true, true⟩
  | .b18 => ⟨false, false, true, false, true, true⟩
  | .b19 => ⟨false, false, false, true, true, true⟩

private theorem B3_20_pop_eq_three (c : B3_20) : c.toB6.pop = 3 := by
  cases c <;> rfl

/-- Per-row decision trees for agent 0's balanced bundle as a function of `r0` at fixed `r1`. -/
private def alloc6Row0 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b10 else .b0))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b10 else .b1)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b2))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b7)) else (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b13 else .b7))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b8)) else (if r0.b4 then (if r0.b5 then .b17 else .b8) else (if r0.b5 then .b14 else .b8)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b9)) else (if r0.b4 then (if r0.b5 then .b18 else .b9) else (if r0.b5 then .b15 else .b9))) else .b19)))
private def alloc6Row1 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b15) else (if r0.b5 then .b18 else .b6))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b8)) else (if r0.b4 then (if r0.b5 then .b17 else .b8) else (if r0.b5 then .b14 else .b17)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b9)) else (if r0.b4 then (if r0.b5 then .b18 else .b9) else (if r0.b5 then .b15 else .b18))) else .b19)))
private def alloc6Row2 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b7)) else (if r0.b5 then .b16 else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else .b11)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else .b13) else (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b13 else .b16))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b2)) else (if r0.b5 then .b18 else .b5)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b15 else .b7)) else (if r0.b5 then .b18 else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b15) else (if r0.b4 then (if r0.b5 then .b18 else .b9) else (if r0.b5 then .b15 else .b18))) else .b19)))
private def alloc6Row3 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b3)) else (if r0.b5 then .b18 else .b6)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b15 else .b3)) else (if r0.b5 then .b18 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b9)) else .b18)) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else (if r0.b5 then .b18 else .b3))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else (if r0.b5 then .b18 else .b3)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b15) else (if r0.b4 then .b18 else (if r0.b5 then .b15 else .b18))) else .b19)))
private def alloc6Row4 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b13 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else .b10)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else .b13) else (if r0.b4 then .b16 else (if r0.b5 then .b13 else .b16))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b1)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else .b10)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b14) else (if r0.b4 then .b17 else (if r0.b5 then .b14 else .b17)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b1)) else (if r0.b4 then (if r0.b5 then .b18 else .b5) else (if r0.b5 then .b11 else .b5))) else .b19)))
private def alloc6Row5 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b8)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b10 else .b4)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b9)) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then (if r0.b4 then .b19 else (if r0.b5 then .b14 else .b19)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b10 else .b4))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b14) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else (if r0.b5 then .b12 else .b3))) else .b19)))
private def alloc6Row6 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b7)) else (if r0.b5 then .b16 else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else .b13) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b18 else .b4) else (if r0.b5 then .b18 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b7)) else (if r0.b5 then .b16 else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b18 else .b5) else (if r0.b5 then .b11 else .b2))) else .b19)))
private def alloc6Row7 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b18 else .b6))) else (if r0.b3 then (if r0.b5 then .b19 else .b8) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b16 else .b4)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b15) else .b18) else (if r0.b3 then .b19 else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b18 else .b3))) else (if r0.b3 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b17 else .b8))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b9)) else (if r0.b5 then .b18 else .b9)) else .b19)))
private def alloc6Row8 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b10 else .b0)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b10 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b10 else .b4)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b11 else .b2)) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b6)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b10 else .b1)) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b5) else (if r0.b5 then .b11 else .b2)) else .b18) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b11 else .b2)) else (if r0.b4 then .b16 else (if r0.b5 then .b16 else .b18))))))
private def alloc6Row9 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b6)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b8) else (if r0.b5 then .b12 else .b8)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b6)))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b18 else .b9) else (if r0.b5 then .b18 else .b6)) else (if r0.b3 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b18 else .b6)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b6)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b8) else (if r0.b5 then .b12 else .b8)) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b18 else .b9) else .b18) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b19 else .b8)) else (if r0.b4 then .b17 else (if r0.b5 then .b17 else .b18))))))
private def alloc6Row10 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b16 else .b7)) else (if r0.b5 then .b16 else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else .b11)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b11 else .b2)) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b5) else (if r0.b5 then .b18 else .b2)) else (if r0.b5 then .b18 else .b5)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b16 else .b7)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b18 else .b4)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b5) else (if r0.b5 then .b11 else .b2)) else .b18) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b11 else .b2)) else (if r0.b5 then .b16 else .b18)))))
private def alloc6Row11 (r0 : B6) : B3_20 := (if r0.b1 then (if r0.b2 then (if r0.b5 then .b18 else .b6) else (if r0.b3 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b18 else .b6))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b18 else .b9) else .b18) else (if r0.b3 then (if r0.b5 then .b19 else .b9) else .b18)))
private def alloc6Row12 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b10 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else .b10)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b10 else .b7)) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b10 else .b1)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else .b10)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b10 else .b1)) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b5) else (if r0.b5 then .b11 else .b1)) else (if r0.b4 then .b18 else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b10 else .b7)) else (if r0.b4 then (if r0.b5 then .b16 else .b17) else .b17)))))
private def alloc6Row13 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b12 else .b6)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b10 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b14 else .b8)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b10 else .b4)))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b18 else .b9) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then (if r0.b4 then .b19 else (if r0.b5 then .b10 else .b19)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b10 else .b4))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b8) else (if r0.b5 then .b14 else .b6)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b17 else .b8) else (if r0.b5 then .b14 else .b8)) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b18 else .b9) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b8)) else .b17))))
private def alloc6Row14 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b11 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b16 else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b5 then .b16 else .b7) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b4) else (if r0.b5 then .b18 else .b2)) else (if r0.b5 then .b18 else .b5)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b4) else (if r0.b5 then .b16 else .b7)) else (if r0.b5 then .b16 else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b5) else (if r0.b5 then .b11 else .b2)) else (if r0.b4 then (if r0.b5 then .b18 else .b5) else (if r0.b5 then .b11 else .b5))) else (if r0.b3 then (if r0.b5 then .b16 else .b7) else .b16))))
private def alloc6Row15 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b4) else (if r0.b5 then .b18 else .b6)) else (if r0.b4 then (if r0.b5 then .b18 else .b4) else (if r0.b5 then .b18 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b4) else (if r0.b5 then .b16 else .b8)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b16 else .b4)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b18 else .b9)) else .b18) else (if r0.b3 then .b19 else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b18 else .b6)) else (if r0.b5 then .b18 else .b6)) else (if r0.b3 then (if r0.b5 then .b19 else .b8) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b18 else .b9)) else .b18) else .b19)))
private def alloc6Row16 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b5 then .b10 else .b0)) else (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b4 then (if r0.b5 then .b10 else .b0) else (if r0.b5 then .b10 else .b1)))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else (if r0.b4 then .b11 else (if r0.b5 then .b11 else .b2))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b2) else .b13) else (if r0.b4 then .b11 else .b13)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b14 else .b3) else (if r0.b4 then (if r0.b5 then .b12 else .b0) else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b14 else .b3) else .b14) else (if r0.b4 then (if r0.b5 then .b10 else .b0) else .b14))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b3) else .b15) else (if r0.b4 then .b11 else .b15)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b3) else .b13) else (if r0.b4 then .b11 else (if r0.b5 then .b13 else .b15))))))
private def alloc6Row17 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b3 then (if r0.b5 then .b14 else .b3) else .b12) else (if r0.b3 then .b15 else (if r0.b4 then .b18 else .b12))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b14 else .b3) else .b12) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b14 else .b3) else .b14) else (if r0.b4 then .b12 else .b14))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b3) else .b15) else (if r0.b4 then .b18 else .b15)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b3) else (if r0.b5 then .b14 else .b15)) else (if r0.b4 then .b18 else (if r0.b5 then .b14 else .b15))))))
private def alloc6Row18 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else (if r0.b5 then .b11 else .b0)) else (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b5 then .b10 else .b0))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else .b11) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b2) else .b13) else (if r0.b4 then .b11 else .b13)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b15 else .b2) else (if r0.b5 then .b12 else .b0)) else (if r0.b3 then (if r0.b5 then .b15 else .b1) else (if r0.b5 then .b12 else .b0))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b2) else .b15) else (if r0.b4 then .b11 else .b15)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b2) else (if r0.b5 then .b13 else .b15)) else (if r0.b4 then .b11 else (if r0.b5 then .b13 else .b15))))))
private def alloc6Row19 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b3 then (if r0.b5 then .b15 else .b3) else .b12) else (if r0.b3 then .b15 else .b11)) else (if r0.b1 then (if r0.b3 then (if r0.b5 then .b15 else .b3) else (if r0.b4 then .b12 else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then .b15 else (if r0.b4 then .b18 else .b15))))
private def alloc6Row20 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b1) else .b10) else (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b4 then (if r0.b5 then .b10 else .b1) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else (if r0.b5 then .b13 else .b1)) else .b11) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else .b13) else (if r0.b4 then (if r0.b5 then .b16 else .b7) else .b13)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b14 else .b1) else .b10) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b14 else .b1) else .b14) else (if r0.b4 then (if r0.b5 then .b10 else .b1) else .b14))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else (if r0.b5 then .b13 else .b1)) else .b11) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else (if r0.b5 then .b13 else .b14)) else (if r0.b4 then (if r0.b5 then .b16 else .b7) else .b14)))))
private def alloc6Row21 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b14 else .b8) else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b12 else .b10) else .b10)) else (if r0.b3 then (if r0.b5 then .b14 else .b1) else .b10)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b15) else .b15) else (if r0.b4 then .b18 else .b12)) else (if r0.b3 then (if r0.b4 then .b19 else (if r0.b5 then .b14 else .b1)) else (if r0.b4 then .b16 else .b10)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b14 else .b8) else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b12) else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b14 else .b8) else .b14) else (if r0.b4 then (if r0.b5 then .b17 else .b8) else .b14))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b3) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then .b18 else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b14) else (if r0.b4 then (if r0.b5 then .b17 else .b8) else .b14)))))
private def alloc6Row22 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b5 then .b11 else .b10)) else (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b4 then (if r0.b5 then .b16 else .b1) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else (if r0.b4 then (if r0.b5 then .b16 else .b11) else .b11)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else .b13) else (if r0.b4 then .b16 else .b13)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b1) else .b10) else (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b4 then (if r0.b5 then .b16 else .b1) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else .b11) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else .b13) else (if r0.b4 then (if r0.b5 then .b16 else .b7) else .b13)))))
private def alloc6Row23 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b1) else (if r0.b5 then .b15 else .b1)) else .b10) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b1)) else (if r0.b4 then (if r0.b5 then .b17 else .b10) else (if r0.b5 then .b10 else .b1)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b15) else .b15) else (if r0.b4 then (if r0.b5 then .b18 else .b11) else .b11)) else (if r0.b3 then (if r0.b4 then .b19 else .b13) else (if r0.b4 then .b16 else .b13)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then .b12 else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b14) else (if r0.b4 then (if r0.b5 then .b17 else .b8) else .b14))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b15) else .b15) else (if r0.b4 then .b18 else .b15)) else .b19)))
private def alloc6Row24 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b5 then .b10 else .b0) else (if r0.b3 then (if r0.b5 then .b10 else .b1) else (if r0.b4 then (if r0.b5 then .b10 else .b0) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b11 else .b2) else .b11) else (if r0.b3 then (if r0.b5 then .b11 else .b2) else (if r0.b4 then .b11 else (if r0.b5 then .b10 else .b11))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b12 else .b0) else (if r0.b4 then (if r0.b5 then .b12 else .b0) else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b12 else .b1) else (if r0.b5 then .b10 else .b1)) else (if r0.b4 then (if r0.b5 then .b10 else .b0) else (if r0.b5 then .b10 else .b12)))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b11 else .b2) else .b11) else (if r0.b3 then (if r0.b5 then .b11 else .b2) else (if r0.b4 then .b11 else (if r0.b5 then .b10 else .b12))))))
private def alloc6Row25 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b3 then (if r0.b5 then .b12 else .b3) else .b12) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b15) else .b15) else (if r0.b4 then .b18 else .b12)) else (if r0.b3 then .b15 else (if r0.b4 then .b18 else .b12)))) else (if r0.b1 then (if r0.b3 then (if r0.b5 then .b12 else .b3) else .b12) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b3) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then .b18 else .b12)) else (if r0.b3 then (if r0.b5 then .b15 else .b3) else (if r0.b4 then .b18 else .b12)))))
private def alloc6Row26 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b5 then .b11 else .b0) else (if r0.b3 then (if r0.b5 then .b10 else .b1) else (if r0.b5 then .b10 else .b0))) else (if r0.b3 then (if r0.b5 then .b11 else .b2) else .b11)) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b12 else .b2) else (if r0.b4 then .b12 else (if r0.b5 then .b12 else .b0))) else (if r0.b3 then (if r0.b5 then .b10 else .b1) else (if r0.b5 then .b12 else .b0))) else (if r0.b3 then (if r0.b5 then .b11 else .b2) else .b11)))
private def alloc6Row27 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b15 else .b3) else (if r0.b4 then (if r0.b5 then .b18 else .b12) else (if r0.b5 then .b11 else .b12))) else (if r0.b3 then (if r0.b5 then .b12 else .b3) else .b12)) else (if r0.b2 then (if r0.b3 then .b15 else (if r0.b4 then (if r0.b5 then .b18 else .b11) else .b11)) else (if r0.b3 then (if r0.b5 then .b11 else .b15) else (if r0.b4 then (if r0.b5 then .b18 else .b11) else .b11)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b15 else .b3) else (if r0.b4 then (if r0.b5 then .b18 else .b12) else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b3) else (if r0.b5 then .b12 else .b3)) else .b12)) else (if r0.b3 then .b15 else (if r0.b4 then .b18 else (if r0.b5 then .b15 else .b18)))))
private def alloc6Row28 (r0 : B6) : B3_20 := (if r0.b1 then (if r0.b3 then (if r0.b5 then .b10 else .b1) else .b10) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b11 else .b7) else (if r0.b5 then .b11 else .b1)) else .b11) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b7) else (if r0.b5 then .b10 else .b1)) else (if r0.b4 then .b16 else .b10))))
private def alloc6Row29 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b14 else .b1) else (if r0.b4 then (if r0.b5 then .b17 else .b10) else (if r0.b5 then .b12 else .b10))) else (if r0.b3 then (if r0.b5 then .b14 else .b1) else (if r0.b4 then (if r0.b5 then .b17 else .b10) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b15) else .b15) else (if r0.b4 then .b18 else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b19) else (if r0.b5 then .b14 else .b1)) else (if r0.b4 then .b16 else .b10)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b14 else .b3) else (if r0.b4 then (if r0.b5 then .b17 else .b12) else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b14 else .b8) else .b14) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b18 else .b3) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then .b18 else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b14) else .b17))))
private def alloc6Row30 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b4 then (if r0.b5 then .b16 else .b10) else (if r0.b5 then .b11 else .b10))) else (if r0.b3 then (if r0.b5 then .b13 else .b1) else (if r0.b4 then (if r0.b5 then .b16 else .b10) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else (if r0.b4 then (if r0.b5 then .b16 else .b11) else .b11)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else .b13) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b5 then .b10 else .b1) else .b10) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b1) else (if r0.b5 then .b10 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b10) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else .b11) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else .b13) else .b16))))
private def alloc6Row31 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b1) else (if r0.b5 then .b15 else .b1)) else (if r0.b4 then (if r0.b5 then .b18 else .b10) else (if r0.b5 then .b12 else .b10))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b1) else (if r0.b5 then .b14 else .b1)) else (if r0.b4 then (if r0.b5 then .b17 else .b10) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b15) else .b15) else (if r0.b4 then (if r0.b5 then .b18 else .b11) else .b11)) else (if r0.b3 then (if r0.b4 then .b19 else .b13) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b3) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b18 else .b12) else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b14) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b15) else .b15) else .b18) else .b19)))
private def alloc6Row32 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b4 else .b0)) else (if r0.b3 then (if r0.b4 then .b7 else .b1) else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then .b5 else (if r0.b5 then .b5 else .b2))) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b2 else .b7)) else (if r0.b5 then .b5 else .b7)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else .b3) else (if r0.b4 then .b6 else (if r0.b5 then .b0 else .b3))) else (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b3 else .b8)) else (if r0.b5 then .b4 else .b8))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b3 else .b9)) else (if r0.b4 then (if r0.b5 then .b6 else .b9) else (if r0.b5 then .b0 else .b9))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b9 else .b7) else (if r0.b5 then .b3 else .b7)) else (if r0.b4 then (if r0.b5 then .b6 else .b7) else (if r0.b5 then .b5 else .b9))))))
private def alloc6Row33 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b3 then (if r0.b4 then .b8 else .b3) else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then .b9 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else .b3) else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b3 else .b8)) else (if r0.b4 then (if r0.b5 then .b6 else .b8) else (if r0.b5 then .b12 else .b8)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b3 else .b9)) else (if r0.b4 then (if r0.b5 then .b6 else .b9) else (if r0.b5 then .b12 else .b9))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b9 else .b8) else (if r0.b5 then .b3 else .b9)) else (if r0.b4 then (if r0.b5 then .b6 else .b8) else (if r0.b5 then .b12 else .b9))))))
private def alloc6Row34 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else .b5) else (if r0.b3 then .b7 else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else .b5) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b2 else .b7)) else (if r0.b4 then (if r0.b5 then .b5 else .b7) else .b7)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else .b2) else .b5) else (if r0.b3 then .b7 else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b2 else .b9)) else (if r0.b5 then .b5 else .b9)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b9 else .b7) else (if r0.b5 then .b2 else .b9)) else (if r0.b5 then .b5 else .b9)))))
private def alloc6Row35 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else .b3) else (if r0.b4 then .b6 else (if r0.b5 then .b18 else .b6))) else (if r0.b3 then (if r0.b4 then .b8 else .b3) else (if r0.b4 then .b6 else (if r0.b5 then .b18 else .b6)))) else (if r0.b3 then .b9 else .b5)) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else .b3) else (if r0.b4 then .b6 else (if r0.b5 then .b18 else .b6))) else (if r0.b3 then (if r0.b4 then .b8 else .b3) else (if r0.b4 then .b6 else (if r0.b5 then .b18 else .b3)))) else (if r0.b3 then .b9 else (if r0.b5 then .b18 else .b9))))
private def alloc6Row36 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b7 else .b8) else .b1) else (if r0.b4 then .b4 else .b0)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b7 else .b8) else .b1) else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b5 else .b0)) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b1 else .b7)) else (if r0.b5 then .b4 else .b7)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else .b1) else (if r0.b4 then .b4 else .b0)) else (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b1 else .b8)) else (if r0.b5 then .b4 else .b8))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b5 else .b0)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b7 else .b8) else (if r0.b5 then .b1 else .b8)) else (if r0.b5 then .b4 else .b8)))))
private def alloc6Row37 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else .b3) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then .b8 else (if r0.b4 then (if r0.b5 then .b17 else .b4) else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b9 else .b7) else .b9) else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then .b7 else .b4))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else .b3) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then .b8 else (if r0.b5 then .b17 else .b8))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else .b3) else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then .b8 else (if r0.b5 then .b17 else .b8)))))
private def alloc6Row38 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then .b4 else .b5)) else (if r0.b3 then .b7 else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then .b5 else (if r0.b5 then .b5 else .b2))) else .b7)) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then (if r0.b5 then .b5 else .b4) else .b5)) else (if r0.b3 then .b7 else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then .b5 else (if r0.b5 then .b5 else .b2))) else .b7)))
private def alloc6Row39 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b3) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else (if r0.b5 then .b5 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b7) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b9) else .b5) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else .b7) else .b7))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b3) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b18 else .b3))) else (if r0.b3 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b17 else .b8))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b9) else (if r0.b5 then .b18 else .b9)) else .b19)))
private def alloc6Row40 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b4 then .b4 else .b0) else (if r0.b3 then (if r0.b4 then .b4 else .b1) else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b5 else .b2) else (if r0.b4 then .b5 else (if r0.b5 then .b0 else .b5))) else (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then (if r0.b5 then .b5 else .b4) else .b5)))) else (if r0.b1 then (if r0.b2 then (if r0.b4 then .b6 else (if r0.b5 then .b0 else .b6)) else (if r0.b3 then (if r0.b4 then .b4 else .b1) else (if r0.b4 then .b4 else (if r0.b5 then .b4 else .b6)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b5 else .b2) else (if r0.b4 then (if r0.b5 then .b6 else .b5) else (if r0.b5 then .b0 else .b6))) else (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then (if r0.b5 then .b5 else .b4) else (if r0.b5 then .b5 else .b6))))))
private def alloc6Row41 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6)) else (if r0.b3 then .b8 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6)))) else (if r0.b3 then .b9 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6)))) else (if r0.b1 then (if r0.b2 then (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6)) else (if r0.b3 then .b8 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6)))) else (if r0.b2 then (if r0.b3 then .b9 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b8 else .b9) else (if r0.b5 then .b9 else .b8)) else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6))))))
private def alloc6Row42 (r0 : B6) : B3_20 := (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b5 else .b2) else .b5) else (if r0.b3 then (if r0.b4 then .b4 else .b7) else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b5 else .b2) else .b5) else (if r0.b3 then (if r0.b4 then .b7 else .b2) else .b5)))
private def alloc6Row43 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b18 else .b6)) else (if r0.b5 then .b18 else .b6)) else (if r0.b3 then .b8 else (if r0.b4 then .b6 else (if r0.b5 then .b18 else .b6)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b18 else .b9)) else (if r0.b4 then (if r0.b5 then .b18 else .b5) else .b5)) else (if r0.b3 then .b9 else .b5))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b18 else .b6)) else (if r0.b5 then .b18 else .b6)) else (if r0.b3 then .b8 else (if r0.b4 then .b6 else (if r0.b5 then .b18 else .b6)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b18 else .b9)) else .b18) else (if r0.b3 then .b9 else .b18))))
private def alloc6Row44 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b4 then .b4 else .b0) else (if r0.b3 then (if r0.b4 then .b4 else .b1) else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b5 else .b1) else (if r0.b4 then .b5 else .b0)) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b1 else .b7)) else .b4))) else (if r0.b1 then (if r0.b2 then (if r0.b4 then .b4 else .b0) else (if r0.b3 then (if r0.b4 then .b4 else .b1) else .b4)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b5 else .b1) else (if r0.b4 then .b5 else (if r0.b5 then .b0 else .b5))) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b1 else .b7)) else .b4))))
private def alloc6Row45 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b12 else .b6)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then .b8 else (if r0.b4 then (if r0.b5 then .b17 else .b4) else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b9 else .b7) else .b9) else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then .b7 else .b4))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b12 else .b6)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then .b8 else .b17)) else (if r0.b2 then (if r0.b3 then .b9 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b6))) else (if r0.b3 then .b8 else .b17))))
private def alloc6Row46 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else .b5)) else (if r0.b3 then .b7 else (if r0.b4 then (if r0.b5 then .b16 else .b4) else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b2) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else .b5)) else (if r0.b3 then .b7 else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b5 else .b4) else .b2) else (if r0.b4 then (if r0.b5 then .b5 else .b4) else .b5)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b7 else .b4) else .b7) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b5 else .b2) else .b5) else (if r0.b3 then .b7 else .b16))))
private def alloc6Row47 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b18 else .b6)) else (if r0.b5 then .b18 else .b6)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b7) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else .b4))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b9) else (if r0.b4 then (if r0.b5 then .b18 else .b5) else .b5)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else .b7) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b18 else .b6)) else (if r0.b5 then .b18 else .b6)) else (if r0.b3 then (if r0.b5 then .b19 else .b8) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b9) else .b18) else .b19)))
private def alloc6Row48 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then .b1 else .b0) else (if r0.b3 then .b1 else (if r0.b4 then (if r0.b5 then .b10 else .b0) else (if r0.b5 then .b10 else .b1)))) else (if r0.b2 then (if r0.b3 then .b2 else (if r0.b4 then .b5 else (if r0.b5 then .b0 else .b2))) else (if r0.b3 then (if r0.b4 then .b2 else (if r0.b5 then .b2 else .b1)) else (if r0.b4 then .b5 else (if r0.b5 then .b10 else .b2))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then .b3 else (if r0.b4 then .b0 else (if r0.b5 then .b0 else .b3))) else (if r0.b3 then (if r0.b4 then .b3 else (if r0.b5 then .b3 else .b1)) else (if r0.b4 then (if r0.b5 then .b10 else .b0) else (if r0.b5 then .b10 else .b3)))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b3 else .b2) else (if r0.b4 then .b5 else (if r0.b5 then .b0 else .b3))) else (if r0.b3 then (if r0.b4 then .b3 else (if r0.b5 then .b3 else .b1)) else (if r0.b4 then .b5 else (if r0.b5 then .b10 else .b3))))))
private def alloc6Row49 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then .b3 else (if r0.b4 then (if r0.b5 then .b0 else .b6) else .b0)) else (if r0.b3 then .b3 else (if r0.b4 then (if r0.b5 then .b12 else .b6) else (if r0.b5 then .b12 else .b0)))) else (if r0.b2 then (if r0.b3 then .b2 else (if r0.b4 then .b6 else (if r0.b5 then .b0 else .b2))) else (if r0.b3 then .b2 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b2))))) else (if r0.b1 then (if r0.b3 then .b3 else (if r0.b4 then (if r0.b5 then .b12 else .b6) else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then .b3 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b3)))))
private def alloc6Row50 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then .b2 else .b0) else (if r0.b3 then .b1 else (if r0.b4 then (if r0.b5 then .b10 else .b1) else (if r0.b5 then .b10 else .b0)))) else (if r0.b2 then (if r0.b3 then .b2 else (if r0.b4 then (if r0.b5 then .b11 else .b5) else (if r0.b5 then .b11 else .b2))) else (if r0.b3 then .b2 else (if r0.b4 then .b5 else (if r0.b5 then .b11 else .b2))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then .b2 else .b0) else (if r0.b3 then .b1 else (if r0.b5 then .b10 else .b0))) else (if r0.b3 then .b2 else (if r0.b4 then (if r0.b5 then .b11 else .b5) else (if r0.b5 then .b11 else .b2)))))
private def alloc6Row51 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b15 else .b3)) else .b0) else (if r0.b3 then .b3 else (if r0.b4 then (if r0.b5 then .b12 else .b6) else (if r0.b5 then .b12 else .b0)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b15 else .b2)) else (if r0.b4 then (if r0.b5 then .b11 else .b5) else (if r0.b5 then .b11 else .b2))) else (if r0.b3 then (if r0.b5 then .b15 else .b2) else (if r0.b4 then (if r0.b5 then .b11 else .b5) else (if r0.b5 then .b11 else .b2))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b12 else .b6) else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b5 then .b15 else .b3) else (if r0.b4 then (if r0.b5 then .b12 else .b6) else (if r0.b5 then .b12 else .b3)))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else .b15) else (if r0.b4 then (if r0.b5 then .b18 else .b9) else .b15)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b9) else .b15) else (if r0.b4 then (if r0.b5 then .b18 else .b9) else .b15)))))
private def alloc6Row52 (r0 : B6) : B3_20 := (if r0.b1 then (if r0.b2 then (if r0.b3 then .b1 else .b0) else (if r0.b3 then .b1 else (if r0.b5 then .b10 else .b1))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b5 else .b0)) else (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b7 else (if r0.b5 then .b10 else .b1)))))
private def alloc6Row53 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b14 else .b3)) else .b0) else (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b14 else .b1)) else (if r0.b5 then .b10 else .b1))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b6 else .b0)) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b14 else .b1)) else (if r0.b4 then .b7 else (if r0.b5 then .b10 else .b1))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then .b8 else .b14) else (if r0.b4 then (if r0.b5 then .b17 else .b8) else .b14))) else (if r0.b2 then (if r0.b3 then .b3 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then .b8 else .b14) else (if r0.b4 then (if r0.b5 then .b17 else .b8) else .b14)))))
private def alloc6Row54 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b13 else .b2)) else .b0) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b13 else .b1)) else (if r0.b5 then .b10 else .b1))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then .b5 else (if r0.b5 then .b11 else .b2))) else (if r0.b4 then .b7 else .b13))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b2 else .b1) else (if r0.b5 then .b13 else .b1)) else .b0) else (if r0.b3 then (if r0.b4 then .b1 else (if r0.b5 then .b13 else .b1)) else (if r0.b5 then .b10 else .b1))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else (if r0.b4 then .b5 else (if r0.b5 then .b11 else .b2))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b13 else .b7) else .b13) else (if r0.b4 then .b7 else .b13)))))
private def alloc6Row55 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b3)) else .b0) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b1)) else (if r0.b5 then .b10 else .b1))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b2)) else (if r0.b4 then .b5 else (if r0.b5 then .b11 else .b2))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else .b13) else (if r0.b4 then .b7 else .b13)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b3))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b14) else (if r0.b4 then (if r0.b5 then .b17 else .b8) else .b14))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b15) else (if r0.b4 then (if r0.b5 then .b18 else .b9) else .b15)) else .b19)))
private def alloc6Row56 (r0 : B6) : B3_20 := (if r0.b1 then (if r0.b2 then .b0 else (if r0.b3 then (if r0.b5 then .b10 else .b1) else (if r0.b5 then .b10 else .b0))) else (if r0.b2 then (if r0.b3 then .b2 else (if r0.b4 then .b5 else .b0)) else (if r0.b3 then .b2 else (if r0.b4 then .b5 else (if r0.b5 then .b10 else .b0)))))
private def alloc6Row57 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then .b3 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b0))) else (if r0.b3 then (if r0.b5 then .b12 else .b3) else (if r0.b5 then .b12 else .b0))) else (if r0.b2 then (if r0.b3 then .b2 else (if r0.b4 then .b6 else .b0)) else (if r0.b3 then .b2 else (if r0.b4 then .b6 else (if r0.b5 then .b12 else .b0))))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then .b3 else (if r0.b4 then .b6 else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b12 else .b3) else .b3) else (if r0.b4 then (if r0.b5 then .b12 else .b6) else .b12))) else (if r0.b3 then .b3 else (if r0.b4 then .b6 else .b12))))
private def alloc6Row58 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then .b2 else (if r0.b4 then .b5 else (if r0.b5 then .b11 else .b0))) else (if r0.b3 then (if r0.b5 then .b10 else .b1) else (if r0.b5 then .b10 else .b0))) else (if r0.b2 then (if r0.b3 then .b2 else (if r0.b4 then .b5 else .b11)) else (if r0.b3 then (if r0.b5 then .b11 else .b2) else (if r0.b4 then (if r0.b5 then .b11 else .b5) else .b11)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b0 else (if r0.b5 then .b0 else .b2)) else .b0) else (if r0.b3 then (if r0.b5 then .b10 else .b1) else (if r0.b5 then .b10 else .b0))) else (if r0.b3 then (if r0.b5 then .b11 else .b2) else (if r0.b4 then (if r0.b5 then .b11 else .b5) else .b11))))
private def alloc6Row59 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else (if r0.b5 then .b11 else .b0))) else (if r0.b3 then (if r0.b5 then .b12 else .b3) else (if r0.b5 then .b12 else .b0))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b15 else .b2)) else (if r0.b4 then (if r0.b5 then .b18 else .b5) else .b11)) else (if r0.b3 then (if r0.b5 then .b11 else .b2) else (if r0.b4 then (if r0.b5 then .b11 else .b5) else .b11)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b12 else .b3) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b12 else .b6) else .b12))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b9 else .b15) else (if r0.b4 then .b18 else (if r0.b5 then .b15 else .b18))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b15 else .b9) else .b15) else (if r0.b4 then .b18 else (if r0.b5 then .b15 else .b18))))))
private def alloc6Row60 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b1 else .b4) else .b1) else (if r0.b4 then .b4 else (if r0.b5 then .b10 else .b0))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b1 else .b4) else .b1) else (if r0.b4 then .b4 else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b5 else .b0)) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b10 else .b1)) else (if r0.b4 then .b4 else .b10)))) else (if r0.b1 then (if r0.b2 then .b0 else (if r0.b3 then (if r0.b5 then .b10 else .b1) else (if r0.b4 then .b4 else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b5 else .b7) else .b1) else (if r0.b4 then .b5 else .b0)) else (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b4 else .b10)))))
private def alloc6Row61 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else (if r0.b5 then .b12 else .b0))) else (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b14 else .b1)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b6 else .b0)) else (if r0.b3 then (if r0.b4 then .b7 else .b1) else (if r0.b4 then .b4 else .b10)))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b8 else (if r0.b5 then .b14 else .b3)) else (if r0.b4 then (if r0.b5 then .b17 else .b6) else .b12)) else (if r0.b3 then (if r0.b4 then .b8 else .b14) else .b17)) else (if r0.b2 then (if r0.b3 then .b3 else (if r0.b4 then .b6 else .b12)) else (if r0.b3 then (if r0.b4 then .b8 else .b14) else .b17))))
private def alloc6Row62 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else (if r0.b5 then .b11 else .b0))) else (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b13 else .b1)) else (if r0.b4 then (if r0.b5 then .b16 else .b4) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then .b7 else (if r0.b5 then .b13 else .b2)) else (if r0.b4 then (if r0.b5 then .b16 else .b5) else .b11)) else (if r0.b3 then (if r0.b4 then .b7 else .b13) else .b16))) else (if r0.b1 then (if r0.b2 then .b0 else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b10 else .b1) else .b1) else (if r0.b4 then .b4 else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b5 then .b13 else .b2) else (if r0.b4 then (if r0.b5 then .b11 else .b5) else .b11)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b16 else .b7) else .b13) else .b16))))
private def alloc6Row63 (r0 : B6) : B3_20 := (if r0.b0 then (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else (if r0.b5 then .b12 else .b0))) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else (if r0.b5 then .b14 else .b1)) else (if r0.b4 then (if r0.b5 then .b17 else .b4) else .b10))) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b2)) else (if r0.b4 then (if r0.b5 then .b18 else .b5) else .b11)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b7) else .b13) else .b16))) else (if r0.b1 then (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else (if r0.b5 then .b15 else .b3)) else (if r0.b4 then (if r0.b5 then .b18 else .b6) else .b12)) else (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b8) else .b14) else .b17)) else (if r0.b2 then (if r0.b3 then (if r0.b4 then (if r0.b5 then .b19 else .b9) else .b15) else .b18) else .b19)))

private def alloc6 (r0 r1 : B6) : B3_20 := (if r1.b0 then (if r1.b1 then (if r1.b2 then (if r1.b3 then (if r1.b4 then (if r1.b5 then alloc6Row63 else alloc6Row31) else (if r1.b5 then alloc6Row47 else alloc6Row15)) else (if r1.b4 then (if r1.b5 then alloc6Row55 else alloc6Row23) else (if r1.b5 then alloc6Row39 else alloc6Row7))) else (if r1.b3 then (if r1.b4 then (if r1.b5 then alloc6Row59 else alloc6Row27) else (if r1.b5 then alloc6Row43 else alloc6Row11)) else (if r1.b4 then (if r1.b5 then alloc6Row51 else alloc6Row19) else (if r1.b5 then alloc6Row35 else alloc6Row3)))) else (if r1.b2 then (if r1.b3 then (if r1.b4 then (if r1.b5 then alloc6Row61 else alloc6Row29) else (if r1.b5 then alloc6Row45 else alloc6Row13)) else (if r1.b4 then (if r1.b5 then alloc6Row53 else alloc6Row21) else (if r1.b5 then alloc6Row37 else alloc6Row5))) else (if r1.b3 then (if r1.b4 then (if r1.b5 then alloc6Row57 else alloc6Row25) else (if r1.b5 then alloc6Row41 else alloc6Row9)) else (if r1.b4 then (if r1.b5 then alloc6Row49 else alloc6Row17) else (if r1.b5 then alloc6Row33 else alloc6Row1))))) else (if r1.b1 then (if r1.b2 then (if r1.b3 then (if r1.b4 then (if r1.b5 then alloc6Row62 else alloc6Row30) else (if r1.b5 then alloc6Row46 else alloc6Row14)) else (if r1.b4 then (if r1.b5 then alloc6Row54 else alloc6Row22) else (if r1.b5 then alloc6Row38 else alloc6Row6))) else (if r1.b3 then (if r1.b4 then (if r1.b5 then alloc6Row58 else alloc6Row26) else (if r1.b5 then alloc6Row42 else alloc6Row10)) else (if r1.b4 then (if r1.b5 then alloc6Row50 else alloc6Row18) else (if r1.b5 then alloc6Row34 else alloc6Row2)))) else (if r1.b2 then (if r1.b3 then (if r1.b4 then (if r1.b5 then alloc6Row60 else alloc6Row28) else (if r1.b5 then alloc6Row44 else alloc6Row12)) else (if r1.b4 then (if r1.b5 then alloc6Row52 else alloc6Row20) else (if r1.b5 then alloc6Row36 else alloc6Row4))) else (if r1.b3 then (if r1.b4 then (if r1.b5 then alloc6Row56 else alloc6Row24) else (if r1.b5 then alloc6Row40 else alloc6Row8)) else (if r1.b4 then (if r1.b5 then alloc6Row48 else alloc6Row16) else (if r1.b5 then alloc6Row32 else alloc6Row0)))))) r0

/-- Taxation-Principle menu `M_0(r1)` of bundles offered to agent 0 at opponent report `r1`. -/
private def menu0Row0 : List B3_20 := [.b0, .b1, .b2, .b3, .b4, .b5, .b6, .b7, .b8, .b9, .b10, .b11, .b12, .b13, .b14, .b15, .b16, .b17, .b18, .b19]
private def menu0Row1 : List B3_20 := [.b3, .b6, .b8, .b9, .b12, .b14, .b15, .b17, .b18, .b19]
private def menu0Row2 : List B3_20 := [.b2, .b4, .b5, .b7, .b9, .b11, .b13, .b15, .b16, .b18, .b19]
private def menu0Row3 : List B3_20 := [.b3, .b6, .b8, .b9, .b15, .b18, .b19]
private def menu0Row4 : List B3_20 := [.b1, .b4, .b5, .b7, .b8, .b10, .b11, .b13, .b14, .b16, .b17, .b18, .b19]
private def menu0Row5 : List B3_20 := [.b3, .b4, .b6, .b8, .b9, .b10, .b12, .b14, .b15, .b16, .b17, .b18, .b19]
private def menu0Row6 : List B3_20 := [.b2, .b4, .b5, .b7, .b11, .b13, .b16, .b18, .b19]
private def menu0Row7 : List B3_20 := [.b3, .b4, .b6, .b8, .b9, .b15, .b16, .b17, .b18, .b19]
private def menu0Row8 : List B3_20 := [.b0, .b1, .b2, .b4, .b5, .b6, .b7, .b10, .b11, .b12, .b16, .b17, .b18]
private def menu0Row9 : List B3_20 := [.b6, .b8, .b9, .b12, .b17, .b18, .b19]
private def menu0Row10 : List B3_20 := [.b2, .b4, .b5, .b7, .b11, .b16, .b18]
private def menu0Row11 : List B3_20 := [.b6, .b8, .b9, .b18, .b19]
private def menu0Row12 : List B3_20 := [.b1, .b4, .b5, .b7, .b10, .b11, .b16, .b17, .b18]
private def menu0Row13 : List B3_20 := [.b4, .b6, .b8, .b9, .b10, .b12, .b14, .b16, .b17, .b18, .b19]
private def menu0Row14 : List B3_20 := [.b2, .b4, .b5, .b7, .b11, .b16, .b18]
private def menu0Row15 : List B3_20 := [.b4, .b6, .b8, .b9, .b16, .b17, .b18, .b19]
private def menu0Row16 : List B3_20 := [.b0, .b1, .b2, .b3, .b10, .b11, .b12, .b13, .b14, .b15]
private def menu0Row17 : List B3_20 := [.b3, .b12, .b14, .b15, .b18]
private def menu0Row18 : List B3_20 := [.b0, .b1, .b2, .b10, .b11, .b12, .b13, .b15]
private def menu0Row19 : List B3_20 := [.b3, .b11, .b12, .b15, .b18]
private def menu0Row20 : List B3_20 := [.b1, .b7, .b10, .b11, .b13, .b14, .b16]
private def menu0Row21 : List B3_20 := [.b1, .b3, .b8, .b10, .b12, .b14, .b15, .b16, .b17, .b18, .b19]
private def menu0Row22 : List B3_20 := [.b1, .b2, .b7, .b10, .b11, .b13, .b16]
private def menu0Row23 : List B3_20 := [.b1, .b3, .b8, .b10, .b11, .b12, .b13, .b14, .b15, .b16, .b17, .b18, .b19]
private def menu0Row24 : List B3_20 := [.b0, .b1, .b2, .b10, .b11, .b12]
private def menu0Row25 : List B3_20 := [.b3, .b12, .b15, .b18]
private def menu0Row26 : List B3_20 := [.b0, .b1, .b2, .b10, .b11, .b12]
private def menu0Row27 : List B3_20 := [.b3, .b11, .b12, .b15, .b18]
private def menu0Row28 : List B3_20 := [.b1, .b7, .b10, .b11, .b16]
private def menu0Row29 : List B3_20 := [.b1, .b3, .b8, .b10, .b12, .b14, .b15, .b16, .b17, .b18, .b19]
private def menu0Row30 : List B3_20 := [.b1, .b2, .b7, .b10, .b11, .b13, .b16]
private def menu0Row31 : List B3_20 := [.b1, .b3, .b8, .b10, .b11, .b12, .b13, .b14, .b15, .b16, .b17, .b18, .b19]
private def menu0Row32 : List B3_20 := [.b0, .b1, .b2, .b3, .b4, .b5, .b6, .b7, .b8, .b9]
private def menu0Row33 : List B3_20 := [.b3, .b6, .b8, .b9, .b12]
private def menu0Row34 : List B3_20 := [.b2, .b4, .b5, .b7, .b9]
private def menu0Row35 : List B3_20 := [.b3, .b5, .b6, .b8, .b9, .b18]
private def menu0Row36 : List B3_20 := [.b0, .b1, .b4, .b5, .b7, .b8]
private def menu0Row37 : List B3_20 := [.b3, .b4, .b6, .b7, .b8, .b9, .b12, .b17]
private def menu0Row38 : List B3_20 := [.b2, .b4, .b5, .b7]
private def menu0Row39 : List B3_20 := [.b3, .b4, .b5, .b6, .b7, .b8, .b9, .b17, .b18, .b19]
private def menu0Row40 : List B3_20 := [.b0, .b1, .b2, .b4, .b5, .b6, .b7]
private def menu0Row41 : List B3_20 := [.b6, .b8, .b9, .b12]
private def menu0Row42 : List B3_20 := [.b2, .b4, .b5, .b7]
private def menu0Row43 : List B3_20 := [.b5, .b6, .b8, .b9, .b18]
private def menu0Row44 : List B3_20 := [.b0, .b1, .b4, .b5, .b7]
private def menu0Row45 : List B3_20 := [.b4, .b6, .b7, .b8, .b9, .b12, .b17]
private def menu0Row46 : List B3_20 := [.b2, .b4, .b5, .b7, .b16]
private def menu0Row47 : List B3_20 := [.b4, .b5, .b6, .b7, .b8, .b9, .b16, .b17, .b18, .b19]
private def menu0Row48 : List B3_20 := [.b0, .b1, .b2, .b3, .b5, .b10]
private def menu0Row49 : List B3_20 := [.b0, .b2, .b3, .b6, .b12]
private def menu0Row50 : List B3_20 := [.b0, .b1, .b2, .b5, .b10, .b11]
private def menu0Row51 : List B3_20 := [.b0, .b2, .b3, .b5, .b6, .b9, .b11, .b12, .b15, .b18]
private def menu0Row52 : List B3_20 := [.b0, .b1, .b5, .b7, .b10]
private def menu0Row53 : List B3_20 := [.b0, .b1, .b3, .b6, .b7, .b8, .b10, .b12, .b14, .b17]
private def menu0Row54 : List B3_20 := [.b0, .b1, .b2, .b5, .b7, .b10, .b11, .b13]
private def menu0Row55 : List B3_20 := [.b0, .b1, .b2, .b3, .b5, .b6, .b7, .b8, .b9, .b10, .b11, .b12, .b13, .b14, .b15, .b17, .b18, .b19]
private def menu0Row56 : List B3_20 := [.b0, .b1, .b2, .b5, .b10]
private def menu0Row57 : List B3_20 := [.b0, .b2, .b3, .b6, .b12]
private def menu0Row58 : List B3_20 := [.b0, .b1, .b2, .b5, .b10, .b11]
private def menu0Row59 : List B3_20 := [.b0, .b2, .b3, .b5, .b6, .b9, .b11, .b12, .b15, .b18]
private def menu0Row60 : List B3_20 := [.b0, .b1, .b4, .b5, .b7, .b10]
private def menu0Row61 : List B3_20 := [.b0, .b1, .b3, .b4, .b6, .b7, .b8, .b10, .b12, .b14, .b17]
private def menu0Row62 : List B3_20 := [.b0, .b1, .b2, .b4, .b5, .b7, .b10, .b11, .b13, .b16]
private def menu0Row63 : List B3_20 := [.b0, .b1, .b2, .b3, .b4, .b5, .b6, .b7, .b8, .b9, .b10, .b11, .b12, .b13, .b14, .b15, .b16, .b17, .b18, .b19]

private def menu0 (r1 : B6) : List B3_20 := (if r1.b0 then (if r1.b1 then (if r1.b2 then (if r1.b3 then (if r1.b4 then (if r1.b5 then menu0Row63 else menu0Row31) else (if r1.b5 then menu0Row47 else menu0Row15)) else (if r1.b4 then (if r1.b5 then menu0Row55 else menu0Row23) else (if r1.b5 then menu0Row39 else menu0Row7))) else (if r1.b3 then (if r1.b4 then (if r1.b5 then menu0Row59 else menu0Row27) else (if r1.b5 then menu0Row43 else menu0Row11)) else (if r1.b4 then (if r1.b5 then menu0Row51 else menu0Row19) else (if r1.b5 then menu0Row35 else menu0Row3)))) else (if r1.b2 then (if r1.b3 then (if r1.b4 then (if r1.b5 then menu0Row61 else menu0Row29) else (if r1.b5 then menu0Row45 else menu0Row13)) else (if r1.b4 then (if r1.b5 then menu0Row53 else menu0Row21) else (if r1.b5 then menu0Row37 else menu0Row5))) else (if r1.b3 then (if r1.b4 then (if r1.b5 then menu0Row57 else menu0Row25) else (if r1.b5 then menu0Row41 else menu0Row9)) else (if r1.b4 then (if r1.b5 then menu0Row49 else menu0Row17) else (if r1.b5 then menu0Row33 else menu0Row1))))) else (if r1.b1 then (if r1.b2 then (if r1.b3 then (if r1.b4 then (if r1.b5 then menu0Row62 else menu0Row30) else (if r1.b5 then menu0Row46 else menu0Row14)) else (if r1.b4 then (if r1.b5 then menu0Row54 else menu0Row22) else (if r1.b5 then menu0Row38 else menu0Row6))) else (if r1.b3 then (if r1.b4 then (if r1.b5 then menu0Row58 else menu0Row26) else (if r1.b5 then menu0Row42 else menu0Row10)) else (if r1.b4 then (if r1.b5 then menu0Row50 else menu0Row18) else (if r1.b5 then menu0Row34 else menu0Row2)))) else (if r1.b2 then (if r1.b3 then (if r1.b4 then (if r1.b5 then menu0Row60 else menu0Row28) else (if r1.b5 then menu0Row44 else menu0Row12)) else (if r1.b4 then (if r1.b5 then menu0Row52 else menu0Row20) else (if r1.b5 then menu0Row36 else menu0Row4))) else (if r1.b3 then (if r1.b4 then (if r1.b5 then menu0Row56 else menu0Row24) else (if r1.b5 then menu0Row40 else menu0Row8)) else (if r1.b4 then (if r1.b5 then menu0Row48 else menu0Row16) else (if r1.b5 then menu0Row32 else menu0Row0))))))

/-- Depth-6 binary tree universal quantifier over `B6` (stack depth 6 instead of 64). -/
private def allB1 (f : Bool → Bool) : Bool := f false && f true

private def allB6Tree (f : B6 → Bool) : Bool :=
  allB1 fun b0 => allB1 fun b1 => allB1 fun b2 =>
    allB1 fun b3 => allB1 fun b4 => allB1 fun b5 => f ⟨b0, b1, b2, b3, b4, b5⟩

private theorem allB1_spec (f : Bool → Bool) (h : allB1 f = true) (b : Bool) : f b = true := by
  unfold allB1 at h
  rw [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem allB6Tree_spec (f : B6 → Bool) (h : allB6Tree f = true) (x : B6) : f x = true := by
  cases x with | mk b0 b1 b2 b3 b4 b5 =>
  have h0 := allB1_spec _ h b0
  have h1 := allB1_spec _ h0 b1
  have h2 := allB1_spec _ h1 b2
  have h3 := allB1_spec _ h2 b3
  have h4 := allB1_spec _ h3 b4
  exact allB1_spec _ h4 b5

private def checkCell6 (r0 r1 : B6) (rowMenu : List B3_20) : Bool :=
  let c := alloc6 r0 r1
  let a0 := c.toB6
  let a1 := a0.not
  let u := r0.sdiff r1
  let v := r1.sdiff r0
  let po := (u.subset a0 && v.subset a1) || a0.subset u || a1.subset v
  let ef1_0 := (a1.and r0).pop <= (a0.and r0).pop + 1
  let sym := a0 == (alloc6 r1.swapH r0.swapH).toB6.swapH.not
  let inMenu := rowMenu.any fun m => m == c
  let menuOpt := rowMenu.all fun m => (m.toB6.and r0).pop <= (a0.and r0).pop
  po && ef1_0 && sym && inMenu && menuOpt

/-- Verify all 64 `r0` reports for each fixed `r1` independently via depth-6 trees. -/
private theorem checkRow6_0 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, false, false, false, false⟩ menu0Row0) = true := rfl
private theorem checkRow6_1 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, false, false, false, false⟩ menu0Row1) = true := rfl
private theorem checkRow6_2 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, false, false, false, false⟩ menu0Row2) = true := rfl
private theorem checkRow6_3 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, false, false, false, false⟩ menu0Row3) = true := rfl
private theorem checkRow6_4 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, true, false, false, false⟩ menu0Row4) = true := rfl
private theorem checkRow6_5 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, true, false, false, false⟩ menu0Row5) = true := rfl
private theorem checkRow6_6 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, true, false, false, false⟩ menu0Row6) = true := rfl
private theorem checkRow6_7 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, true, false, false, false⟩ menu0Row7) = true := rfl
private theorem checkRow6_8 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, false, true, false, false⟩ menu0Row8) = true := rfl
private theorem checkRow6_9 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, false, true, false, false⟩ menu0Row9) = true := rfl
private theorem checkRow6_10 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, false, true, false, false⟩ menu0Row10) = true := rfl
private theorem checkRow6_11 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, false, true, false, false⟩ menu0Row11) = true := rfl
private theorem checkRow6_12 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, true, true, false, false⟩ menu0Row12) = true := rfl
private theorem checkRow6_13 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, true, true, false, false⟩ menu0Row13) = true := rfl
private theorem checkRow6_14 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, true, true, false, false⟩ menu0Row14) = true := rfl
private theorem checkRow6_15 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, true, true, false, false⟩ menu0Row15) = true := rfl
private theorem checkRow6_16 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, false, false, true, false⟩ menu0Row16) = true := rfl
private theorem checkRow6_17 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, false, false, true, false⟩ menu0Row17) = true := rfl
private theorem checkRow6_18 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, false, false, true, false⟩ menu0Row18) = true := rfl
private theorem checkRow6_19 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, false, false, true, false⟩ menu0Row19) = true := rfl
private theorem checkRow6_20 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, true, false, true, false⟩ menu0Row20) = true := rfl
private theorem checkRow6_21 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, true, false, true, false⟩ menu0Row21) = true := rfl
private theorem checkRow6_22 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, true, false, true, false⟩ menu0Row22) = true := rfl
private theorem checkRow6_23 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, true, false, true, false⟩ menu0Row23) = true := rfl
private theorem checkRow6_24 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, false, true, true, false⟩ menu0Row24) = true := rfl
private theorem checkRow6_25 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, false, true, true, false⟩ menu0Row25) = true := rfl
private theorem checkRow6_26 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, false, true, true, false⟩ menu0Row26) = true := rfl
private theorem checkRow6_27 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, false, true, true, false⟩ menu0Row27) = true := rfl
private theorem checkRow6_28 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, true, true, true, false⟩ menu0Row28) = true := rfl
private theorem checkRow6_29 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, true, true, true, false⟩ menu0Row29) = true := rfl
private theorem checkRow6_30 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, true, true, true, false⟩ menu0Row30) = true := rfl
private theorem checkRow6_31 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, true, true, true, false⟩ menu0Row31) = true := rfl
private theorem checkRow6_32 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, false, false, false, true⟩ menu0Row32) = true := rfl
private theorem checkRow6_33 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, false, false, false, true⟩ menu0Row33) = true := rfl
private theorem checkRow6_34 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, false, false, false, true⟩ menu0Row34) = true := rfl
private theorem checkRow6_35 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, false, false, false, true⟩ menu0Row35) = true := rfl
private theorem checkRow6_36 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, true, false, false, true⟩ menu0Row36) = true := rfl
private theorem checkRow6_37 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, true, false, false, true⟩ menu0Row37) = true := rfl
private theorem checkRow6_38 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, true, false, false, true⟩ menu0Row38) = true := rfl
private theorem checkRow6_39 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, true, false, false, true⟩ menu0Row39) = true := rfl
private theorem checkRow6_40 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, false, true, false, true⟩ menu0Row40) = true := rfl
private theorem checkRow6_41 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, false, true, false, true⟩ menu0Row41) = true := rfl
private theorem checkRow6_42 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, false, true, false, true⟩ menu0Row42) = true := rfl
private theorem checkRow6_43 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, false, true, false, true⟩ menu0Row43) = true := rfl
private theorem checkRow6_44 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, true, true, false, true⟩ menu0Row44) = true := rfl
private theorem checkRow6_45 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, true, true, false, true⟩ menu0Row45) = true := rfl
private theorem checkRow6_46 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, true, true, false, true⟩ menu0Row46) = true := rfl
private theorem checkRow6_47 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, true, true, false, true⟩ menu0Row47) = true := rfl
private theorem checkRow6_48 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, false, false, true, true⟩ menu0Row48) = true := rfl
private theorem checkRow6_49 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, false, false, true, true⟩ menu0Row49) = true := rfl
private theorem checkRow6_50 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, false, false, true, true⟩ menu0Row50) = true := rfl
private theorem checkRow6_51 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, false, false, true, true⟩ menu0Row51) = true := rfl
private theorem checkRow6_52 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, true, false, true, true⟩ menu0Row52) = true := rfl
private theorem checkRow6_53 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, true, false, true, true⟩ menu0Row53) = true := rfl
private theorem checkRow6_54 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, true, false, true, true⟩ menu0Row54) = true := rfl
private theorem checkRow6_55 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, true, false, true, true⟩ menu0Row55) = true := rfl
private theorem checkRow6_56 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, false, true, true, true⟩ menu0Row56) = true := rfl
private theorem checkRow6_57 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, false, true, true, true⟩ menu0Row57) = true := rfl
private theorem checkRow6_58 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, false, true, true, true⟩ menu0Row58) = true := rfl
private theorem checkRow6_59 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, false, true, true, true⟩ menu0Row59) = true := rfl
private theorem checkRow6_60 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, false, true, true, true, true⟩ menu0Row60) = true := rfl
private theorem checkRow6_61 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, false, true, true, true, true⟩ menu0Row61) = true := rfl
private theorem checkRow6_62 : allB6Tree (fun r0 => checkCell6 r0 ⟨false, true, true, true, true, true⟩ menu0Row62) = true := rfl
private theorem checkRow6_63 : allB6Tree (fun r0 => checkCell6 r0 ⟨true, true, true, true, true, true⟩ menu0Row63) = true := rfl

private theorem checkAll6 (r0 r1 : B6) : checkCell6 r0 r1 (menu0 r1) = true := by
  cases r1 with
  | mk b0 b1 b2 b3 b4 b5 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5
    · exact allB6Tree_spec _ checkRow6_0 r0
    · exact allB6Tree_spec _ checkRow6_32 r0
    · exact allB6Tree_spec _ checkRow6_16 r0
    · exact allB6Tree_spec _ checkRow6_48 r0
    · exact allB6Tree_spec _ checkRow6_8 r0
    · exact allB6Tree_spec _ checkRow6_40 r0
    · exact allB6Tree_spec _ checkRow6_24 r0
    · exact allB6Tree_spec _ checkRow6_56 r0
    · exact allB6Tree_spec _ checkRow6_4 r0
    · exact allB6Tree_spec _ checkRow6_36 r0
    · exact allB6Tree_spec _ checkRow6_20 r0
    · exact allB6Tree_spec _ checkRow6_52 r0
    · exact allB6Tree_spec _ checkRow6_12 r0
    · exact allB6Tree_spec _ checkRow6_44 r0
    · exact allB6Tree_spec _ checkRow6_28 r0
    · exact allB6Tree_spec _ checkRow6_60 r0
    · exact allB6Tree_spec _ checkRow6_2 r0
    · exact allB6Tree_spec _ checkRow6_34 r0
    · exact allB6Tree_spec _ checkRow6_18 r0
    · exact allB6Tree_spec _ checkRow6_50 r0
    · exact allB6Tree_spec _ checkRow6_10 r0
    · exact allB6Tree_spec _ checkRow6_42 r0
    · exact allB6Tree_spec _ checkRow6_26 r0
    · exact allB6Tree_spec _ checkRow6_58 r0
    · exact allB6Tree_spec _ checkRow6_6 r0
    · exact allB6Tree_spec _ checkRow6_38 r0
    · exact allB6Tree_spec _ checkRow6_22 r0
    · exact allB6Tree_spec _ checkRow6_54 r0
    · exact allB6Tree_spec _ checkRow6_14 r0
    · exact allB6Tree_spec _ checkRow6_46 r0
    · exact allB6Tree_spec _ checkRow6_30 r0
    · exact allB6Tree_spec _ checkRow6_62 r0
    · exact allB6Tree_spec _ checkRow6_1 r0
    · exact allB6Tree_spec _ checkRow6_33 r0
    · exact allB6Tree_spec _ checkRow6_17 r0
    · exact allB6Tree_spec _ checkRow6_49 r0
    · exact allB6Tree_spec _ checkRow6_9 r0
    · exact allB6Tree_spec _ checkRow6_41 r0
    · exact allB6Tree_spec _ checkRow6_25 r0
    · exact allB6Tree_spec _ checkRow6_57 r0
    · exact allB6Tree_spec _ checkRow6_5 r0
    · exact allB6Tree_spec _ checkRow6_37 r0
    · exact allB6Tree_spec _ checkRow6_21 r0
    · exact allB6Tree_spec _ checkRow6_53 r0
    · exact allB6Tree_spec _ checkRow6_13 r0
    · exact allB6Tree_spec _ checkRow6_45 r0
    · exact allB6Tree_spec _ checkRow6_29 r0
    · exact allB6Tree_spec _ checkRow6_61 r0
    · exact allB6Tree_spec _ checkRow6_3 r0
    · exact allB6Tree_spec _ checkRow6_35 r0
    · exact allB6Tree_spec _ checkRow6_19 r0
    · exact allB6Tree_spec _ checkRow6_51 r0
    · exact allB6Tree_spec _ checkRow6_11 r0
    · exact allB6Tree_spec _ checkRow6_43 r0
    · exact allB6Tree_spec _ checkRow6_27 r0
    · exact allB6Tree_spec _ checkRow6_59 r0
    · exact allB6Tree_spec _ checkRow6_7 r0
    · exact allB6Tree_spec _ checkRow6_39 r0
    · exact allB6Tree_spec _ checkRow6_23 r0
    · exact allB6Tree_spec _ checkRow6_55 r0
    · exact allB6Tree_spec _ checkRow6_15 r0
    · exact allB6Tree_spec _ checkRow6_47 r0
    · exact allB6Tree_spec _ checkRow6_31 r0
    · exact allB6Tree_spec _ checkRow6_63 r0

/-! ### Bridge from `B6` combinatorial verification to `Finset (Fin 6)` -/

private theorem fin6_cases (g : Fin 6) :
    g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega

private def ofFinset6 (S : Finset (Fin 6)) : B6 :=
  ⟨decide ((0 : Fin 6) ∈ S), decide ((1 : Fin 6) ∈ S), decide ((2 : Fin 6) ∈ S),
   decide ((3 : Fin 6) ∈ S), decide ((4 : Fin 6) ∈ S), decide ((5 : Fin 6) ∈ S)⟩

private def toAlloc6 (a : B6) : Allocation 2 6 :=
  fun g => if a.get g then 0 else 1

private theorem ofFinset6_get (S : Finset (Fin 6)) (g : Fin 6) :
    (ofFinset6 S).get g = true ↔ g ∈ S := by
  rcases fin6_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ofFinset6, B6.get]

private theorem toAlloc6_mem_bundle0 (a : B6) (g : Fin 6) :
    g ∈ bundle (toAlloc6 a) 0 ↔ a.get g = true := by
  rw [mem_bundle_iff]
  unfold toAlloc6
  cases h : a.get g <;> simp

private theorem toAlloc6_mem_bundle1 (a : B6) (g : Fin 6) :
    g ∈ bundle (toAlloc6 a) 1 ↔ a.not.get g = true := by
  rw [mem_bundle_iff]
  unfold toAlloc6
  cases a with | mk b0 b1 b2 b3 b4 b5 =>
  rcases fin6_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [B6.get, B6.not]

private theorem B6_and_get (x y : B6) (g : Fin 6) :
    (x.and y).get g = (x.get g && y.get g) := by
  rcases fin6_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem B6_sdiff_get (x y : B6) (g : Fin 6) :
    (x.sdiff y).get g = (x.get g && !y.get g) := by
  rcases fin6_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem B6_not_not (x : B6) : x.not.not = x := by
  cases x with | mk b0 b1 b2 b3 b4 b5 =>
  simp [B6.not]

private theorem B6_swapH_swapH (x : B6) : x.swapH.swapH = x := by
  cases x; rfl

private theorem B6_swapH_not (x : B6) : x.swapH.not = x.not.swapH := by
  cases x; rfl

private theorem B6_and_swapH (x y : B6) : (x.and y).swapH = x.swapH.and y.swapH := by
  cases x; cases y; rfl

private theorem B6_pop_swapH (x : B6) : x.swapH.pop = x.pop := by
  cases x with | mk b0 b1 b2 b3 b4 b5 =>
  dsimp only [B6.swapH, B6.pop]
  omega

private theorem B6_subset_iff (x y : B6) :
    x.subset y = true ↔ ∀ g : Fin 6, x.get g = true → y.get g = true := by
  cases x with | mk x0 x1 x2 x3 x4 x5 =>
  cases y with | mk y0 y1 y2 y3 y4 y5 =>
  constructor
  · intro h g hg
    rcases fin6_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [B6.get, B6.subset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h hg ⊢
    · cases x0 <;> cases y0 <;> simp_all
    · cases x1 <;> cases y1 <;> simp_all
    · cases x2 <;> cases y2 <;> simp_all
    · cases x3 <;> cases y3 <;> simp_all
    · cases x4 <;> cases y4 <;> simp_all
    · cases x5 <;> cases y5 <;> simp_all
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp only [B6.get] at h0 h1 h2 h3 h4 h5
    simp only [B6.subset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · cases x0 <;> cases y0 <;> simp_all
    · cases x1 <;> cases y1 <;> simp_all
    · cases x2 <;> cases y2 <;> simp_all
    · cases x3 <;> cases y3 <;> simp_all
    · cases x4 <;> cases y4 <;> simp_all
    · cases x5 <;> cases y5 <;> simp_all

private theorem card_filter_eq_B6_pop (x : B6) (S : Finset (Fin 6))
    (hS : ∀ g : Fin 6, g ∈ S ↔ x.get g = true) : S.card = x.pop := by
  have h1 : S.card = ∑ g : Fin 6, if g ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1; ext g; simp
  rw [h1, Fin.sum_univ_six]
  have he : ∀ g : Fin 6, (if g ∈ S then 1 else 0) = b2n6 (x.get g) := by
    intro g
    by_cases hg : g ∈ S
    · simp only [hg, ite_true, (hS g).mp hg]; rfl
    · simp only [hg, ite_false]
      cases hb : x.get g
      · rfl
      · exact (hg ((hS g).mpr hb)).elim
  rw [he 0, he 1, he 2, he 3, he 4, he 5]
  rfl

private theorem alloc6_sym (r0 r1 : B6) :
    (alloc6 r0 r1).toB6 = (alloc6 r1.swapH r0.swapH).toB6.swapH.not := by
  have h := checkAll6 r0 r1
  simp only [checkCell6, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

private theorem alloc6_ic0 (r0 r0' r1 : B6) :
    ((alloc6 r0' r1).toB6.and r0).pop ≤ ((alloc6 r0 r1).toB6.and r0).pop := by
  have h1 := checkAll6 r0' r1
  simp only [checkCell6, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h1
  obtain ⟨m, hm_mem, hm_eq⟩ := h1.1.2
  have h2 := checkAll6 r0 r1
  simp only [checkCell6, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  have hopt := h2.2 m hm_mem
  rw [hm_eq] at hopt
  exact hopt

private theorem alloc6_ic1 (r0 r1 r1' : B6) :
    ((alloc6 r0 r1').toB6.not.and r1).pop ≤ ((alloc6 r0 r1).toB6.not.and r1).pop := by
  have hs1 := alloc6_sym r0 r1'
  have hs2 := alloc6_sym r0 r1
  rw [hs1, hs2, B6_not_not, B6_not_not]
  have hp1 : ((alloc6 r1'.swapH r0.swapH).toB6.swapH.and r1).pop =
      ((alloc6 r1'.swapH r0.swapH).toB6.and r1.swapH).pop := by
    rw [← B6_pop_swapH, B6_and_swapH, B6_swapH_swapH]
  have hp2 : ((alloc6 r1.swapH r0.swapH).toB6.swapH.and r1).pop =
      ((alloc6 r1.swapH r0.swapH).toB6.and r1.swapH).pop := by
    rw [← B6_pop_swapH, B6_and_swapH, B6_swapH_swapH]
  rw [hp1, hp2]
  exact alloc6_ic0 r1.swapH r1'.swapH r0.swapH

private theorem alloc6_ef1_0 (r0 r1 : B6) :
    ((alloc6 r0 r1).toB6.not.and r0).pop ≤ ((alloc6 r0 r1).toB6.and r0).pop + 1 := by
  have h := checkAll6 r0 r1
  simp only [checkCell6, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

private theorem alloc6_ef1_1 (r0 r1 : B6) :
    ((alloc6 r0 r1).toB6.and r1).pop ≤ ((alloc6 r0 r1).toB6.not.and r1).pop + 1 := by
  have hs := alloc6_sym r0 r1
  rw [hs, B6_not_not]
  have hp1 : ((alloc6 r1.swapH r0.swapH).toB6.swapH.not.and r1).pop =
      ((alloc6 r1.swapH r0.swapH).toB6.not.and r1.swapH).pop := by
    rw [← B6_pop_swapH, B6_and_swapH, B6_swapH_not, B6_swapH_swapH]
  have hp2 : ((alloc6 r1.swapH r0.swapH).toB6.swapH.and r1).pop =
      ((alloc6 r1.swapH r0.swapH).toB6.and r1.swapH).pop := by
    rw [← B6_pop_swapH, B6_and_swapH, B6_swapH_swapH]
  rw [hp1, hp2]
  exact alloc6_ef1_0 r1.swapH r0.swapH

private def univBalancedM6 : Mechanism 2 6 :=
  fun H => toAlloc6 (alloc6 (ofFinset6 (H 0)) (ofFinset6 (H 1))).toB6

/-- Bonus flagship theorem: at `n = 2, m = 6` (where Maximum Nash Welfare fails truthfulness),
    there exists a single `(q, p)`-independent deterministic mechanism satisfying
    `Truthful ∧ EF1 ∧ ParetoOptimal` simultaneously for every real `0 < q < p`. -/
theorem universal_balanced_n2_m6_proof :
    ∃ (M : Mechanism 2 6),
      ∀ (q p : ℝ), 0 < q → q < p →
        Truthful q p M ∧ (∀ H, EF1 q p H (M H)) ∧ (∀ H, ParetoOptimal q p H (M H)) := by
  refine ⟨univBalancedM6, universal_balanced_n2_of_comb (k := 3) univBalancedM6 ?_ ?_ ?_ ?_ ?_⟩
  · intro H
    rw [card_filter_eq_B6_pop (alloc6 (ofFinset6 (H 0)) (ofFinset6 (H 1))).toB6
      (bundle (univBalancedM6 H) 0) (fun g => toAlloc6_mem_bundle0 _ g)]
    exact B3_20_pop_eq_three _
  · intro H
    have h := checkAll6 (ofFinset6 (H 0)) (ofFinset6 (H 1))
    simp only [checkCell6, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1.1.1.1 with (⟨hu, hv⟩ | ha0) | ha1
    · left
      rw [B6_subset_iff] at hu hv
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩
      · rw [Finset.mem_sdiff] at hg
        rw [univBalancedM6, toAlloc6_mem_bundle0]
        apply hu g
        rw [B6_sdiff_get, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨(ofFinset6_get (H 0) g).mpr hg.1, ?_⟩
        cases hb : (ofFinset6 (H 1)).get g
        · rfl
        · exact (hg.2 ((ofFinset6_get (H 1) g).mp hb)).elim
      · rw [Finset.mem_sdiff] at hg
        rw [univBalancedM6, toAlloc6_mem_bundle1]
        apply hv g
        rw [B6_sdiff_get, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨(ofFinset6_get (H 1) g).mpr hg.1, ?_⟩
        cases hb : (ofFinset6 (H 0)).get g
        · rfl
        · exact (hg.2 ((ofFinset6_get (H 0) g).mp hb)).elim
    · right; left
      rw [B6_subset_iff] at ha0
      intro g hg
      rw [univBalancedM6, toAlloc6_mem_bundle0] at hg
      have hu := ha0 g hg
      rw [B6_sdiff_get, Bool.and_eq_true, Bool.not_eq_true'] at hu
      rw [Finset.mem_sdiff]
      exact ⟨(ofFinset6_get (H 0) g).mp hu.1,
        fun h1 => by rw [(ofFinset6_get (H 1) g).mpr h1] at hu; exact Bool.false_ne_true hu.2.symm⟩
    · right; right
      rw [B6_subset_iff] at ha1
      intro g hg
      rw [univBalancedM6, toAlloc6_mem_bundle1] at hg
      have hv := ha1 g hg
      rw [B6_sdiff_get, Bool.and_eq_true, Bool.not_eq_true'] at hv
      rw [Finset.mem_sdiff]
      exact ⟨(ofFinset6_get (H 1) g).mp hv.1,
        fun h0 => by rw [(ofFinset6_get (H 0) g).mpr h0] at hv; exact Bool.false_ne_true hv.2.symm⟩
  · intro H
    have h00 : (bundle (univBalancedM6 H) 0 ∩ H 0).card =
        ((alloc6 (ofFinset6 (H 0)) (ofFinset6 (H 1))).toB6.and (ofFinset6 (H 0))).pop := by
      apply card_filter_eq_B6_pop
      intro g
      rw [Finset.mem_inter, univBalancedM6, toAlloc6_mem_bundle0, B6_and_get, Bool.and_eq_true,
        ofFinset6_get]
    have h10 : (bundle (univBalancedM6 H) 1 ∩ H 0).card =
        ((alloc6 (ofFinset6 (H 0)) (ofFinset6 (H 1))).toB6.not.and (ofFinset6 (H 0))).pop := by
      apply card_filter_eq_B6_pop
      intro g
      rw [Finset.mem_inter, univBalancedM6, toAlloc6_mem_bundle1, B6_and_get, Bool.and_eq_true,
        ofFinset6_get]
    have h11 : (bundle (univBalancedM6 H) 1 ∩ H 1).card =
        ((alloc6 (ofFinset6 (H 0)) (ofFinset6 (H 1))).toB6.not.and (ofFinset6 (H 1))).pop := by
      apply card_filter_eq_B6_pop
      intro g
      rw [Finset.mem_inter, univBalancedM6, toAlloc6_mem_bundle1, B6_and_get, Bool.and_eq_true,
        ofFinset6_get]
    have h01 : (bundle (univBalancedM6 H) 0 ∩ H 1).card =
        ((alloc6 (ofFinset6 (H 0)) (ofFinset6 (H 1))).toB6.and (ofFinset6 (H 1))).pop := by
      apply card_filter_eq_B6_pop
      intro g
      rw [Finset.mem_inter, univBalancedM6, toAlloc6_mem_bundle0, B6_and_get, Bool.and_eq_true,
        ofFinset6_get]
    rw [h00, h10, h11, h01]
    exact ⟨alloc6_ef1_0 _ _, alloc6_ef1_1 _ _⟩
  · intro H H0'
    have hupd0 : Function.update H 0 H0' 0 = H0' := by simp
    have hupd1 : Function.update H 0 H0' 1 = H 1 := by simp
    have hlhs : (bundle (univBalancedM6 (Function.update H 0 H0')) 0 ∩ H 0).card =
        ((alloc6 (ofFinset6 H0') (ofFinset6 (H 1))).toB6.and (ofFinset6 (H 0))).pop := by
      apply card_filter_eq_B6_pop
      intro g
      rw [Finset.mem_inter, univBalancedM6, hupd0, hupd1, toAlloc6_mem_bundle0, B6_and_get,
        Bool.and_eq_true, ofFinset6_get]
    have hrhs : (bundle (univBalancedM6 H) 0 ∩ H 0).card =
        ((alloc6 (ofFinset6 (H 0)) (ofFinset6 (H 1))).toB6.and (ofFinset6 (H 0))).pop := by
      apply card_filter_eq_B6_pop
      intro g
      rw [Finset.mem_inter, univBalancedM6, toAlloc6_mem_bundle0, B6_and_get,
        Bool.and_eq_true, ofFinset6_get]
    rw [hlhs, hrhs]
    exact alloc6_ic0 _ _ _
  · intro H H1'
    have hupd0 : Function.update H 1 H1' 0 = H 0 := by simp
    have hupd1 : Function.update H 1 H1' 1 = H1' := by simp
    have hlhs : (bundle (univBalancedM6 (Function.update H 1 H1')) 1 ∩ H 1).card =
        ((alloc6 (ofFinset6 (H 0)) (ofFinset6 H1')).toB6.not.and (ofFinset6 (H 1))).pop := by
      apply card_filter_eq_B6_pop
      intro g
      rw [Finset.mem_inter, univBalancedM6, hupd0, hupd1, toAlloc6_mem_bundle1, B6_and_get,
        Bool.and_eq_true, ofFinset6_get]
    have hrhs : (bundle (univBalancedM6 H) 1 ∩ H 1).card =
        ((alloc6 (ofFinset6 (H 0)) (ofFinset6 (H 1))).toB6.not.and (ofFinset6 (H 1))).pop := by
      apply card_filter_eq_B6_pop
      intro g
      rw [Finset.mem_inter, univBalancedM6, toAlloc6_mem_bundle1, B6_and_get,
        Bool.and_eq_true, ofFinset6_get]
    rw [hlhs, hrhs]
    exact alloc6_ic1 _ _ _

end UniversalN2M6

end BivaluedEF1PO

