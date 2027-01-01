/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-! Continuous functions with constant translation differences are affine in
that factor. This is the functional-equation step of CN15 Claim 5, after the
geometric Liouville theorem has made every translated difference constant. -/

/-- Constant translation differences determine one unique continuous real-linear
functional. The arbitrary transverse dependence is retained exactly. -/
theorem exists_unique_continuousLinearMap_of_constant_translation_difference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [Nonempty Y] (h : E → Y → ℝ)
    (hcont : ∀ y, Continuous (fun x => h x y))
    (htrans : ∀ v : E, ∃ c : ℝ, ∀ x : E, ∀ y : Y, h (x + v) y - h x y = c) :
    ∃! L : E →L[ℝ] ℝ, ∀ x y, h x y = h 0 y + L x := by
  classical
  let y0 : Y := Classical.choice inferInstance
  have hdiff (v x : E) (y : Y) : h (x + v) y - h x y = h v y0 - h 0 y0 := by
    obtain ⟨c, hc⟩ := htrans v
    simpa only [zero_add] using (hc x y).trans (hc 0 y0).symm
  let A : E →+ ℝ := {
    toFun := fun v => h v y0 - h 0 y0
    map_zero' := sub_self _
    map_add' := fun x v => by
      have hh := hdiff v x y0
      linarith }
  have hA : Continuous A := (hcont y0).sub continuous_const
  let L := A.toRealLinearMap hA
  have hL (x : E) (y : Y) : h x y = h 0 y + L x := by
    have hh := hdiff x 0 y
    simp only [zero_add] at hh
    change h x y = h 0 y + (h x y0 - h 0 y0)
    linarith
  refine ⟨L, hL, fun L' hL' => ?_⟩
  ext x
  have h1 := hL x y0
  have h2 := hL' x y0
  linarith
