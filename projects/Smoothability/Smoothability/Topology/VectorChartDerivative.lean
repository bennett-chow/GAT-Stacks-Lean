/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Vector-valued differentiation in the original chart at an interior point -/

public section
noncomputable section
open Bundle Set TauCeti.Manifold
open scoped Manifold Topology
namespace Smoothability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- At an actual interior point, the original tangent derivative is
ordinary differentiation through the SAME inverse chart and actual tangent coordinates.
No global model
boundarylessness or finite-dimensionality is required. -/
theorem mvfderiv_eq_fderiv_chart_apply (a x : M)
    (hx : x ∈ (trivializationAt F (TangentSpace I) a).baseSet)
    (hInt : I.IsInteriorPoint x) (f : M → G)
    (hf : MDifferentiableAt I 𝓘(ℝ, G) f x) (v : TangentSpace I x) :
    mvfderiv I f x v =
      fderiv ℝ (f ∘ (extChartAt I a).symm) (extChartAt I a x)
        ((trivializationAt F (TangentSpace I) a).continuousLinearMapAt ℝ x v) := by
  let χ := extChartAt I a
  have hx' : x ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hxχ : x ∈ χ.source := by
    change x ∈ (extChartAt I a).source
    simpa only [extChartAt_source] using hx'
  have hi : χ x ∈ interior χ.target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas H a) hx').mp hInt
  have hRange : range I ∈ nhds (χ x) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hi) (extChartAt_target_subset_range a)
  have hInv := (mdifferentiableWithinAt_extChartAt_symm (I := I)
    (χ.map_source hxχ)).mdifferentiableAt hRange
  have hL := TangentBundle.symmL_trivializationAt (I := I) hx'
  rw [mfderivWithin_of_mem_nhds hRange] at hL
  let w := (trivializationAt F (TangentSpace I) a).continuousLinearMapAt ℝ x v
  have hc := mvfderiv_comp_apply_of_eq (χ x) hf hInv (χ.left_inv hxχ) w
  rw [mvfderiv_eq_fderiv] at hc
  change fderiv ℝ (f ∘ χ.symm) (χ x) w =
    mvfderiv I f x (mfderiv 𝓘(ℝ, F) I χ.symm (χ x) w) at hc
  rw [← hL] at hc
  change fderiv ℝ (f ∘ χ.symm) (χ x) w =
    mvfderiv I f x ((trivializationAt F (TangentSpace I) a).symmL ℝ x w) at hc
  rw [Bundle.Trivialization.symmL_continuousLinearMapAt _ hx] at hc
  exact hc.symm

end Smoothability
