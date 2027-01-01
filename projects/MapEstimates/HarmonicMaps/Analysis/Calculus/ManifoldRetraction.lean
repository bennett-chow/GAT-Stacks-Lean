/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.AbsolutelyContinuousExtension
import HarmonicMaps.MeasureTheory.RectangleIntegral
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Actual AC tangency for smooth manifold retractions

A left inverse fixes the two actual embedded AC curves. Their derivatives are
fixed almost everywhere by the composite differential and pass to the rectangle.
No Riemannian estimate or tangency premise is used.
-/

section
noncomputable section
open Filter Function Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

section Manifold

variable {E H N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Actual embedded AC boundary curves satisfy the retraction-fixed direction
equations a.e. in the rectangle. The equations are derived from the given
left inverse, and the padded derivatives equal the original derivatives at
these same interior source points. No metric estimate or tangency premise
is used. This applies directly to the retraction constructed for the actual
canonical short-geodesic extension. -/
theorem ContMDiff.ae_rectangle_deriv_fixed_by_retraction
    {e : N → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → N} {O : Set F} (hO : IsOpen O) (heO : range e ⊆ O)
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r O) (hleft : LeftInverse r e)
    {U V : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b)
    (hv : AbsolutelyContinuousOnInterval (fun s => e (V s)) a b) (c d : ℝ) :
    ∀ᵐ x ∂volume.restrict
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo c d ∧ x 1 ∈ Ioo a b},
      DifferentiableAt ℝ (fun s => e (U s)) (x 1) ∧
      DifferentiableAt ℝ (fun s => e (V s)) (x 1) ∧
      fderiv ℝ (e ∘ r) (e (U (x 1))) (deriv (fun s => e (U s)) (x 1)) =
        deriv (fun s => e (U s)) (x 1) ∧
      fderiv ℝ (e ∘ r) (e (V (x 1))) (deriv (fun s => e (V s)) (x 1)) =
        deriv (fun s => e (V s)) (x 1) ∧
      deriv (IccExtend hab (fun y : Icc a b => e (U y))) (x 1) =
        deriv (fun s => e (U s)) (x 1) ∧
      deriv (IccExtend hab (fun y : Icc a b => e (V y))) (x 1) =
        deriv (fun s => e (V s)) (x 1) := by
  have hR : ContDiffOn ℝ 1 (e ∘ r) O :=
    (he.comp_contMDiffOn hr).contDiffOn.of_le (by simp)
  have huT := hu.ae_deriv_fixed_by_fderiv hab hO hR
    (fun s _ => heO (mem_range_self (U s)))
    (fun s _ => congrArg e (hleft (U s)))
  have hvT := hv.ae_deriv_fixed_by_fderiv hab hO hR
    (fun s _ => heO (mem_range_self (V s)))
    (fun s _ => congrArg e (hleft (V s)))
  have huR := MeasureTheory.ae_rectangle_of_ae_interval huT c d
  have hvR := MeasureTheory.ae_rectangle_of_ae_interval hvT c d
  have hQ : IsOpen
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo c d ∧ x 1 ∈ Ioo a b} :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  filter_upwards [huR, hvR, ae_restrict_mem hQ.measurableSet] with x hxU hxV hx
  exact ⟨hxU.1, hxV.1, hxU.2, hxV.2,
    Set.deriv_IccExtend_of_mem_Ioo hab (fun s => e (U s)) hx.2,
    Set.deriv_IccExtend_of_mem_Ioo hab (fun s => e (V s)) hx.2⟩

end Manifold

end
end
