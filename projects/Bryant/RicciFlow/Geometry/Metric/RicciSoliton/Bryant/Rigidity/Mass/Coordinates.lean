/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.RadialDifferential
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Flux
import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-! # Cartesian components in the transformed end chart -/

open Set Manifold
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)

theorem sum_coordinateAxis (v : Euc 4) : ∑ i, v i • coordinateAxis i = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, coordinateAxis] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

/-- Expand a genuine bilinear form in the fixed Cartesian basis in both slots. -/
theorem bilinear_coordinate_sum (Q : Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ) (v w : Euc 4) :
    Q v w = ∑ i, ∑ j, v i * w j * Q (coordinateAxis i) (coordinateAxis j) := by
  calc
    _ = Q (∑ i, v i • coordinateAxis i) (∑ j, w j • coordinateAxis j) := by
      rw [sum_coordinateAxis, sum_coordinateAxis]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Bilinear form corresponding exactly to the radial and spherical coefficient formula. -/
def shellBilinear (F b : ℝ → ℝ) (c : ℝ) (x : Euc 4) : Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ :=
  let ξ := innerSL ℝ (radialDirection x)
  let P := ξ.smulRight ξ
  let δ : Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ := DifferentialGeometry.euclideanMetric.inner x
  (1 - F (‖x‖ + c))⁻¹ • P + (b (‖x‖ + c) / ‖x‖) ^ 2 • (δ - P)

theorem shellBilinear_apply (F b : ℝ → ℝ) (c : ℝ) (x v w : Euc 4) :
    shellBilinear F b c x v w = shellForm F b c x v w := by
  simp only [shellBilinear, shellForm, radialDirection, add_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M}

/-- The shell metric pulls back smoothly on its specified domain in Cartesian coordinates. -/
theorem contDiffOn_chartForm (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞) (v w : Euc 4) :
    ContDiffOn ℝ ∞ (fun x => chartForm g e x v w) e.source := by
  exact ((contDiffOn_pullback_metric_coefficients g e.open_source e.contMDiffOn_toFun).clm_apply
    contDiffOn_const).clm_apply contDiffOn_const

/-- Pulling back the conformal metric through a composite chart first differentiates
the change of radius and then evaluates the old chart metric on the two resulting vectors. -/
theorem chartForm_conformal_trans (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞)
    (ψ : PartialDiffeomorph I₄ I₄ (Euc 4) (Euc 4) ∞) {h : M → ℝ} (hh : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ h)
    {y : Euc 4} (hy : y ∈ ψ.source) (hx : ψ y ∈ e.source) (v w : Euc 4) :
    chartForm (conformalMetricOfContDiff g h hh) (ψ.trans e) y v w =
      Real.exp (2 * h (e (ψ y))) *
        chartForm g e (ψ y) (fderiv ℝ (ψ : Euc 4 → Euc 4) y v)
          (fderiv ℝ (ψ : Euc 4 → Euc 4) y w) := by
  have hψ := ψ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds hy)
  have he := e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hx)
  change (conformalMetricOfContDiff g h hh).inner (e (ψ y))
    (mfderiv I₄ I₄ (e ∘ ψ) y v) (mfderiv I₄ I₄ (e ∘ ψ) y w) = _
  rw [conformalMetricOfContDiff_inner, mfderiv_comp y (he.mdifferentiableAt (by simp))
    (hψ.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

/-- The metric defect after flattening is exactly a sum of the errors in the original
Cartesian shell components evaluated at the changed radius. -/
theorem chartForm_defect_sum (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞)
    (ψ : PartialDiffeomorph I₄ I₄ (Euc 4) (Euc 4) ∞) {h : M → ℝ} (hh : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ h)
    (B b : ℝ → ℝ) (c : ℝ) {y : Euc 4} (hy : y ∈ ψ.source) (hx : ψ y ∈ e.source)
    (v w : Euc 4)
    (hflat : Real.exp (2 * h (e (ψ y))) * shellForm B b c (ψ y)
      (fderiv ℝ (ψ : Euc 4 → Euc 4) y v) (fderiv ℝ (ψ : Euc 4 → Euc 4) y w) = inner ℝ v w) :
    chartForm (conformalMetricOfContDiff g h hh) (ψ.trans e) y v w - inner ℝ v w =
      ∑ i, ∑ j, (Real.exp (2 * h (e (ψ y))) * (fderiv ℝ (ψ : Euc 4 → Euc 4) y v) i *
        (fderiv ℝ (ψ : Euc 4 → Euc 4) y w) j) *
        (chartForm g e (ψ y) (coordinateAxis i) (coordinateAxis j) -
          shellForm B b c (ψ y) (coordinateAxis i) (coordinateAxis j)) := by
  let A := fderiv ℝ (ψ : Euc 4 → Euc 4) y
  let Q := pullbackMetricCoefficients g e (ψ y) - shellBilinear B b c (ψ y)
  have hQ (v w : Euc 4) : Q v w = chartForm g e (ψ y) v w - shellForm B b c (ψ y) v w := by
    change _ - shellBilinear B b c (ψ y) v w = _
    rw [shellBilinear_apply]
    rfl
  rw [chartForm_conformal_trans e ψ hh hy hx, ← hflat, ← mul_sub, ← hQ,
    bilinear_coordinate_sum Q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hQ]
  ring

end BryantBlueprint
