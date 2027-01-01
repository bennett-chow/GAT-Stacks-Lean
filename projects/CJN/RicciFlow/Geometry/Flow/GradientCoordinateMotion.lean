/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.GradientDistanceVariation
import RicciFlow.CheegerJiangNaber.Splitting.DistanceUpper
import RicciFlow.Analysis.Estimates.AffineInterpolation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The actual gradient flow differentiates the original Euclidean tuple by
its Gram row. Integrating that row controls affine coordinate motion. -/

noncomputable section
open Bundle Manifold Set WithLp MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Along the actual gradient curve, the derivative of the original
Euclidean tuple is its actual row of gradient pairings. -/
theorem hasDerivAt_tuple_comp_of_gradient_velocity
    (g : SmoothRiemannianMetric I M) {k : ℕ} {u : Fin k → M → ℝ}
    {f : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hu : ∀ j, MDifferentiableAt I 𝓘(ℝ, ℝ) (u j) (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (γ t)))) :
    HasDerivAt (fun s => CheegerJiangNaber.coordinateValue u (γ s))
      (toLp 2 (fun j => g.inner (γ t) (gradFun g (u j) (γ t)) (gradFun g f (γ t)))) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  have hd : HasDerivAt (fun s j => u j (γ s))
      (fun j => g.inner (γ t) (gradFun g (u j) (γ t)) (gradFun g f (γ t))) t :=
    hasDerivAt_pi.mpr (fun j => hasDerivAt_comp_of_gradient_velocity g (hu j) hγ)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

/-- The original coordinate tuple follows the prescribed affine direction
up to the time integral of the actual Gram-row defect, with no rank factor. -/
theorem enorm_tuple_sub_linear_along_gradient_le
    (g : SmoothRiemannianMetric I M) {k : ℕ} {u : Fin k → M → ℝ}
    {f : M → ℝ} {γ : ℝ → M} {U : Set M} (hU : IsOpen U)
    (hu : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u j) U)
    {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hpath : MapsTo γ (Icc a b) U)
    (hvelocity : ∀ t ∈ Icc a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (γ t))))
    (v : EuclideanSpace ℝ (Fin k)) :
    ‖CheegerJiangNaber.coordinateValue u (γ b) -
      CheegerJiangNaber.coordinateValue u (γ a) - (b - a) • v‖ₑ ≤
      ∫⁻ t in Icc a b, ‖toLp 2 (fun j =>
        g.inner (γ t) (gradFun g (u j) (γ t)) (gradFun g f (γ t))) - v‖ₑ := by
  let G := fun t => CheegerJiangNaber.coordinateValue u (γ t) -
    CheegerJiangNaber.coordinateValue u (γ a) - (t - a) • v
  have hGc (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 G t := by
    have hu' := (CheegerJiangNaber.contMDiffOn_coordinateValue hu).contMDiffAt
      (hU.mem_nhds (hpath ht))
    have hc : ContDiffAt ℝ 1 (fun s => CheegerJiangNaber.coordinateValue u (γ s)) t :=
      (hu'.comp t hγ.contMDiffAt).contDiffAt
    exact (hc.sub contDiffAt_const).sub
      ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const)
  have hGd (t : ℝ) (ht : t ∈ Icc a b) : deriv G t =
      toLp 2 (fun j => g.inner (γ t) (gradFun g (u j) (γ t)) (gradFun g f (γ t))) - v := by
    have hd := hasDerivAt_tuple_comp_of_gradient_velocity g
      (fun j => ((hu j).contMDiffAt (hU.mem_nhds (hpath ht))).mdifferentiableAt one_ne_zero)
      (hvelocity t ht)
    simpa only [G, one_smul, Pi.sub_def, id_eq] using
      ((hd.sub_const (CheegerJiangNaber.coordinateValue u (γ a))).sub
        (((hasDerivAt_id t).sub_const a).smul_const v)).deriv
  have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
    (fun t ht => (hGc t ht).contDiffWithinAt) hab
  have hGa : G a = 0 := by simp [G]
  rw [hGa, sub_zero] at h
  apply h.trans_eq
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [hGd t ht]
end RicciFlow.Geometry.Operator
