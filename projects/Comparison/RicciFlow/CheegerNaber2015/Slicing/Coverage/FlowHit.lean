/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Coverage.TrajectoryIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! A trajectory on which a smooth weight vanishes pays its initial weight in transport cost. -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

open Analysis.ODE Integral.Measure Geometry.Operator Geometry.Connection
  Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] in
/-- Chain rule for a scalar differentiable at one point of an integral curve. -/
theorem hasDerivAt_comp_integralCurve_of_mdifferentiableAt
    {f : M → ℝ} {X : ∀ x : M, TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    {t : ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f (γ t)) :
    HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (X (γ t))) t := by
  have hf' : HasMFDerivAt I 𝓘(ℝ, ℝ) f (γ t) (mfderiv I 𝓘(ℝ, ℝ) f (γ t)) :=
    MDifferentiableAt.hasMFDerivAt hf
  have hfd' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) t
      ((mfderiv I 𝓘(ℝ, ℝ) f (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) :=
    HasMFDerivAt.comp t (g := f) (f := γ) (hg := hf') (hf := hγ t)
  have hfd'' : HasFDerivAt (f ∘ γ)
      ((mfderiv I 𝓘(ℝ, ℝ) f (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) t :=
    (hasMFDerivAt_iff_hasFDerivAt.mp hfd')
  let a : ℝ := NormedSpace.fromTangentSpace (f (γ t))
    ((mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (X (γ t)))
  have hDlsmul :
      (mfderiv I 𝓘(ℝ, ℝ) f (γ t)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))) =
      (ContinuousLinearMap.toSpanSingleton ℝ a : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self]
    change NormedSpace.fromTangentSpace (f (γ t))
      ((mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (r • X (γ t))) = r • a
    rw [map_smul]
    rfl
  change HasDerivAt (f ∘ γ) a t
  exact hasDerivAt_iff_hasFDerivAt.mpr (hfd''.congr_fderiv hDlsmul)

/-- A single trajectory in the observation region. Its Jacobian weights the
cost of reaching a zero of the weight at any time up to one. -/
theorem weight_le_trajectory_cost_of_hits_zero (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    {D : Set M} (x : M) (hflow : MapsTo (curveAt X hc x) (Icc 0 1) D)
    {q cost : M → ℝ} (hq : ∀ y ∈ D, MDifferentiableAt I 𝓘(ℝ) q y)
    (hqI : ∀ y ∈ D, q y ∈ Icc 0 1) (hcost : ContinuousOn cost D)
    (hb : ∀ y ∈ D, |mvfderiv I q y (X y)| + |divergence (LeviCivita g) X y| ≤ cost y)
    (hhit : ∃ s ∈ Icc (0 : ℝ) 1, q (curveAt X hc x s) = 0) :
    ENNReal.ofReal (q x) ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (flowVolumeJacobian g X hc t x) *
      ENNReal.ofReal (cost (curveAt X hc x t)) := by
  let F := curveAt X hc x
  let J := fun t => flowVolumeJacobian g X hc t x
  let w := fun t => q (F t) * J t
  let c := fun t => J t * cost (F t)
  have hj t : HasDerivAt J (divergence (LeviCivita g) X (F t) * J t) t :=
    hasDerivAt_riemannianVolumeDensity_curveAt g X hc t x
  have hjpos t : 0 < J t := riemannianVolumeDensity_pos g _ x
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (curveAt_integralCurve X hc x t).continuousAt
  have hci : IntervalIntegrable c volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((continuous_iff_continuousAt.mpr (fun t => (hj t).continuousAt)).continuousOn.mul
        (hcost.comp hFc.continuousOn hflow))
  have hbound (t : ℝ) (ht : t ∈ Icc 0 1) : |deriv w t| ≤ c t := by
    have hy := hflow ht
    have hd := (hasDerivAt_comp_integralCurve_of_mdifferentiableAt
      (curveAt_integralCurve X hc x) (hq _ hy)).mul (hj t)
    have heq : deriv w t = _ := hd.deriv
    rw [heq]
    have hqabs : |q (F t)| ≤ 1 := by rw [abs_of_nonneg (hqI _ hy).1]; exact (hqI _ hy).2
    calc
      _ ≤ _ := abs_add_le _ _
      _ = |mvfderiv I q (F t) (X (F t))| * J t +
          |q (F t)| * (|divergence (LeviCivita g) X (F t)| * J t) := by
            simp only [abs_mul, abs_of_pos (hjpos t)]
            rfl
      _ ≤ (|mvfderiv I q (F t) (X (F t))| + |divergence (LeviCivita g) X (F t)|) * J t := by
            rw [add_mul]
            exact add_le_add le_rfl (mul_le_of_le_one_left
              (mul_nonneg (abs_nonneg _) (hjpos t).le) hqabs)
      _ ≤ c t := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hb _ hy) (hjpos t).le
  have hdi : IntervalIntegrable (deriv w) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply hci.1.mono' (measurable_deriv w).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hbound t ⟨ht.1.le, ht.2⟩
  have hreal := intervalIntegral.le_integral_of_hits_zero (w := w) zero_le_one
    (fun t ht => ((hasDerivAt_comp_integralCurve_of_mdifferentiableAt
      (curveAt_integralCurve X hc x) (hq _ (hflow ht))).mul (hj t)).differentiableAt.hasDerivAt)
    hdi hci hbound (hhit.imp fun s hs => ⟨hs.1, by simp [w, F, hs.2]⟩)
  have hw0 : w 0 = q x := by simp [w, F, J, flowVolumeJacobian, curveAt_zero,
    curveAtDiffeomorph_zero, Diffeomorph.pullbackMetric_refl, riemannianVolumeDensity_self]
  rw [hw0, intervalIntegral.integral_of_le zero_le_one] at hreal
  apply (ENNReal.ofReal_le_ofReal hreal).trans_eq
  rw [ofReal_integral_eq_lintegral_ofReal hci.1]
  · exact lintegral_congr fun t => ENNReal.ofReal_mul (hjpos t).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (abs_nonneg _).trans (hbound t ⟨ht.1.le, ht.2⟩)

end DifferentialGeometry
