/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCorrectionConstants
import RicciFlow.Geometry.Hodge.FrameStationaryPointwise
import RicciFlow.Geometry.Hodge.FrameProjectedPairing
import RicciFlow.Geometry.Hodge.ScalarVariance
import RicciFlow.Geometry.Metric.ScalarVarianceComparison
import RicciFlow.Geometry.Metric.ScalarSobolevComparison

/-!
# Uniform stationary correctors in a fixed metric envelope

The initial metric supplies scalar variance and normalized scalar Sobolev.
Actual two-sided quadratic comparison transfers them to fixed constants for
any target metric in the envelope. A fixed torsion ceiling supplies both
coercivity smallness bounds. The unique actual stationary corrector then
has the proved uniform size and genuine preprojection residual bounds.

The constants depend only on dimension, initial scalar constants, exponent
and comparison factor. No curvature of the target metric, future iterate,
convergence, derivative of torsion or solution estimate is assumed. Each
metric uses its own volume and mean; empty manifolds are included explicitly.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Initial scalar estimates and a fixed metric envelope produce the same uniquely
stationary corrector with uniform constants and the actual preprojection residual. -/
theorem existsUnique_coframeCorrection_of_metric_envelope
    (g₀ g : SmoothRiemannianMetric I M) {Q P₀ S₀ κ : ℝ}
    (hQ : 0 < Q) (hP₀ : 0 ≤ P₀) (hS₀ : 0 ≤ S₀) (hκ : 1 < κ)
    (hgap : ∀ f : C^∞⟮I, M; ℝ⟯,
      let μ := riemannianVolumeMeasure I M g₀
      (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) ≤
        P₀ * ∫ x, normGradSqFun g₀ f x ∂μ)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      let μ := riemannianVolumeMeasure I M g₀
      let μ₁ := (μ Set.univ)⁻¹ • μ
      (∫ x, ‖f x‖ ^ (2 * κ) ∂μ₁) ^ κ⁻¹ ≤
        S₀ * ((∫ x, ‖f x‖ ^ 2 ∂μ₁) + ∫ x, normGradSqFun g₀ f x ∂μ₁))
    (hcmp : ∀ x v, And (g₀.inner x v v ≤ Q * g.inner x v v)
      (g.inner x v v ≤ Q * g₀.inner x v v))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) {t u tmax : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htt : t ≤ tmax) (htmax : tmax ≤ 1)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (hsmall : 9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) *
      tmax ^ 2 * (P₀ * Q ^ (Module.finrank ℝ E + 1)) ≤ 1 / 2)
    (hprojection : 36 * (5 * (Fintype.card ι : ℝ) ^ 5 + (Fintype.card ι : ℝ) ^ 6) *
      tmax ^ 2 * (8 * (P₀ * Q ^ (Module.finrank ℝ E + 1) + 1)) ≤ 1 / 2)
    (hB : ∀ x, ∑ a, (normalizedMetric g 2).inner x
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x)
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x) ≤ u ^ 2) :
    let P := P₀ * Q ^ (Module.finrank ℝ E + 1)
    let c := Q ^ Module.finrank ℝ E
    let S := S₀ * c ^ κ⁻¹ * c * (1 + Q)
    ∃! α : ι → smoothMeanZeroFrameForms g X hframe horth 1,
      And (∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
        frameProjectedPairing g X hframe horth 0
          (coefficientRepresenter g X 1 (fun _ => a) + (α a).val) β.val = 0)
      (And (∀ x, Real.sqrt (∑ a, (normalizedMetric g 1).inner x ((α a).val x) ((α a).val x)) ≤
          coframeCorrectionSupConstant (Fintype.card ι) P S κ * u)
        (∀ x,
          let ρ := fun a => frameMeanComplement g X hframe horth 2
              (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)) +
            frameMeanProjection g X hframe horth 2
              (toFormL2 g 2 (exteriorDerivative (α a).val))
          Real.sqrt (2 * ∑ a, (normalizedMetric g 2).inner x (ρ a x) (ρ a x)) ≤
            coframeResidualSupConstant (Fintype.card ι) P S κ * t * u)) := by
  intro P c S
  have hc : 0 ≤ c := pow_nonneg hQ.le _
  have hP : 0 ≤ P := mul_nonneg hP₀ (pow_nonneg hQ.le _)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hvariance (f : C^∞⟮I, M; ℝ⟯) : integralSmooth g (f ^ 2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) +
      ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * (integralSmooth g f) ^ 2 := by
    apply integralSmooth_sq_le_of_scalar_variance
    exact Geometry.integral_norm_sub_average_sq_le_of_metric_comparison g₀ g hQ hP₀
      (fun x v => (hcmp x v).1) (fun x v => (hcmp x v).2) f.contMDiff (hgap f)
  have hsob' (f : C^∞⟮I, M; ℝ⟯) :
      (∫ x, ‖f x‖ ^ (2 * κ) ∂(ENNReal.ofReal
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
          riemannianVolumeMeasure I M g) ^ κ⁻¹ ≤
      S * ((∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
          riemannianVolumeMeasure I M g) +
        ∫ x, normGradSqFun g f x ∂(ENNReal.ofReal
          ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
            riemannianVolumeMeasure I M g) := by
    by_cases hM : Nonempty M
    · let : Nonempty M := hM
      let ν := riemannianVolumeMeasure I M g
      let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
      let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
      have hn : ENNReal.ofReal (ν.real Set.univ)⁻¹ = (ν Set.univ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos measureReal_univ_pos]
        exact congrArg Inv.inv (ENNReal.ofReal_toReal (measure_ne_top ν Set.univ))
      change (∫ x, ‖f x‖ ^ (2 * κ) ∂(ENNReal.ofReal (ν.real Set.univ)⁻¹) • ν) ^ κ⁻¹ ≤
        S * ((∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal (ν.real Set.univ)⁻¹) • ν) +
          ∫ x, normGradSqFun g f x ∂(ENNReal.ofReal (ν.real Set.univ)⁻¹) • ν)
      rw [hn]
      exact Geometry.integral_norm_rpow_le_of_metric_comparison g₀ g hQ hS₀
        (lt_trans zero_lt_one hκ) (fun x v => (hcmp x v).1)
        (fun x v => (hcmp x v).2) f.contMDiff (hsob f)
    · let : IsEmpty M := not_nonempty_iff.mp hM
      simp only [integral_of_isEmpty, zero_add, mul_zero,
        Real.zero_rpow (ne_of_gt (inv_pos.mpr (lt_trans zero_lt_one hκ))), le_refl]
  have hsq : t ^ 2 ≤ tmax ^ 2 := (sq_le_sq₀ ht (ht.trans htt)).mpr htt
  have hs : 9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) *
      t ^ 2 * P ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ 9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) * P by
        positivity)
    change _ * P ≤ _ at hsmall
    nlinarith only [hh, hsmall]
  have hp : 36 * (5 * (Fintype.card ι : ℝ) ^ 5 + (Fintype.card ι : ℝ) ^ 6) *
      t ^ 2 * (8 * (P + 1)) ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ 36 * (5 * (Fintype.card ι : ℝ) ^ 5 + (Fintype.card ι : ℝ) ^ 6) *
        (8 * (P + 1)) by positivity)
    change _ * (8 * (P + 1)) ≤ _ at hprojection
    nlinarith only [hh, hprojection]
  obtain ⟨α, ⟨hstat, ha, hr⟩, huniq⟩ := existsUnique_coframeCorrection_pointwise
    g X hframe horth D hD ht hu (htt.trans htmax) hT
    P ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ hP
    hvariance hs hp hB hS hκ hsob'
  refine ⟨α, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a β
    rw [frameProjectedPairing_apply]
    with_reducible exact hstat a β
  · dsimp only [coframeCorrectionSupConstant]
    exact ha
  · dsimp only [coframeResidualSupConstant]
    exact hr
  · intro β hβ
    rcases hβ with ⟨hstatβ, haβ, hrβ⟩
    apply huniq β
    refine ⟨?_, ?_, ?_⟩
    · intro a γ
      have h := hstatβ a γ
      rw [frameProjectedPairing_apply] at h
      with_reducible exact h
    · exact haβ
    · exact hrβ
end DifferentialGeometry.Geometry.Hodge.Frame
