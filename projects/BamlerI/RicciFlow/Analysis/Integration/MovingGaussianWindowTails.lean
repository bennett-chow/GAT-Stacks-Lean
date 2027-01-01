/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.MovingGaussianTails

/-! # Uniform absolute tails on fixed positive-time windows -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Integration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Gaussian envelopes on a closed positive-time window give actual
integrability and uniformly vanishing tails outside fixed reference balls.
The radius is chosen before the time, and all larger radii work. -/
theorem moving_gaussian_window_integrable_and_tails
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete q) (p : M) (f : ℝ → M → ℝ) {δ T k B c Λ : ℝ}
    (hδ : 0 < δ) (hk : 0 ≤ k) (hB : 0 ≤ B) (hcpos : 0 < c) (hΛ : 0 < Λ)
    (hupper : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x, ∀ v : TangentSpace I x,
      (g τ).inner x v v ≤ Λ * q.inner x v v)
    (hRic : RicciBoundedBelow q (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * k^2)))
    (hmeas : ∀ τ ∈ Icc δ T, Measurable (f τ))
    (hbound : ∀ τ ∈ Icc δ T, ∀ x,
      |f τ x| ≤ B * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf q p x).toReal^2 / (c * τ))) :
    (∀ τ ∈ Icc δ T, Integrable (f τ) (riemannianVolumeMeasure I M (g τ))) ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ T,
      (∫ x in (riemannianClosedBallOf q p R)ᶜ, |f τ x|
        ∂riemannianVolumeMeasure I M (g τ)) ≤ ε := by
  classical
  let F := fun τ x => if τ ∈ Icc δ T then f τ x else 0
  have hm (τ : ℝ) (_ : τ ∈ Ioc (0 : ℝ) T) : Measurable (F τ) := by
    by_cases ht : τ ∈ Icc δ T
    · simpa only [F, ite_eq_left ht] using hmeas τ ht
    · simp only [F, ite_eq_right ht]
      exact measurable_const
  have hb (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) (x : M) :
      |F τ x| ≤ B * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf q p x).toReal^2 / (c * τ)) := by
    by_cases ht : τ ∈ Icc δ T
    · simpa only [F, ite_eq_left ht] using hbound τ ht x
    · simp only [F, ite_eq_right ht, abs_zero]
      exact mul_nonneg (mul_nonneg hB (Real.rpow_nonneg hτ.1.le _)) (Real.exp_pos _).le
  obtain ⟨hi, ht⟩ := moving_gaussian_envelope_integrable_and_tails q g hc p F
    hk hB hcpos hΛ hupper hRic hm hb
  have hfi (τ : ℝ) (hτ : τ ∈ Icc δ T) :
      Integrable (f τ) (riemannianVolumeMeasure I M (g τ)) := by
    simpa only [F, ite_eq_left hτ] using hi τ ⟨hδ.trans_le hτ.1, hτ.2⟩
  refine ⟨hfi, ?_⟩
  intro ε hε
  obtain ⟨A, hA, htail⟩ := ht ε hε
  refine ⟨A * Real.sqrt T + 1, by positivity, ?_⟩
  intro R hR τ hτ
  have hτ' : τ ∈ Ioc (0 : ℝ) T := ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hrad : A * Real.sqrt τ ≤ R := by
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ.2) hA.le
    linarith
  have hbnd := htail A le_rfl τ hτ'
  simp only [F, ite_eq_left hτ] at hbnd
  apply le_trans _ hbnd
  apply setIntegral_mono_set (hfi τ hτ).abs.integrableOn
    (Eventually.of_forall (fun x => abs_nonneg (f τ x)))
  apply Eventually.of_forall
  intro x hx hsmall
  apply hx
  exact (show riemannianEDistOf q p x ≤ ENNReal.ofReal (A * Real.sqrt τ) from hsmall).trans
    (ENNReal.ofReal_le_ofReal hrad)

end RicciFlow.Analysis.Integration
