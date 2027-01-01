/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyIntegrability
import RicciFlow.Analysis.Heat.Evolving.CompleteNormalEntropy
import RicciFlow.Analysis.Integration.ActualGaussianTails
import RicciFlow.Analysis.Integration.TruncatedIntegralLimit
import RicciFlow.Geometry.Metric.Family.StaticNormalTube
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Complete weighted terminal entropy in a fixed reference volume -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open RicciFlow.Analysis.Integration
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A Gaussian upper bound and the actual local leading Gaussian determine the
complete signed weighted entropy limit. The weight is only measurably bounded
away from the pole, and has a joint limit only at the terminal pole. No mass,
heat equation, compactness or Gaussian lower bound is assumed. -/
theorem complete_fixed_volume_weighted_entropy_limit
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (K : KernelFunction M) (p : M) {a T k C c : ℝ}
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hcpos : 0 < c)
    (hRic : RicciBoundedBelow q (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * k ^ 2)))
    (hu : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Continuous (terminalDensity K p T τ))
    (hpos : ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y, 0 ≤ terminalDensity K p T τ y)
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y,
      terminalDensity K p T τ y ≤ C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf q p y).toReal ^ 2 / (c * τ)))
    (hleading : ∀ R > (0 : ℝ), TendstoUniformlyOn
      (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E)
        K p T τ (expMap q p (Real.sqrt τ • v)))
      (fun v => Real.exp (-q.inner p v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | q.inner p v v ≤ R ^ 2})
    (w : ℝ → M → ℝ) (w₀ : ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ))
    (hb : ∃ B ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ B)
    (hl : Tendsto (Function.uncurry w)
      (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀)) :
    (∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0,
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
        terminalDensity K p T τ y * w τ y) (riemannianVolumeMeasure I M q)) ∧
    Tendsto (fun τ => ∫ y, terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y * w τ y ∂riemannianVolumeMeasure I M q)
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * w₀)) := by
  let f : ℝ → M → ℝ := fun τ y =>
    terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y
  obtain ⟨hfc, hi⟩ := complete_entropy_integrable_and_tails q hc K p hk hC hcpos
    hRic hu hpos hbound
  obtain ⟨B, hB, hbnd⟩ := hb
  have hwi : ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0,
      Integrable (fun y => f τ y * w τ y) (riemannianVolumeMeasure I M q) := by
    filter_upwards [self_mem_nhdsWithin, hbnd] with τ hτ hbw
    apply ((hi.1 τ hτ).abs.mul_const B).mono'
      ((hfc τ hτ).measurable.mul (hw τ hτ)).aestronglyMeasurable
    filter_upwards with y
    change ‖f τ y * w τ y‖ ≤ |f τ y| * B
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbw y) (abs_nonneg _)
  refine ⟨hwi, ?_⟩
  obtain ⟨N, hN⟩ := exists_static_normalChartTube (stdOrthonormalBasis ℝ E) q hc T p
  apply tendsto_integral_of_truncated_limits (fun _ => riemannianVolumeMeasure I M q)
    (fun τ y => f τ y * w τ y)
    (fun A τ => riemannianClosedBallOf q p (A * Real.sqrt τ))
    (fun A _ τ => (isClosed_riemannianClosedBallOf q p (A * Real.sqrt τ)).measurableSet) hwi
    (fun A => (∫ v : E in Metric.closedBall 0 A,
      (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) * w₀)
  · intro A hA
    exact normalBall_weighted_entropy_of_leading_gaussian q N hN hleading w w₀
      ⟨B, hB, hbnd⟩ hl hwi hA
  · exact tendsto_normalized_gaussian_entropy_closedBall.mul_const w₀
  · intro ε hε
    have hB1 : 0 < B + 1 := by positivity
    obtain ⟨A₀, hA₀, ht⟩ := hi.2 (ε / (B + 1)) (div_pos hε hB1)
    refine ⟨A₀, hA₀, ?_⟩
    intro A hA
    filter_upwards [self_mem_nhdsWithin, hbnd, hwi] with τ hτ hbw hfit
    calc
      _ ≤ ∫ y in (riemannianClosedBallOf q p (A * Real.sqrt τ))ᶜ, B * |f τ y|
          ∂riemannianVolumeMeasure I M q := by
        apply integral_mono hfit.abs.integrableOn ((hi.1 τ hτ).abs.const_mul B).integrableOn
        intro y
        change |f τ y * w τ y| ≤ B * |f τ y|
        rw [abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hbw y) (abs_nonneg _)
      _ = B * (∫ y in (riemannianClosedBallOf q p (A * Real.sqrt τ))ᶜ, |f τ y|
          ∂riemannianVolumeMeasure I M q) := integral_const_mul _ _
      _ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left (ht A hA τ hτ) hB
      _ ≤ (B + 1) * (ε / (B + 1)) := mul_le_mul_of_nonneg_right
        (by linarith) (div_nonneg hε.le hB1.le)
      _ = ε := mul_div_cancel₀ ε hB1.ne'

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
