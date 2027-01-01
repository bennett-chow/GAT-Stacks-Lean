/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalUniformEntropyIntegrand
import RicciFlow.Analysis.Integration.Measure.NormalBallRescaling
import RicciFlow.Analysis.Integration.GaussianMoment

/-! # Uniform weighted entropy integrals on actual rescaled normal balls -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {Λ E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One normal tube gives a weighted entropy integral limit uniformly over
compact terminal parameters and every member of the signed weight family.
The measure and normal change of variables are the actual geometric ones. -/
theorem normalBall_weighted_terminal_entropy_uniform
    {basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (N : NormalChartTube basis g J α) {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hd : UniformClosedDensityControl g K a b)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCN : C ⊆ N.base)
    (hCab : C ⊆ Ioc a b ×ˢ univ)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (hCJ₀ : ∀ q ∈ C, q.1 ∈ J₀)
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (hw : UniformTerminalWeightFamily g a C w w₀) {A : ℝ} (hA : 0 < A) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C,
      |(∫ y in riemannianClosedBallOf (g q.1) q.2 (A * Real.sqrt τ),
          terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
            terminalDensity K q.2 q.1 τ y * w i q τ y ∂sliceVolume g (q.1 - τ)) -
        (∫ v : E in Metric.closedBall 0 A,
          (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) * w₀ i q| < ε := by
  let P := Λ × C
  let Y (τ : ℝ) (q : ℝ × M) (v : E) := expMap (g q.1) q.2
    (orthonormalFrameVector basis (coordinateMetricFrame g α) q (Real.sqrt τ • v))
  let Z (τ : ℝ) (q : ℝ × M) (v : E) :=
    normalizedTerminalDensity (Module.finrank ℝ E) K q.2 q.1 τ (Y τ q v)
  let B (τ : ℝ) (q : ℝ × M) (v : E) :=
    normalCoordinateDensity basis (coordinateMetricFrame g α) g q (Real.sqrt τ • v) *
      riemannianVolumeDensity (g q.1) (g (q.1 - τ)) (Y τ q v)
  let F (τ : ℝ) (p : P) (v : E) :=
    B τ p.2.val v * -(Z τ p.2.val v * Real.log (Z τ p.2.val v)) *
      w p.1 p.2.val τ (Y τ p.2.val v)
  let G (p : P) (v : E) := (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4)) * w₀ p.1 p.2.val
  let U (τ : ℝ) (p : P) (y : M) := terminalPotential (Module.finrank ℝ E)
    K p.2.val.2 p.2.val.1 τ y * terminalDensity K p.2.val.2 p.2.val.1 τ y *
      w p.1 p.2.val τ y
  let c₀ := (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have hr : Tendsto (fun τ : ℝ => A * Real.sqrt τ) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).const_mul A
    simpa only [Real.sqrt_zero, mul_zero] using h.mono_left nhdsWithin_le_nhds
  have hrep : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ p : P,
      IntegrableOn (F τ p) (Metric.closedBall 0 A) ∧
      (∫ y in riemannianClosedBallOf (g p.2.val.1) p.2.val.2 (A * Real.sqrt τ),
        U τ p y ∂sliceVolume g (p.2.val.1 - τ)) =
          c₀ * ∫ v in Metric.closedBall (0 : E) A, F τ p v := by
    filter_upwards [self_mem_nhdsWithin, hr.eventually_lt_const N.radius_pos,
      hw.eventually_integrable_entropy hC hCab hK] with τ hτ hrad hfi p
    have hi := hfi p.1 p.2.val p.2.property
    have h := DifferentialGeometry.Integral.Measure.NormalChartTube.rescaled_closedBall_integral
      N (hCN p.2.property) (p.2.val.1 - τ) hτ hA.le hrad (U τ p) hi.integrableOn
    have he (v : E) :
        normalCoordinateDensity basis (coordinateMetricFrame g α) g p.2.val (Real.sqrt τ • v) *
          riemannianVolumeDensity (g p.2.val.1) (g (p.2.val.1 - τ)) (Y τ p.2.val v) *
            ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) * U τ p (Y τ p.2.val v)) =
          F τ p v := by
      dsimp only [U, F, B, Z]
      rw [terminalPotential_eq_neg_log_normalized _ K p.2.val.2 p.2.val.1 hτ]
      unfold normalizedTerminalDensity
      ring
    refine ⟨h.1.congr (Eventually.of_forall he), h.2.trans ?_⟩
    congr 1
    exact integral_congr_ae (Eventually.of_forall he)
  have hG (p : P) : IntegrableOn (G p) (Metric.closedBall 0 A) := by
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : E) A)
    exact (((continuous_norm.pow 2).div_const 4).mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 4))).mul_const _
      |>.continuousOn
  have hlim : ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ p : P, ∀ v ∈ Metric.closedBall 0 A,
      |F τ p v - G p v| < ε := by
    intro ε hε
    filter_upwards [normal_entropy_integrand_uniform N hd hC hCN hCab hJ₀ hg hCJ₀ hw hA ε hε]
      with τ hτ p v hv
    exact hτ p.1 p.2.val p.2.property v hv
  have hi := RicciFlow.Analysis.Integration.uniform_setIntegral_limit_of_uniform_error
    volume measurableSet_closedBall (isCompact_closedBall (0 : E) A).measure_lt_top.ne
    (C := univ) F G (hrep.mono (fun _ h p _ => (h p).1)) (fun p _ => hG p)
    (fun ε hε => (hlim ε hε).mono (fun _ h p _ => h p))
  intro ε hε
  filter_upwards [hrep, hi (ε / c₀) (div_pos hε hc₀)] with τ hr hi i q hq
  let p : P := (i, ⟨q, hq⟩)
  have hh := hi p (mem_univ _)
  have he : c₀ * (∫ v in Metric.closedBall (0 : E) A, G p v) =
      (∫ v : E in Metric.closedBall 0 A, c₀ *
        (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) * w₀ i q := by
    dsimp only [G, p]
    rw [integral_mul_const, integral_const_mul, mul_assoc]
  change |(∫ y in riemannianClosedBallOf (g q.1) q.2 (A * Real.sqrt τ),
    U τ p y ∂sliceVolume g (q.1 - τ)) - _| < ε
  rw [(hr p).2, ← he, ← mul_sub, abs_mul, abs_of_pos hc₀]
  have hh' := (lt_div_iff₀ hc₀).mp hh
  simpa only [mul_comm c₀] using hh'

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
