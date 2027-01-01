/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalWeightedEntropy
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Distribution of a two-point heat potential on rescaled normal balls

This adapts Peng Lu's normal-coordinate calculation in
`NormalWeightedEntropy.normalBall_weighted_terminal_entropy_tendsto` to bounded
continuous functions of the potential, with a complete noncompact carrier. -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
namespace BryantBlueprint
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integrals of bounded continuous potential tests over a fixed rescaled ball converge
to their Euclidean Gaussian values. Only integrability of the bounded test times its heat
density on the ball and the local leading Gaussian are required. -/
theorem normalBall_potential_test_tendsto
    {basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (N : NormalChartTube basis g J α) {T : ℝ} {p : M} (hp : (T, p) ∈ N.base)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (hTJ : T ∈ J₀) {a : ℝ} {K : KernelFunction M} {A : ℝ} (hA : 0 < A)
    (hleading : TendstoUniformlyOn (fun τ (v : TangentSpace I p) =>
      normalizedTerminalDensity (Module.finrank ℝ E) K p T τ
        (expMap (g T) p (Real.sqrt τ • v))) (fun v => Real.exp (-(g T).inner p v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p v v ≤ A^2})
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (C : ℝ) (hC : ∀ t, |ψ t| ≤ C)
    (hfi : ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, IntegrableOn (fun y => terminalDensity K p T τ y *
      ψ (terminalPotential (Module.finrank ℝ E) K p T τ y))
        (riemannianClosedBallOf (g T) p (A * Real.sqrt τ))
        (riemannianVolumeMeasure I M (g (T - τ)))) :
    Tendsto (fun τ => ∫ y in riemannianClosedBallOf (g T) p (A * Real.sqrt τ),
      terminalDensity K p T τ y * ψ (terminalPotential (Module.finrank ℝ E) K p T τ y)
        ∂riemannianVolumeMeasure I M (g (T - τ))) (𝓝[Ioc (0 : ℝ) (T - a)] 0)
      (𝓝 ((4*Real.pi)^(-(Module.finrank ℝ E : ℝ)/2) * ∫ v : E in Metric.closedBall 0 A,
        Real.exp (-‖v‖^2/4) * ψ (‖v‖^2/4))) := by
  let L := 𝓝[Ioc (0 : ℝ) (T - a)] 0
  let frame := orthonormalFrameVector basis (coordinateMetricFrame g α) (T, p)
  let Y (τ : ℝ) (v : E) := expMap (g T) p (frame (Real.sqrt τ • v))
  let Z (τ : ℝ) (v : E) := normalizedTerminalDensity (Module.finrank ℝ E) K p T τ (Y τ v)
  let B (τ : ℝ) (v : E) := normalCoordinateDensity basis (coordinateMetricFrame g α)
    g (T, p) (Real.sqrt τ • v) * riemannianVolumeDensity (g T) (g (T - τ)) (Y τ v)
  let G (v : E) := Real.exp (-‖v‖ ^ 2 / 4)
  let F (τ : ℝ) (y : M) := terminalDensity K p T τ y *
    ψ (terminalPotential (Module.finrank ℝ E) K p T τ y)
  let c₀ := (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hframe (v : E) : (g T).inner p (frame v) (frame v) = ‖v‖ ^ 2 := by
    rw [N.frame_inner hp hJ₀ hg hTJ, real_inner_self_eq_norm_sq]
  have hsmul (r : ℝ) (v : E) : frame (r • v) = r • frame v := by
    simp only [frame, orthonormalFrameVector, inner_smul_right, Finset.smul_sum, smul_smul]
  have hZ : TendstoUniformlyOn Z G L (Metric.closedBall 0 A) := by
    have h := hleading
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with τ hτ v hv
    have hvA : ‖v‖ ≤ A := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    have hv' : frame v ∈ {u | (g T).inner p u u ≤ A ^ 2} := by
      change (g T).inner p (frame v) (frame v) ≤ A ^ 2
      rw [hframe]
      exact sq_le_sq₀ (norm_nonneg _) hA.le |>.mpr hvA
    have hh := hτ (frame v) hv'
    simpa only [hframe, Z, G, Y, hsmul] using hh
  have hB : TendstoUniformlyOn B (fun _ => (1 : ℝ)) L (Metric.closedBall 0 A) := by
    have h := N.rescaled_volume_density_tendsto_uniformly hp hJ₀ hg hTJ A
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    exact fun ε hε => (h ε hε).filter_mono nhdsWithin_le_nhds
  have hr : Tendsto (fun τ : ℝ => A * Real.sqrt τ) L (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).const_mul A
    simpa only [Real.sqrt_zero, mul_zero] using h.mono_left nhdsWithin_le_nhds
  have hcap : ∀ᶠ τ in L, A * Real.sqrt τ < N.radius := hr.eventually_lt_const N.radius_pos
  have hrep : ∀ᶠ τ in L,
      IntegrableOn (fun v => B τ v * Z τ v * ψ (-Real.log (Z τ v)))
        (Metric.closedBall 0 A) ∧
      (∫ y in riemannianClosedBallOf (g T) p (A * Real.sqrt τ), F τ y
        ∂riemannianVolumeMeasure I M (g (T - τ))) =
          c₀ * ∫ v in Metric.closedBall (0 : E) A,
            B τ v * Z τ v * ψ (-Real.log (Z τ v)) := by
    filter_upwards [self_mem_nhdsWithin, hcap, hfi] with τ hτ hrad hF
    have h := DifferentialGeometry.Integral.Measure.NormalChartTube.rescaled_closedBall_integral
      N hp (T - τ) hτ.1 hA.le hrad (F τ) hF
    have he (v : E) :
        normalCoordinateDensity basis (coordinateMetricFrame g α) g (T, p) (Real.sqrt τ • v) *
          riemannianVolumeDensity (g T) (g (T - τ)) (Y τ v) *
            ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) * F τ (Y τ v)) =
          B τ v * Z τ v * ψ (-Real.log (Z τ v)) := by
      dsimp only [F, B, Z]
      rw [terminalPotential_eq_neg_log_normalized _ K p T hτ.1]
      unfold normalizedTerminalDensity
      ring
    refine ⟨h.1.congr (Eventually.of_forall he), h.2.trans ?_⟩
    congr 1
    exact integral_congr_ae (Eventually.of_forall he)
  let V := Metric.closedBall (0 : E) A
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hlim : Tendsto (fun τ => ∫ v in V, B τ v * Z τ v * ψ (-Real.log (Z τ v))) L
      (𝓝 (∫ v in V, G v * ψ (‖v‖^2/4))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4*C)
      (hrep.mono fun _ h => h.1.aestronglyMeasurable) ?_
      (integrableOn_const (isCompact_closedBall (0 : E) A).measure_lt_top.ne) ?_
    · filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hZ) 1 zero_lt_one,
        (Metric.tendstoUniformlyOn_iff.mp hB) 1 zero_lt_one] with τ hz hb
      apply (ae_restrict_iff' measurableSet_closedBall).mpr
      filter_upwards [] with v hv
      have hG : |G v| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])
      have hZ₂ : |Z τ v| ≤ 2 := by
        have hh := (hz v hv).le
        rw [Real.dist_eq,abs_sub_comm] at hh
        have htri : |Z τ v| ≤ |Z τ v-G v| + |G v| := by
          simpa only [sub_zero] using abs_sub_le (Z τ v) (G v) 0
        linarith only [hh,hG,htri]
      have hB₂ : |B τ v| ≤ 2 := by
        have hh := (hb v hv).le
        rw [Real.dist_eq,abs_sub_comm,abs_le] at hh
        exact abs_le.mpr ⟨by linarith only [hh.1,hh.2],by linarith only [hh.1,hh.2]⟩
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      have h₁ := mul_le_mul hB₂ hZ₂ (abs_nonneg _) (by norm_num)
      exact (mul_le_mul h₁ (hC _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    · apply (ae_restrict_iff' measurableSet_closedBall).mpr
      filter_upwards [] with v hv
      have hz := hZ.tendsto_at hv
      have hb := hB.tendsto_at hv
      have hg : -Real.log (G v) = ‖v‖^2/4 := by rw [show G v = _ from rfl, Real.log_exp]; ring
      have hh := (hb.mul hz).mul (hψ.continuousAt.tendsto.comp (hz.log (Real.exp_pos _).ne').neg)
      simpa only [one_mul,hg,Function.comp_apply] using hh
  exact (hlim.const_mul c₀).congr' (hrep.mono fun _ h => h.2.symm)

end BryantBlueprint
