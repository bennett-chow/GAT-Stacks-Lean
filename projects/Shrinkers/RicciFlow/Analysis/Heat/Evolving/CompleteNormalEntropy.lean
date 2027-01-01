/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyIntegrability
import RicciFlow.Analysis.Integration.EntropyRescalingLimit
import RicciFlow.Analysis.Integration.GaussianMoment
import RicciFlow.Analysis.Integration.Measure.NormalBallRescaling
import RicciFlow.Geometry.Metric.Family.NormalRescalingLimit

/-!
# The actual weighted terminal entropy limit on a rescaled normal ball

The leading density limit and actual terminal normal Gram Jacobian give the
local entropy integral in a fixed complete reference volume. Compactness of
the entire manifold and a heat-kernel structure are not needed.
-/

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
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A leading Gaussian and actual integrability give the local weighted entropy
limit in a fixed reference metric. This applies to complete kernels without
assuming the compact heat-kernel interface. -/
theorem normalBall_weighted_entropy_of_leading_gaussian
    {basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    (q : SmoothRiemannianMetric I M) {J : Set ℝ} {α : M}
    (N : NormalChartTube basis (fun _ : ℝ => q) J α)
    {T : ℝ} {p : M} (hp : (T, p) ∈ N.base) {a : ℝ} {K : KernelFunction M}
    (hleading : ∀ R > (0 : ℝ), TendstoUniformlyOn
      (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E)
        K p T τ (expMap q p (Real.sqrt τ • v)))
      (fun v => Real.exp (-q.inner p v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | q.inner p v v ≤ R ^ 2})
    (w : ℝ → M → ℝ) (w₀ : ℝ)
    (hb : ∃ C ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ C)
    (hl : Tendsto (Function.uncurry w)
      (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀))
    (hfi : ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0,
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
        terminalDensity K p T τ y * w τ y) (riemannianVolumeMeasure I M q))
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun τ => ∫ y in riemannianClosedBallOf q p (A * Real.sqrt τ),
      terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y * w τ y
        ∂riemannianVolumeMeasure I M q) (𝓝[Ioc (0 : ℝ) (T - a)] 0)
      (𝓝 ((∫ v : E in Metric.closedBall 0 A,
        (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) * w₀)) := by
  let g : ℝ → SmoothRiemannianMetric I M := fun _ => q
  have hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g univ := by
    intro z _
    exact ⟨univ, Filter.univ_mem, fun w => q.inner w.2,
      (q.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ _ _ => rfl⟩
  let L := 𝓝[Ioc (0 : ℝ) (T - a)] 0
  let frame := orthonormalFrameVector basis (coordinateMetricFrame g α) (T, p)
  let Y (τ : ℝ) (v : E) := expMap (g T) p (frame (Real.sqrt τ • v))
  let Z (τ : ℝ) (v : E) := normalizedTerminalDensity (Module.finrank ℝ E) K p T τ (Y τ v)
  let B (τ : ℝ) (v : E) := normalCoordinateDensity basis (coordinateMetricFrame g α)
    g (T, p) (Real.sqrt τ • v) * riemannianVolumeDensity (g T) (g (T - τ)) (Y τ v)
  let W (τ : ℝ) (v : E) := w τ (Y τ v)
  let G (v : E) := Real.exp (-‖v‖ ^ 2 / 4)
  let F (τ : ℝ) (y : M) := terminalPotential (Module.finrank ℝ E) K p T τ y *
    terminalDensity K p T τ y * w τ y
  let c₀ := (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hframe (v : E) : q.inner p (frame v) (frame v) = ‖v‖ ^ 2 := by
    rw [N.frame_inner hp isOpen_univ hg (mem_univ T), real_inner_self_eq_norm_sq]
  have hsmul (r : ℝ) (v : E) : frame (r • v) = r • frame v := by
    simp only [frame, orthonormalFrameVector, inner_smul_right, Finset.smul_sum, smul_smul]
  have hZ : TendstoUniformlyOn Z G L (Metric.closedBall 0 A) := by
    have h := hleading A hA
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with τ hτ v hv
    have hvA : ‖v‖ ≤ A := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    have hv' : frame v ∈ {u | (g T).inner p u u ≤ A ^ 2} := by
      change (g T).inner p (frame v) (frame v) ≤ A ^ 2
      rw [hframe]
      exact sq_le_sq₀ (norm_nonneg _) hA.le |>.mpr hvA
    have hh := hτ (frame v) hv'
    simpa only [g, hframe, Z, G, Y, hsmul] using hh
  have hB : TendstoUniformlyOn B (fun _ => (1 : ℝ)) L (Metric.closedBall 0 A) := by
    have h := N.rescaled_volume_density_tendsto_uniformly hp isOpen_univ hg (mem_univ T) A
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    exact fun ε hε => (h ε hε).filter_mono nhdsWithin_le_nhds
  have hW (v : E) : Tendsto (fun τ => W τ v) L (𝓝 w₀) := by
    have hY : Tendsto (fun τ => Y τ v) L (𝓝 p) :=
      (N.rescaled_map_tendsto hp v).mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun τ : ℝ => (τ, Y τ v)) L
        (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hY
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact ⟨hτ, mem_univ _⟩
    exact hl.comp harg
  obtain ⟨C, _, hC⟩ := hb
  have hWb : ∀ᶠ τ in L, ∀ v ∈ Metric.closedBall (0 : E) A, |W τ v| ≤ C := by
    filter_upwards [hC] with τ hτ v _
    exact hτ (Y τ v)
  have hr : Tendsto (fun τ : ℝ => A * Real.sqrt τ) L (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).const_mul A
    simpa only [Real.sqrt_zero, mul_zero] using h.mono_left nhdsWithin_le_nhds
  have hcap : ∀ᶠ τ in L, A * Real.sqrt τ < N.radius := hr.eventually_lt_const N.radius_pos
  have hrep : ∀ᶠ τ in L,
      IntegrableOn (fun v => B τ v * -(Z τ v * Real.log (Z τ v)) * W τ v)
        (Metric.closedBall 0 A) ∧
      (∫ y in riemannianClosedBallOf (g T) p (A * Real.sqrt τ), F τ y
        ∂riemannianVolumeMeasure I M q) =
          c₀ * ∫ v in Metric.closedBall (0 : E) A,
            B τ v * -(Z τ v * Real.log (Z τ v)) * W τ v := by
    filter_upwards [self_mem_nhdsWithin, hcap, hfi] with τ hτ hrad hF
    have h := DifferentialGeometry.Integral.Measure.NormalChartTube.rescaled_closedBall_integral
      N hp (T - τ) hτ.1 hA.le hrad (F τ) hF.integrableOn
    have he (v : E) :
        normalCoordinateDensity basis (coordinateMetricFrame g α) g (T, p) (Real.sqrt τ • v) *
          riemannianVolumeDensity (g T) (g (T - τ)) (Y τ v) *
            ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) * F τ (Y τ v)) =
          B τ v * -(Z τ v * Real.log (Z τ v)) * W τ v := by
      dsimp only [F, B, Z, W]
      rw [terminalPotential_eq_neg_log_normalized _ K p T hτ.1]
      unfold normalizedTerminalDensity
      ring
    refine ⟨h.1.congr (Eventually.of_forall he), h.2.trans ?_⟩
    congr 1
    exact integral_congr_ae (Eventually.of_forall he)
  have hi := RicciFlow.Analysis.Integration.tendsto_setIntegral_entropy_of_uniform
    volume measurableSet_closedBall (isCompact_closedBall (0 : E) A).measure_lt_top.ne
    Z B W G hZ (fun v _ => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])) hB (fun v _ => hW v)
    hWb (hrep.mono (fun _ h => h.1.aestronglyMeasurable))
  have hG (v : E) : -(G v * Real.log (G v)) = ‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4) := by
    dsimp only [G]
    rw [Real.log_exp]
    ring
  have hvalue : c₀ * (∫ v in Metric.closedBall (0 : E) A, -(G v * Real.log (G v)) * w₀) =
      (∫ v in Metric.closedBall (0 : E) A, c₀ *
        (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) * w₀ := by
    simp_rw [hG]
    rw [integral_mul_const, integral_const_mul, mul_assoc]
  have hlim := hi.const_mul c₀
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [hrep] with τ hτ
  exact hτ.2.symm

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
