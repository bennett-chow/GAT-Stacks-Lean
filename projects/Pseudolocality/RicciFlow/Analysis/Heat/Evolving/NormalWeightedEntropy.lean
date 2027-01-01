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

The original density limit, actual normal Gram Jacobian and actual evolving
volume give the local entropy integral. The moving weights keep exactly their
original measurability, eventual boundedness and joint limit at the pole.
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
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact actual weighted entropy integral on every fixed rescaled normal
ball tends to the truncated Gaussian entropy moment times the pole weight. -/
theorem normalBall_weighted_terminal_entropy_tendsto
    {basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (N : NormalChartTube basis g J α) {T : ℝ} {p : M} (hp : (T, p) ∈ N.base)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (hTJ : T ∈ J₀) {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hd : ClosedDensityControl g K a b)
    (hT : T ∈ Ioc a b) (w : ℝ → M → ℝ) (w₀ : ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ))
    (hb : ∃ C ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ C)
    (hl : Tendsto (Function.uncurry w)
      (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀))
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun τ => ∫ y in riemannianClosedBallOf (g T) p (A * Real.sqrt τ),
      terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y * w τ y
        ∂sliceVolume g (T - τ)) (𝓝[Ioc (0 : ℝ) (T - a)] 0)
      (𝓝 ((∫ v : E in Metric.closedBall 0 A,
        (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) * w₀)) := by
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
  have hframe (v : E) : (g T).inner p (frame v) (frame v) = ‖v‖ ^ 2 := by
    rw [N.frame_inner hp hJ₀ hg hTJ, real_inner_self_eq_norm_sq]
  have hsmul (r : ℝ) (v : E) : frame (r • v) = r • frame v := by
    simp only [frame, orthonormalFrameVector, inner_smul_right, Finset.smul_sum, smul_smul]
  have hZ : TendstoUniformlyOn Z G L (Metric.closedBall 0 A) := by
    have h := (hd T hT p).2 A hA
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
  have hfi := hK.eventually_integrable_terminal_entropy_mul hT p w hw hb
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
        ∂sliceVolume g (T - τ)) =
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
