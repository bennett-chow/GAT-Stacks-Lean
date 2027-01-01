/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixPointwise
import RicciFlow.Geometry.Metric.Family.CompactNormalRescalingLimit

/-!
# Compact-base Gaussian rescaling of the actual normal parametrix

The terminal time and pole vary together in one retained normal tube. The finite
atlas corollary uses its actual compact cores and the very same frames for the
parametrix and source-volume factors. No heat-kernel or entropy limit is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace Uniformity
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
private theorem compact_amplitude_limit
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (hJ : IsOpen J) {α : M}
    (T : NormalChartTube b g J α) (N : ℕ) {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCbase : C ⊆ T.base) (R : ℝ) :
    TendstoUniformlyOn
      (fun τ (z : (ℝ × M) × E) =>
        normalParametrixAmplitude g d.coefficients d.domain d.radius N (z.1.1 - τ)
          (z.1.1, expMap (g z.1.1) z.1.2
            (orthonormalFrameVector b (coordinateMetricFrame g α) z.1
              (Real.sqrt τ • z.2)), z.1.2))
      (fun _ => (1 : ℝ)) (𝓝 (0 : ℝ)) (C ×ˢ Metric.closedBall 0 R) := by
  have hA := (contMDiffOn_normalParametrixAmplitude g d.coefficients d.isOpen_domain
    d.base d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j)
    d.cutoff_zero).continuousOn
  have hAJ : ContinuousOn
      (fun w : ℝ × (ℝ × (M × M)) =>
        normalParametrixAmplitude g d.coefficients d.domain d.radius N w.1 w.2)
      {w | w.2.1 ∈ J} := hA.mono (fun w hw => d.full_base w.2.1 hw w.2.2.1)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (hC.prod (isCompact_closedBall (0 : E) R))).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hp : z.1 ∈ T.base := hCbase hz.1
  have ht : z.1.1 ∈ J := (T.time_subset hp).1
  have hY := T.smooth_map.continuousOn.continuousAt
    (prod_mem_nhds (T.isOpen_base.mem_nhds hp) (Metric.ball_mem_nhds _ T.radius_pos))
  have hv : ContinuousAt (fun w : ℝ × ((ℝ × M) × E) =>
      (w.2.1, Real.sqrt w.1 • w.2.2)) (0, z) :=
    continuousAt_snd.fst.prodMk
      ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).smul continuousAt_snd.snd)
  have hYres := hY.comp_of_eq hv (by simp only [Real.sqrt_zero, zero_smul])
  have hAa := hAJ.continuousAt
    ((hJ.preimage continuous_snd.fst).mem_nhds
      (show (z.1.1, (z.1.1, z.1.2, z.1.2)) ∈ {w : ℝ × (ℝ × (M × M)) |
        w.2.1 ∈ J} from ht))
  have harg : ContinuousAt
      (fun w : ℝ × ((ℝ × M) × E) =>
        (w.2.1.1 - w.1, (w.2.1.1,
          expMap (g w.2.1.1) w.2.1.2
            (orthonormalFrameVector b (coordinateMetricFrame g α) w.2.1
              (Real.sqrt w.1 • w.2.2)), w.2.1.2))) (0, z) :=
    (continuousAt_snd.fst.fst.sub continuousAt_fst).prodMk
      (continuousAt_snd.fst.fst.prodMk (hYres.prodMk continuousAt_snd.fst.snd))
  have hcomp := hAa.comp_of_eq harg (by
    simp only [Real.sqrt_zero, zero_smul, sub_zero, orthonormalFrame_exp_zero])
  have hlimit := hcomp.tendsto.mono_left
    (show (𝓝 (0 : ℝ) ×ˢ 𝓝[C ×ˢ Metric.closedBall 0 R] z) ≤ 𝓝 (0, z) by
      rw [nhds_prod_eq]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  have hdiag := normalParametrixAmplitude_diagonal g d.coefficients d.radius_pos N
    z.1.1 z.1.2 (d.diagonal z.1.1 ht z.1.2).1 (d.diagonal z.1.1 ht z.1.2).2
  apply Uniform.tendsto_nhds_right.mp
  simpa only [Function.comp_def, Real.sqrt_zero, zero_smul, sub_zero,
    orthonormalFrame_exp_zero, hdiag] using hlimit

omit [CompactSpace M] in
/-- The actual normalized finite parametrix converges to the Euclidean Gaussian
uniformly in a compact time-and-pole set and a bounded ball of the same frame. -/
theorem NormalParametrixAtlas.normalized_terminal_gaussian_limit_on_compact_tube
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (hJ : IsOpen J) {α : M}
    (T : NormalChartTube b g J α) (N : ℕ) {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCbase : C ⊆ T.base) (R : ℝ) :
    TendstoUniformlyOn
      (fun τ (z : (ℝ × M) × E) =>
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          normalParametrix g d.coefficients d.domain d.radius N (z.1.1 - τ)
            (z.1.1, expMap (g z.1.1) z.1.2
              (orthonormalFrameVector b (coordinateMetricFrame g α) z.1
                (Real.sqrt τ • z.2)), z.1.2))
      (fun z => Real.exp (-‖z.2‖ ^ 2 / 4))
      (𝓝[>] (0 : ℝ)) (C ×ˢ Metric.closedBall 0 R) := by
  have hA := compact_amplitude_limit b g d hJ T N hC hCbase R
  let B : ℝ := max R 0 + 1
  have hsmall : ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ * B < T.radius := by
    have hcont : Tendsto (fun τ : ℝ => Real.sqrt τ * B) (𝓝 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero, zero_mul] using
        (Real.continuous_sqrt.mul_const B).tendsto 0
    exact (hcont.eventually (gt_mem_nhds T.radius_pos)).filter_mono nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff] at hA ⊢
  intro ε hε
  filter_upwards [(hA ε hε).filter_mono nhdsWithin_le_nhds, hsmall,
    self_mem_nhdsWithin] with τ hAτ hsmallτ hτ z hz
  have hτ0 : 0 < τ := hτ
  have hvR : ‖z.2‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hvB : ‖z.2‖ ≤ B := hvR.trans (by dsimp only [B]; linarith [le_max_left R 0])
  have hv : Real.sqrt τ • z.2 ∈ Metric.ball 0 T.radius := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg τ)]
    exact (mul_le_mul_of_nonneg_left hvB (Real.sqrt_nonneg τ)).trans_lt hsmallτ
  have hdist : (riemannianEDistOf (g z.1.1)
      (expMap (g z.1.1) z.1.2
        (orthonormalFrameVector b (coordinateMetricFrame g α) z.1
          (Real.sqrt τ • z.2))) z.1.2).toReal = Real.sqrt τ * ‖z.2‖ := by
    rw [riemannianEDistOf_comm, T.radial_distance z.1 (hCbase hz.1) _ hv,
      ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg τ)]
  have hphase : -((riemannianEDistOf (g z.1.1)
      (expMap (g z.1.1) z.1.2
        (orthonormalFrameVector b (coordinateMetricFrame g α) z.1
          (Real.sqrt τ • z.2))) z.1.2).toReal ^ 2) / (4 * τ) = -‖z.2‖ ^ 2 / 4 := by
    rw [hdist, mul_pow, Real.sq_sqrt hτ0.le]
    field_simp
  rw [normalParametrix_normalized_eq g d.coefficients d.domain d.radius N z.1.1 hτ0,
    hphase, Real.dist_eq]
  have he : Real.exp (-‖z.2‖ ^ 2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖z.2‖])
  have hA' := hAτ z hz
  rw [Real.dist_eq] at hA'
  rw [← mul_one_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans_lt hA'

/-- Both rescaling limits hold on every actual compact core of the retained
finite atlas, with identical time, pole, vector, frame, and normal-map witnesses. -/
theorem NormalParametrixAtlas.compact_core_rescaling_limits
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (hJ : IsOpen J) (hJ₀ : IsOpen J₀)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    {a c : ℝ} (hacJ : Icc a c ⊆ J) (hacJ₀ : Icc a c ⊆ J₀) (N : ℕ) (R : ℝ)
    (i : {i // i ∈ d.indices}) :
    let C := Icc a c ×ˢ
      ((extChartAt I (d.cores i).center).symm '' (d.cores i).carrier)
    TendstoUniformlyOn
      (fun τ (z : (ℝ × M) × E) =>
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          normalParametrix g d.coefficients d.domain d.radius N (z.1.1 - τ)
            (z.1.1, expMap (g z.1.1) z.1.2
              (orthonormalFrameVector b (coordinateMetricFrame g (d.cores i).center) z.1
                (Real.sqrt τ • z.2)), z.1.2))
      (fun z => Real.exp (-‖z.2‖ ^ 2 / 4))
      (𝓝[>] (0 : ℝ)) (C ×ˢ Metric.closedBall 0 R) ∧
    TendstoUniformlyOn
      (fun τ (z : (ℝ × M) × E) =>
        normalCoordinateDensity b (coordinateMetricFrame g (d.cores i).center) g z.1
          (Real.sqrt τ • z.2) *
        riemannianVolumeDensity (g z.1.1) (g (z.1.1 - τ))
          (expMap (g z.1.1) z.1.2
            (orthonormalFrameVector b (coordinateMetricFrame g (d.cores i).center) z.1
              (Real.sqrt τ • z.2))))
      (fun _ => (1 : ℝ)) (𝓝 (0 : ℝ)) (C ×ˢ Metric.closedBall 0 R) := by
  let C := Icc a c ×ˢ
    ((extChartAt I (d.cores i).center).symm '' (d.cores i).carrier)
  have hC : IsCompact C := isCompact_Icc.prod
    ((d.cores i).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (d.cores i).center).mono (d.cores i).subset_target))
  have hCbase : C ⊆ (d.tubes i).base := by
    rintro ⟨t, x⟩ ⟨ht, v, hv, rfl⟩
    exact d.tube_base i t (hacJ ht) v (d.core_subset i hv)
  exact ⟨d.normalized_terminal_gaussian_limit_on_compact_tube b g hJ (d.tubes i)
      N hC hCbase R,
    (d.tubes i).rescaled_volume_density_tendstoUniformlyOn_of_isCompact hC hCbase
      hJ₀ hg (fun z hz => ⟨hacJ₀ hz.1, mem_univ _⟩) R⟩

end HeatParametrix
