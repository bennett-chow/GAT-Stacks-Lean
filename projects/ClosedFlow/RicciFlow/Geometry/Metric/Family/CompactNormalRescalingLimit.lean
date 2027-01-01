/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalRescalingLimit
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Uniform normal-volume rescaling on compact time-and-pole sets

Both metric times, the pole, and the actual retained frame may vary. The volume
ratio is the earlier-source volume divided by the terminal volume. Compactness
upgrades joint continuity, not an assumed uniform version of a pointwise limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace Uniformity
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

namespace DifferentialGeometry.Integral.Measure

/-- The actual volume ratio is jointly continuous in both metric times and the
spatial point. Neither time is held fixed in the conclusion. -/
theorem riemannianVolumeDensity_two_time_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀) :
    ContinuousOn (fun z : (ℝ × ℝ) × M =>
      riemannianVolumeDensity (g z.1.1) (g z.1.2) z.2)
      ((J₀ ×ˢ J₀) ×ˢ univ) := by
  have hρ := riemannianVolumeDensity_family_continuousOn (g 0) g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J₀ hg.contMDiffOn α i j).continuousOn)
  have hn : ContinuousOn (fun z : (ℝ × ℝ) × M =>
      riemannianVolumeDensity (g 0) (g z.1.2) z.2) ((J₀ ×ˢ J₀) ×ˢ univ) := hρ.comp
    (continuous_fst.snd.prodMk continuous_snd).continuousOn
    (fun z hz => ⟨hz.1.2, hz.2⟩)
  have hd : ContinuousOn (fun z : (ℝ × ℝ) × M =>
      riemannianVolumeDensity (g 0) (g z.1.1) z.2) ((J₀ ×ˢ J₀) ×ˢ univ) := hρ.comp
    (continuous_fst.fst.prodMk continuous_snd).continuousOn
    (fun z hz => ⟨hz.1.1, hz.2⟩)
  have hdiv := hn.div hd (fun z _ =>
    ne_of_gt (riemannianVolumeDensity_pos (g 0) (g z.1.1) z.2))
  apply hdiv.congr
  intro z _
  apply (eq_div_iff (ne_of_gt
    (riemannianVolumeDensity_pos (g 0) (g z.1.1) z.2))).2
  rw [mul_comm]
  exact riemannianVolumeDensity_mul (g 0) (g z.1.1) (g z.1.2) z.2

end DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

/-- Joint continuity of the unscaled actual normal Gram density times the
source-to-terminal volume ratio on its genuine tube and time domain. -/
theorem NormalChartTube.volume_density_continuousOn
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (T : NormalChartTube b g J α)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀) :
    ContinuousOn (fun z : ℝ × ((ℝ × M) × E) =>
      normalCoordinateDensity b (coordinateMetricFrame g α) g z.2.1 z.2.2 *
        riemannianVolumeDensity (g z.2.1.1) (g (z.2.1.1 - z.1))
          (expMap (g z.2.1.1) z.2.1.2
            (orthonormalFrameVector b (coordinateMetricFrame g α) z.2.1 z.2.2)))
      {z | z.2.1 ∈ T.base ∧ z.2.2 ∈ Metric.ball 0 T.radius ∧
        z.2.1.1 ∈ J₀ ∧ z.2.1.1 - z.1 ∈ J₀} := by
  let U : Set (ℝ × ((ℝ × M) × E)) :=
    {z | z.2.1 ∈ T.base ∧ z.2.2 ∈ Metric.ball 0 T.radius ∧
      z.2.1.1 ∈ J₀ ∧ z.2.1.1 - z.1 ∈ J₀}
  have hY := T.smooth_map.continuousOn.comp
    (continuous_snd.continuousOn : ContinuousOn (fun z : ℝ × ((ℝ × M) × E) => z.2) U)
    (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hD := T.smooth_density.continuousOn.comp
    (continuous_snd.continuousOn : ContinuousOn (fun z : ℝ × ((ℝ × M) × E) => z.2) U)
    (fun z hz => ⟨hz.1, hz.2.1⟩)
  have harg := ((continuous_snd.fst.fst.continuousOn).prodMk
    (continuous_snd.fst.fst.sub continuous_fst).continuousOn).prodMk hY
  exact hD.mul ((riemannianVolumeDensity_two_time_continuousOn g hg).comp harg
    (fun z hz => ⟨⟨hz.2.2.1, hz.2.2.2⟩, mem_univ _⟩))

/-- The same actual Gram and earlier-volume factors tend uniformly to one over
a compact set of time-and-pole pairs and every bounded Euclidean vector ball. -/
theorem NormalChartTube.rescaled_volume_density_tendstoUniformlyOn_of_isCompact
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {C : Set (ℝ × M)} (hC : IsCompact C)
    (hCbase : C ⊆ T.base) (hJ₀ : IsOpen J₀)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (hCJ₀ : C ⊆ J₀ ×ˢ univ) (R : ℝ) :
    TendstoUniformlyOn
      (fun τ (z : (ℝ × M) × E) =>
        normalCoordinateDensity b (coordinateMetricFrame g α) g z.1
          (Real.sqrt τ • z.2) *
        riemannianVolumeDensity (g z.1.1) (g (z.1.1 - τ))
          (expMap (g z.1.1) z.1.2
            (orthonormalFrameVector b (coordinateMetricFrame g α) z.1
              (Real.sqrt τ • z.2))))
      (fun _ => (1 : ℝ)) (𝓝 (0 : ℝ)) (C ×ˢ Metric.closedBall 0 R) := by
  let U : Set (ℝ × ((ℝ × M) × E)) :=
    {z | z.2.1 ∈ T.base ∧ z.2.2 ∈ Metric.ball 0 T.radius ∧
      z.2.1.1 ∈ J₀ ∧ z.2.1.1 - z.1 ∈ J₀}
  have hU : IsOpen U :=
    (T.isOpen_base.preimage continuous_snd.fst).inter
      ((Metric.isOpen_ball.preimage continuous_snd.snd).inter
        ((hJ₀.preimage continuous_snd.fst.fst).inter
          (hJ₀.preimage (continuous_snd.fst.fst.sub continuous_fst))))
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (hC.prod (isCompact_closedBall (0 : E) R))).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have h0 : ((0, (z.1, 0)) : ℝ × ((ℝ × M) × E)) ∈ U := by
    exact ⟨hCbase hz.1, Metric.mem_ball_self T.radius_pos,
      (hCJ₀ hz.1).1, by simpa only [sub_zero] using (hCJ₀ hz.1).1⟩
  have hF := (T.volume_density_continuousOn hg).continuousAt (hU.mem_nhds h0)
  have harg : ContinuousAt (fun w : ℝ × ((ℝ × M) × E) =>
      (w.1, (w.2.1, Real.sqrt w.1 • w.2.2))) (0, z) :=
    continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
      ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).smul continuousAt_snd.snd))
  have hcomp := hF.comp_of_eq harg (by simp only [Real.sqrt_zero, zero_smul])
  have ht : Tendsto
      (fun w : ℝ × ((ℝ × M) × E) =>
        normalCoordinateDensity b (coordinateMetricFrame g α) g w.2.1
          (Real.sqrt w.1 • w.2.2) *
        riemannianVolumeDensity (g w.2.1.1) (g (w.2.1.1 - w.1))
          (expMap (g w.2.1.1) w.2.1.2
            (orthonormalFrameVector b (coordinateMetricFrame g α) w.2.1
              (Real.sqrt w.1 • w.2.2))))
      (𝓝 (0 : ℝ) ×ˢ 𝓝[C ×ˢ Metric.closedBall 0 R] z) (𝓝 1) := by
    have h := hcomp.tendsto.mono_left
      (show (𝓝 (0 : ℝ) ×ˢ 𝓝[C ×ˢ Metric.closedBall 0 R] z) ≤ 𝓝 (0, z) by
        rw [nhds_prod_eq]
        exact Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    simpa only [Function.comp_def, Real.sqrt_zero, zero_smul, sub_zero,
      T.density_zero z.1 (hCbase hz.1), riemannianVolumeDensity_self, mul_one] using h
  exact Uniform.tendsto_nhds_right.mp ht

end DifferentialGeometry.Geometry.Riemannian.Exponential
