/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasUniformVolumeGrowth
import RicciFlow.Analysis.Heat.Evolving.KernelModelTransport
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# Actual slice-volume bounds from the original local metric hypothesis

The smooth extension supplies actual normal charts while agreeing with the
original metric on the whole closed slab. All bounds transfer to the original
slice volumes and original terminal-metric balls.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry HeatParametrix DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
section InnerProduct
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform total volume and polynomial growth in the original terminal-metric
balls, over the entire original slab. No kernel or curvature bound is assumed. -/
theorem MetricFamilyLocallySmoothOn.exists_uniform_terminal_volume_bounds_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) :
    ∃ C ≥ 0, ∃ V ≥ 0, (∀ s ∈ Icc a b, (sliceVolume g s univ).toReal ≤ V) ∧
      ∀ s ∈ Icc a b, ∀ T ∈ Icc a b, ∀ p : M, ∀ r : ℝ, 0 < r →
        sliceVolume g s (riemannianBallOf (g T) p r) ≤
          ENNReal.ofReal (C * r ^ Module.finrank ℝ E) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, hG, he⟩ :=
    exists_contMDiffOn_metric_family_extension a b hab g hg
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ E) G isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const hcollar
  have hGloc : MetricFamilyLocallySmoothOn G a b := by
    intro q hq
    have hq' : q ∈ Ioo (a - ε) (b + ε) ×ˢ univ :=
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
    exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hq',
      fun z => (G z.1).inner z.2, hG, fun _ _ _ => rfl⟩
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro T hT
    exact ⟨by linarith [hT.1], by linarith [hT.2]⟩
  obtain ⟨C, hC, V, hV, hv, hb⟩ := d.exists_uniform_terminal_volume_bounds hGloc hKJ
  refine ⟨C, hC, V, hV, ?_, ?_⟩
  · intro s hs
    simpa only [sliceVolume, he s hs] using hv s hs
  · intro s hs T hT p r hr
    simpa only [sliceVolume, he s hs, he T hT] using hb s hs T hT p r hr

end InnerProduct

section Normed
open RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform polynomial ball growth in the original normed model, for every
slice time, terminal metric, pole and radius on the same coefficient slab. -/
theorem MetricFamilyLocallySmoothOn.exists_uniform_terminal_volume_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b) :
    ∃ C ≥ 0, ∃ V ≥ 0, (∀ s ∈ Icc a b, (sliceVolume g s univ).toReal ≤ V) ∧
      ∀ s ∈ Icc a b, ∀ T ∈ Icc a b, ∀ p : M, ∀ r : ℝ, 0 < r →
        sliceVolume g s (riemannianBallOf (g T) p r) ≤
          ENNReal.ofReal (C * r ^ Module.finrank ℝ E) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
  obtain ⟨C, hC, V, hV, hvol, hball⟩ :=
    hG.exists_uniform_terminal_volume_bounds_innerProduct hab.le
  have heq : (fun r => Diffeomorph.pullbackMetricCross (G r) Φ) = g := by
    funext r
    exact modelChangeMetric_pullback e (g r)
  have hμ (t : ℝ) : sliceVolume G t = sliceVolume g t := by
    have h := sliceVolume_identity_model_pullback Φ (fun _ => rfl) G t
    rw [heq] at h
    exact h.symm
  have hd (t : ℝ) (x y : M) :
      riemannianEDistOf (G t) x y = riemannianEDistOf (g t) x y := by
    have h := riemannianEDistOf_pullbackMetricCross (G t) Φ x y
    change riemannianEDistOf ((fun r => Diffeomorph.pullbackMetricCross (G r) Φ) t) x y =
      riemannianEDistOf (G t) x y at h
    rw [heq] at h
    exact h.symm
  have hballs (t : ℝ) (p : M) (r : ℝ) :
      riemannianBallOf (G t) p r = riemannianBallOf (g t) p r := by
    ext y
    simp only [riemannianBallOf, mem_ofPred_eq, hd]
  refine ⟨C, hC, V, hV, ?_, ?_⟩
  · simpa only [hμ] using hvol
  · simpa only [hμ, hballs, ← hdim] using hball

end Normed
end RicciFlow.Analysis.Heat.Evolving
