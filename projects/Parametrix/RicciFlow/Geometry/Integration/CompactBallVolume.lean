/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.NormalBallVolumeUniform
import RicciFlow.Geometry.Metric.Family.FiniteNormalAtlas
import RicciFlow.Geometry.Metric.ModelChange
import RicciFlow.Topology.FiberBundle.Hausdorff
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Uniform polynomial upper volume growth for a compact smooth metric -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Bundle Manifold ChartedSpace
open scoped ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Metric
namespace RicciFlow.Geometry.Integration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem exists_ball_bound_innerProduct
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    ∃ C ≥ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤
        ENNReal.ofReal (C * r ^ Module.finrank ℝ E) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  let b := stdOrthonormalBasis ℝ E
  let G : ℝ → SmoothRiemannianMetric I M := fun _ => g
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (G p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ univ) :=
    (g.contMDiff.comp contMDiff_snd).contMDiffOn
  obtain ⟨s, K, L, T, _, _, _, hKL, hcover, hT⟩ := exists_finite_normal_atlas b G
    isOpen_univ hg (a := -1) (c := 1) (fun _ _ => mem_univ _) (r₀ := 1) zero_lt_one
  let D (i : {i // i ∈ s}) := (extChartAt I (L i).center).symm '' (L i).carrier
  have hD (i : {i // i ∈ s}) : IsCompact (D i) :=
    (L i).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (L i).center).mono (L i).subset_target)
  have hpT (i : {i // i ∈ s}) : ({0} : Set ℝ) ×ˢ D i ⊆ (T i).base := by
    intro p hp
    apply (hT i).1
    refine ⟨?_, hp.2⟩
    rw [show p.1 = 0 from hp.1]
    norm_num
  let V := (riemannianVolumeMeasure (I := I) (M := M) g univ).toReal
  have hex (i : {i // i ∈ s}) : ∃ B ≥ 0, ∀ p ∈ D i, ∀ r : ℝ, 0 < r →
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤
        ENNReal.ofReal (B * r ^ Module.finrank ℝ E) := by
    obtain ⟨B, hB, hb⟩ :=
      DifferentialGeometry.Integral.Measure.NormalChartTube.exists_uniform_ball_volume_bound
      (T i)
      (isCompact_singleton.prod (hD i)) (hpT i)
      (V := V) ENNReal.toReal_nonneg (fun _ _ => le_rfl)
    exact ⟨B, hB, fun p hp r hr => hb (0, p) ⟨rfl, hp⟩ r hr⟩
  choose B hBn hB using hex
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hBn i), fun p r hr => ?_⟩
  obtain ⟨i, z, hz, hzp⟩ := hcover p
  have hcent : (K i).center = (L i).center := (hKL i).1.trans (hKL i).2.1.symm
  have hpD : p ∈ D i := by
    refine ⟨z, interior_subset ((hKL i).2.2 (interior_subset hz)), ?_⟩
    simpa only [hcent] using hzp
  exact (hB i p hpD r hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hBn j) (Finset.mem_univ i)) (pow_nonneg hr.le _)))

/-- Every compact smooth metric has one polynomial upper ball-volume bound,
uniform over all centers and all positive radii. The original model may have
any finite-dimensional norm; disconnected and empty manifolds are included. -/
theorem exists_uniform_ball_volume_upper_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    ∃ C ≥ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤
        ENNReal.ofReal (C * r ^ Module.finrank ℝ E) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  obtain ⟨C, hC, hbound⟩ := exists_ball_bound_innerProduct (modelChangeMetric e g)
  refine ⟨C, hC, fun p r hr => ?_⟩
  simpa only [modelChangeMetric_volume, riemannianBallOf, modelChangeMetric_edist,
    ← hdim] using hbound p r hr

end RicciFlow.Geometry.Integration
