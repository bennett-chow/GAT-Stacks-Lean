/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalCoordinateBalls
import RicciFlow.Analysis.Manifold.ChartJetObservation

/-!
# Actual normal-coordinate tubes over preferred-chart cores

The data retain the actual coordinate metric frame, exponential map and Gram
density. The constructor uses a compact time collar and an actual compact chart
core. A smaller open time interval is retained without a pointwise choice of
normal maps or a new smoothness assumption on the inverse.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Retained actual normal geometry in the canonical metric coordinate frame.
These are geometric producer laws, with no operator bound among the fields. -/
structure NormalChartTube
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (α : M) where
  /-- The retained open time-and-pole base. -/
  base : Set (ℝ × M)
  isOpen_base : IsOpen base
  time_subset : base ⊆ J ×ˢ univ
  /-- The common Euclidean normal-coordinate radius over the entire base. -/
  radius : ℝ
  radius_pos : 0 < radius
  smooth_map : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
    (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2
      (orthonormalFrameVector b (coordinateMetricFrame g α) q.1 q.2))
    (base ×ˢ Metric.ball 0 radius)
  smooth_density : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
    (fun q : (ℝ × M) × E => normalCoordinateDensity b (coordinateMetricFrame g α) g q.1 q.2)
    (base ×ˢ Metric.ball 0 radius)
  density_pos : ∀ p ∈ base, ∀ v ∈ Metric.ball 0 radius,
    0 < normalCoordinateDensity b (coordinateMetricFrame g α) g p v
  density_zero : ∀ p ∈ base, normalCoordinateDensity b (coordinateMetricFrame g α) g p 0 = 1
  slice : ∀ p ∈ base, ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    Ψ.source = Metric.ball 0 radius ∧ Ψ.target = riemannianBallOf (g p.1) p.2 radius ∧
    Ψ.toFun = (fun v => expMap (g p.1) p.2
      (orthonormalFrameVector b (coordinateMetricFrame g α) p v))
  image_chart : ∀ p ∈ base, ∀ v ∈ Metric.ball 0 radius,
    expMap (g p.1) p.2 (orthonormalFrameVector b (coordinateMetricFrame g α) p v) ∈
      (extChartAt I α).source
  radial_distance : ∀ p ∈ base, ∀ v ∈ Metric.ball 0 radius,
    riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b (coordinateMetricFrame g α) p v)) =
        ENNReal.ofReal ‖v‖

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

/-- Construct one genuine normal tube over the whole compact output core and
an open time collar, with the actual normal image remaining in its chart. -/
theorem exists_normalChartTube_of_compact_core
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hcomplete : ∀ t ∈ J₀, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (K : ChartedSpace.CompactPreferredChartCore I M) {a c : ℝ} (hac : Icc a c ⊆ J₀) :
    ∃ T : NormalChartTube b g (Ioo a c) K.center,
      Ioo a c ×ˢ ((extChartAt I K.center).symm '' K.carrier) ⊆ T.base := by
  let κ := extChartAt I K.center
  let e := coordinateMetricFrame g K.center
  have hK : IsCompact (κ.symm '' K.carrier) :=
    K.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm K.center).mono K.subset_target)
  have hsource : κ.symm '' K.carrier ⊆ (chartAt H K.center).source := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← extChartAt_source (I := I) K.center]
    exact κ.map_target (K.subset_target hx)
  obtain ⟨he, horth⟩ := contMDiffOn_coordinateMetricFrame g K.center hJ₀ hg
  obtain ⟨V, hV, hCV, hVA, r, hr, hY, hDens, hpos, hdiag, hslice, himage, _, hImage⟩ :=
    exists_uniform_normal_density_of_frame_with_image_subset b g hJ₀ hcomplete hg
      (hJ₀.prod (chartAt H K.center).open_source) (fun _ hp => ⟨hp.1, mem_univ _⟩)
      e he horth (C := Icc a c ×ˢ (κ.symm '' K.carrier)) (isCompact_Icc.prod hK)
      (fun _ hp => ⟨hac hp.1, hsource hp.2⟩) (chartAt H K.center).open_source
      (fun _ hp => hsource hp.2)
  let W := V ∩ (Ioo a c ×ˢ (univ : Set M))
  have hd : ∀ p ∈ V, ∀ v ∈ Metric.ball (0 : E) r, riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖ := by
    intro p hp v hv
    obtain ⟨Ψ, hsrc, _, hmap⟩ := hslice p hp
    have hinj : InjOn (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v))
        (Metric.ball 0 r) := by
      have h := Ψ.toPartialEquiv.injOn
      change InjOn Ψ.toFun Ψ.source at h
      rwa [hsrc, hmap] at h
    exact normalCoordinate_riemannianEDistOf_eq b e g p (horth p (hVA hp))
      (hcomplete p.1 (hVA hp).1) hinj hv
  refine ⟨{ base := W
            isOpen_base := hV.inter (isOpen_Ioo.prod isOpen_univ)
            time_subset := inter_subset_right
            radius := r
            radius_pos := hr
            smooth_map := hY.mono (prod_mono inter_subset_left Subset.rfl)
            smooth_density := hDens.mono (prod_mono inter_subset_left Subset.rfl)
            density_pos := fun p hp => hpos p hp.1
            density_zero := fun p hp => hdiag p hp.1
            slice := fun p hp => hslice p hp.1
            image_chart := ?_
            radial_distance := fun p hp => hd p hp.1 }, ?_⟩
  · intro p hp v hv
    rw [extChartAt_source (I := I) K.center]
    exact hImage p hp.1 ((himage p hp.1) ▸ mem_image_of_mem _ hv)
  · intro p hp
    exact ⟨hCV ⟨Ioo_subset_Icc_self hp.1, hp.2⟩, hp.1, mem_univ _⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential
