/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparisonAcrossCharts

/-! # A regular-slice comparison on an open subset of its ambient slice -/
noncomputable section
open Set Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- View a comparison on an open part of a native slice as a comparison on the ambient
slice. The physical embeddings, subsequence and compact masses are transported by inclusion. -/
theorem RegularSliceComparison.exists_on_ambient_open
    {d : ℕ} {D E N : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
    [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) D) (V : Opens D) (x : V)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (ν : ℕ → @Measure N (borel N)) (mass : Set D → ℝ)
    {m : Set V → ℝ} (mass_eq : ∀ C, m C = mass (Subtype.val '' C))
    (c : RegularSliceComparison (g.restrictOpen V) x G ν m) :
    ∃ c' : RegularSliceComparison g x.val G ν mass, c'.seq = c.seq ∧
      (c'.domain : Set D) = (Subtype.val : V → D) '' (c.domain : Set V) := by
  let U : Opens D := ⟨(Subtype.val : V → D) '' (c.domain : Set V),
    V.isOpen.isOpenMap_subtype_val _ c.domain.isOpen⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 d) U.isOpen)
  have sub : (U : Set D) ⊆ V := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  let j (y : U) : V := ⟨y.val,sub y.property⟩
  have toC (y : U) : j y ∈ c.domain := by
    obtain ⟨v,hv,eq⟩ := y.property
    exact (show v = j y from Subtype.ext eq) ▸ hv
  let e (y : U) : c.domain := ⟨j y,toC y⟩
  have dj : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ j := fun z =>
    isLocalDiffeomorphAt_subtypeCodRestrict (fun y : U => sub y.property)
      (isLocalDiffeomorph_subtype_val U z)
  have de : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ e := fun z =>
    isLocalDiffeomorphAt_subtypeCodRestrict toC (dj z)
  have ie : Injective e := fun _ _ eq => Subtype.ext (congrArg (fun y : c.domain => y.val.val) eq)
  have met : localPullMetric ((g.restrictOpen V).restrictOpen c.domain) e de =
      g.restrictOpen U := by
    calc
      _ = localPullMetric (g.restrictOpen V) j dj := by
        rw [← localPullMetric_subtype_val (g.restrictOpen V) c.domain,
          localPullMetric_comp _ _ _ _ _ dj]
        rfl
      _ = localPullMetric (localPullMetric g (Subtype.val : V → D)
          (isLocalDiffeomorph_subtype_val V)) j dj :=
        congrArg (fun k => localPullMetric k j dj) (localPullMetric_subtype_val g V).symm
      _ = _ := (localPullMetric_comp g Subtype.val j (isLocalDiffeomorph_subtype_val V) dj
        (isLocalDiffeomorph_subtype_val U)).trans (localPullMetric_subtype_val g U)
  let embed i := c.embed i ∘ e
  have dEmbed i : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (embed i) :=
    isLocalDiffeomorph_comp (c.localDiffeo i) de
  refine ⟨⟨U,⟨x,c.contains,rfl⟩,c.seq,c.strict,embed,dEmbed,fun i => (c.injective i).comp ie,?_,?_⟩,
    rfl,rfl⟩
  · have conv := regularSlice_metric_convergence_precomp e de ie _ _ c.metric
    simpa only [met,localPullMetric_comp _ _ _ _ _ (dEmbed _)] using conv
  · intro C compact
    have masses := c.compactMass (e '' C) (compact.image de.contMDiff.continuous)
    rw [mass_eq] at masses
    simpa only [embed,image_image,Function.comp_def,e,j] using masses

end RicciFlow.VolumeDichotomy
