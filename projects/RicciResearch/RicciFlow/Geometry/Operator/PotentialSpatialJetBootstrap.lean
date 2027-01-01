/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChartJet
import RicciFlow.Analysis.Manifold.FiniteChartCores
import RicciFlow.Analysis.Manifold.ChartJetContinuity
import RicciFlow.Analysis.Manifold.ChartJetParameter
import RicciFlow.Geometry.Operator.ScalarGenerator
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Analysis.Calculus.TimeJet.ClosedJetEvolution
import DifferentialGeometry.Geometry.Operator.Laplacian.ChartAdjoint
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Joint spacetime smoothness from the actual potential equation

Every finite spatial observation is continuous, the spatial slices are
smooth, and the time derivative is the actual metric Laplacian minus
potential. The pinned spatial-jet bootstrap then yields full joint
smoothness on the original closed interval, including both endpoints.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
open ChartedSpace
namespace RicciFlow.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]

/-- A genuine potential heat equation with continuous actual spatial jets
is jointly smooth on the closed time slab. Coefficients need only be smooth
on an open neighborhood of that slab; the equation is used only inside it. -/
theorem contMDiffOn_of_potential_equation_spatial_observations
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (u : ℝ → M → ℝ) (hu : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hc : ∀ m : ℕ, ContinuousOn (finiteChartJetFamily K m (Icc a b) u
      (fun t ht => (hu t ht).of_le (by simp))) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => u r x) (laplacianSubPotential (g t) (Q t) (u t) x) t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ) := by
  classical
  obtain ⟨indices, L, _, _, hLcover⟩ := exists_nested_preferred_chart_cores (I := I) (M := M)
  have hobs (m : ℕ) : Continuous (fun t : Icc a b =>
      finiteChartJetObservation L m (u t.val) ((hu t.val t.property).of_le (by simp))) := by
    apply continuous_finiteChartJetObservation_of_cover L K hcover m
    have hh := (hc m).comp_continuous (f := fun t : Icc a b => t.val)
      continuous_subtype_val (fun t => t.property)
    exact hh.congr (fun t => finiteChartJetFamily_eq K m (Icc a b) u _ t.property
      ((hu t.val t.property).of_le (by simp)))
  have hlocal (i : {i // i ∈ indices}) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => u p.1 ((extChartAt I (L i).center).symm p.2))
      (Icc a b ×ˢ interior (L i).carrier) := by
    let α := (L i).center
    let G := fun t y => u t ((extChartAt I α).symm y)
    have hGs (t : ℝ) (ht : t ∈ Icc a b) :
        ContDiffOn ℝ ∞ (G t) (interior (L i).carrier) :=
      (scalarOnE_contDiffOn α (hu t ht)).mono
        (interior_subset.trans (L i).subset_target)
    have hjets (m : ℕ) : ContinuousOn
        (fun p : ℝ × E => iteratedFDeriv ℝ m (G p.1) p.2)
        (Icc a b ×ˢ interior (L i).carrier) := by
      have hh := continuous_iteratedFDeriv_chart_core_of_observation L m
        (fun t : Icc a b => u t.val)
        (fun t => (hu t.val t.property).of_le (by simp)) (hobs m) i le_rfl
      rw [continuousOn_iff_continuous_domRestrict]
      have hmap : Continuous (fun p : Icc a b ×ˢ interior (L i).carrier =>
          ((⟨p.val.1, p.property.1⟩ : Icc a b),
            (⟨p.val.2, interior_subset p.property.2⟩ : (L i).carrier))) :=
        (continuous_subtype_val.fst.subtype_mk _).prodMk
          (continuous_subtype_val.snd.subtype_mk _)
      exact hh.comp (f := fun p : Icc a b ×ˢ interior (L i).carrier =>
        ((⟨p.val.1, p.property.1⟩ : Icc a b),
          (⟨p.val.2, interior_subset p.property.2⟩ : (L i).carrier))) hmap
    have hΩ : IsOpen ((J ×ˢ (extChartAt I α).target) ×ˢ
        (univ : Set (ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ))))) :=
      (hJ.prod (isOpen_extChartAt_target α)).prod isOpen_univ
    apply (contDiffOn_and_equation_Icc_of_time_dependent_spatial_jets G a b hab
      (interior (L i).carrier) isOpen_interior (chartGeneratorJet g Q α) _ hΩ
      (contDiffOn_chartGeneratorJet g Q hJ hg hQ α)
      (fun p hp => ⟨⟨hKJ hp.1, (L i).subset_target (interior_subset hp.2)⟩, mem_univ _⟩)
      hGs hjets ?_).1
    intro t ht x hx
    rw [chartGeneratorJet_actual g Q α t (hu t (Ioo_subset_Icc_self ht))
      ((L i).subset_target (interior_subset hx))]
    exact hd t ht ((extChartAt I α).symm x)
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  obtain ⟨i, x, hx, hxp⟩ := hLcover p.2
  let α := (L i).center
  let V := (extChartAt I α).source ∩ (extChartAt I α) ⁻¹' interior (L i).carrier
  have hV : IsOpen V := isOpen_extChartAt_preimage' α isOpen_interior
  have hxt : x ∈ (extChartAt I α).target := (L i).subset_target (interior_subset hx)
  have hpV : p.2 ∈ V := by
    rw [← hxp]
    exact ⟨(extChartAt I α).map_target hxt, by
      change extChartAt I α ((extChartAt I α).symm x) ∈ interior (L i).carrier
      rwa [(extChartAt I α).right_inv hxt]⟩
  refine ⟨univ ×ˢ V, isOpen_univ.prod hV, ⟨mem_univ _, hpV⟩, ?_⟩
  let S := Icc a b ×ˢ V
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S :=
    contMDiffOn_fst.prodMk_space (contMDiffOn_extChartAt.comp contMDiffOn_snd
      (fun q hq => by
        change q.2 ∈ (chartAt H α).source
        simpa only [extChartAt_source] using hq.2.1))
  have hh := (hlocal i).contMDiffOn.comp hmap (fun q hq => ⟨hq.1, hq.2.2⟩)
  refine (hh.congr ?_).mono (fun q hq => ⟨hq.1.1, hq.2.2⟩)
  intro q hq
  change u q.1 q.2 = u q.1 ((extChartAt I α).symm (extChartAt I α q.2))
  rw [(extChartAt I α).left_inv hq.2.1]

/-- The same actual spatial-jet bootstrap gives joint smoothness at positive
times for rough initial data, retaining the original terminal endpoint. -/
theorem contMDiffOn_of_potential_equation_positive_spatial_observations
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J)
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (u : ℝ → M → ℝ) (hu : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hc : ∀ m : ℕ, ContinuousOn (finiteChartJetFamily K m (Ioc a b) u
      (fun t ht => (hu t ht).of_le (by simp))) (Ioc a b))
    (hd : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => u r x) (laplacianSubPotential (g t) (Q t) (u t) x) t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioc a b ×ˢ univ) := by
  intro p hp
  let c := (a + p.1) / 2
  have hac : a < c := by dsimp only [c]; linarith [hp.1.1]
  have hcp : c < p.1 := by dsimp only [c]; linarith [hp.1.1]
  have hcb : c < b := hcp.trans_le hp.1.2
  have hsub : Icc c b ⊆ Ioc a b := fun t ht => ⟨hac.trans_le ht.1, ht.2⟩
  have hu' : ∀ t ∈ Icc c b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := fun t ht => hu t (hsub ht)
  have hc' (m : ℕ) : ContinuousOn (finiteChartJetFamily K m (Icc c b) u
      (fun t ht => (hu' t ht).of_le (by simp))) (Icc c b) := by
    apply ((hc m).mono hsub).congr
    intro t ht
    rw [finiteChartJetFamily_eq K m (Icc c b) u _ ht ((hu' t ht).of_le (by simp)),
      finiteChartJetFamily_eq K m (Ioc a b) u _ (hsub ht) ((hu' t ht).of_le (by simp))]
  have hh := contMDiffOn_of_potential_equation_spatial_observations g Q hJ hg hQ hcb
    (fun t ht => hKJ ⟨hac.le.trans ht.1, ht.2⟩) K hcover u hu' hc'
    (fun t ht x => hd t ⟨hac.trans ht.1, ht.2⟩ x)
  apply (hh p ⟨⟨hcp.le, hp.1.2⟩, hp.2⟩).mono_of_mem_nhdsWithin
  have hn : {q : ℝ × M | c < q.1} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hcp
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with q hq hcq
  exact ⟨⟨hcq.le, hq.1.2⟩, hq.2⟩

end RicciFlow.Geometry.Operator
