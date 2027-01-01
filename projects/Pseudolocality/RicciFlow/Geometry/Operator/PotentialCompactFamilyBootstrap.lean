/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChartJetBanach
import RicciFlow.Analysis.Manifold.FiniteChartCores
import RicciFlow.Analysis.Manifold.ChartJetContinuity
import RicciFlow.Analysis.Manifold.ChartJetParameter
import RicciFlow.Geometry.Operator.ScalarGenerator
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Analysis.Calculus.TimeJet.ClosedJetEvolution
import DifferentialGeometry.Geometry.Operator.Laplacian.ChartAdjoint
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Joint spacetime smoothness in a compact continuous-map space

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
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- The actual scalar potential equation for a compact continuously
parameterized family gives genuine joint spacetime smoothness into the
supremum-norm continuous-map space, including the closed time endpoints. -/
theorem contMDiffOn_compact_family_of_potential_equation
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (u : ℝ → M → C(P, ℝ))
    (hu : ∀ t ∈ Icc a b, ∀ p, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => u t x p))
    (hc : ∀ m : ℕ, Continuous (fun w : Icc a b × P => finiteChartJetObservation K m
      (fun x => u w.1.val x w.2) ((hu w.1.val w.1.property w.2).of_le (by simp))))
    (hd : ∀ t ∈ Ioo a b, ∀ x p,
      HasDerivAt (fun r => u r x p)
        (laplacianSubPotential (g t) (Q t) (fun y => u t y p) x) t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, C(P, ℝ)) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ) := by
  classical
  obtain ⟨indices, L, _, _, hLcover⟩ := exists_nested_preferred_chart_cores (I := I) (M := M)
  have hobs (m : ℕ) : Continuous (fun w : Icc a b × P =>
      finiteChartJetObservation L m (fun x => u w.1.val x w.2)
        ((hu w.1.val w.1.property w.2).of_le (by simp))) :=
    continuous_finiteChartJetObservation_of_cover L K hcover m
      (fun w : Icc a b × P => fun x => u w.1.val x w.2)
      (fun w => (hu w.1.val w.1.property w.2).of_le (by simp)) (hc m)
  have hlocal (i : {i // i ∈ indices}) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => u p.1 ((extChartAt I (L i).center).symm p.2))
      (Icc a b ×ˢ interior (L i).carrier) := by
    let α := (L i).center
    let V := interior (L i).carrier
    let G := fun t y => u t ((extChartAt I α).symm y)
    have hjsc (m : ℕ) : ContinuousOn
        (fun q : (ℝ × E) × P => iteratedFDeriv ℝ m (fun x => G q.1.1 x q.2) q.1.2)
        ((Icc a b ×ˢ V) ×ˢ univ) := by
      have hh := continuous_iteratedFDeriv_chart_core_of_observation L m
        (fun w : Icc a b × P => fun x => u w.1.val x w.2)
        (fun w => (hu w.1.val w.1.property w.2).of_le (by simp)) (hobs m) i le_rfl
      rw [continuousOn_iff_continuous_domRestrict]
      let k : ((Icc a b ×ˢ V) ×ˢ (univ : Set P)) → (Icc a b × P) × (L i).carrier :=
        fun q => ((⟨q.val.1.1, q.property.1.1⟩, q.val.2),
          ⟨q.val.1.2, interior_subset q.property.1.2⟩)
      have hk : Continuous k :=
        (((continuous_subtype_val.fst.fst).subtype_mk _).prodMk
          continuous_subtype_val.snd).prodMk ((continuous_subtype_val.fst.snd).subtype_mk _)
      exact hh.comp (f := k) hk
    have hGs (t : ℝ) (ht : t ∈ Icc a b) : ContDiffOn ℝ ∞ (G t) V := by
      apply ContinuousMap.contDiffOn_infty_of_continuous_jets_apply isOpen_interior
      · intro p
        exact (scalarOnE_contDiffOn α (hu t ht p)).mono
          (interior_subset.trans (L i).subset_target)
      · intro m
        exact (hjsc m).comp
          ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
          (fun q hq => ⟨⟨ht, hq.1⟩, hq.2⟩)
    have hjets (m : ℕ) : ContinuousOn
        (fun p : ℝ × E => iteratedFDeriv ℝ m (G p.1) p.2) (Icc a b ×ˢ V) :=
      ContinuousMap.continuousOn_iteratedFDeriv_family isOpen_interior G hGs m (hjsc m)
    have hbase : SpaceJetDiff 0 G (Icc a b) V := fun m => contDiffOn_zero.mpr (hjets m)
    have hj2 : ContinuousOn (fun p : ℝ × E => jet2 (G p.1) p.2) (Icc a b ×ˢ V) := by
      have hh := (continuousMultilinearCurryFin0 ℝ E
        (C(P, ℝ) × (E →L[ℝ] C(P, ℝ)) × (E →L[ℝ] (E →L[ℝ] C(P, ℝ))))).continuous
        |>.comp_continuousOn ((hbase.jet2 isOpen_interior hGs) 0).continuousOn
      exact hh.congr (fun _ _ => rfl)
    let Ω := (J ×ˢ (extChartAt I α).target) ×ˢ
      (univ : Set (C(P, ℝ) × (E →L[ℝ] C(P, ℝ)) × (E →L[ℝ] (E →L[ℝ] C(P, ℝ)))))
    have hΩ : IsOpen Ω := (hJ.prod (isOpen_extChartAt_target α)).prod isOpen_univ
    have hΦ := contDiffOn_chartGeneratorJetBanach (F := C(P, ℝ)) g Q hJ hg hQ α
    have hmap : MapsTo (fun p : ℝ × E => (p, jet2 (G p.1) p.2)) (Icc a b ×ˢ V) Ω :=
      fun p hp => ⟨⟨hKJ hp.1, (L i).subset_target (interior_subset hp.2)⟩, mem_univ _⟩
    let R := fun p : ℝ × E => chartGeneratorJetBanach g Q α (p, jet2 (G p.1) p.2)
    have hRc : ContinuousOn R (Icc a b ×ˢ V) :=
      hΦ.continuousOn.comp (continuousOn_id.prodMk hj2) hmap
    apply (contDiffOn_and_equation_Icc_of_time_dependent_spatial_jets G a b hab V
      isOpen_interior (chartGeneratorJetBanach g Q α) Ω hΩ hΦ hmap hGs hjets ?_).1
    intro t ht x hx
    have hct : ContinuousOn (fun r => R (r, x)) (Icc a b) :=
      hRc.comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr, hx⟩)
    apply ContinuousMap.hasDerivAt_of_hasDerivAt_apply
      (hct.continuousAt (Icc_mem_nhds ht.1 ht.2))
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    intro p
    change HasDerivAt (fun r => G r x p)
      (chartGeneratorJetBanach g Q α ((r, x), jet2 (G r) x) p) r
    rw [chartGeneratorJetBanach_eval g Q α ((hGs r (Ioo_subset_Icc_self hr)).contDiffAt
      (isOpen_interior.mem_nhds hx)) r p]
    rw [chartGeneratorJet_actual g Q α r (hu r (Ioo_subset_Icc_self hr) p)
      ((L i).subset_target (interior_subset hx))]
    exact hd r hr ((extChartAt I α).symm x) p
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

end RicciFlow.Geometry.Operator
