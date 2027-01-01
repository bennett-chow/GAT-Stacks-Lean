/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardMetricJetsOnPhysicalCores
import RicciFlow.VolumeDichotomy.ClosedRegularSliceProjectedInverseJets
import RicciFlow.VolumeDichotomy.ClosedRegularSliceForwardFromPhysicalCores

/-! # A smooth forward inverse on a common neighborhood in the adapted gauge -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology Manifold
namespace RicciFlow.VolumeDichotomy

/-- Every point of an adapted chart has a fixed relatively compact neighborhood on
which the late physical coordinate maps have smooth inverses converging in all jets.
The image stays inside a fixed compact part of the prescribed chart. -/
theorem closedForward_coordinate_inverses_on_fixed_neighborhood
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} (hZ : IsOpen Z) (π : ℕ → E → E) (sπ : ∀ i, ContDiffOn ℝ ∞ (π i) Z)
    (jets : MapCInfConvergenceOnCompacts Z π id) {p : E} (hp : p ∈ Z) :
    ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ U ⊆ Z ∧ IsCompact (closure U) ∧
      IsCompact (closure V) ∧ closure V ⊆ Z ∧ ∃ Φ : ℕ → E → E,
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (Φ i) U ∧ MapsTo (Φ i) U V ∧
        (∀ x ∈ U, π i (Φ i x) = x) ∧ ∀ x ∈ V, π i x ∈ U → Φ i (π i x) = x) ∧
      MapCInfConvergenceOnCompacts U Φ id := by
  classical
  let := FiniteDimensional.proper ℝ E
  let := FiniteDimensional.complete ℝ E
  obtain ⟨T,near,inj⟩ := jets.eventually_injOn_nhds hZ
    (.of_forall fun i => (sπ i).differentiableOn (by simp)) hp
  obtain ⟨K,cK,inside,sub⟩ := exists_compact_between (isCompact_singleton (x := p))
    (hZ.inter isOpen_interior) (singleton_subset_iff.mpr ⟨hp,mem_interior_iff_mem_nhds.mpr near⟩)
  let V := interior K
  have cv : IsCompact (closure V) := cK.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset cK.isClosed)
  have kZ : K ⊆ Z := sub.trans inter_subset_left
  have vK : closure V ⊆ K := closure_minimal interior_subset cK.isClosed
  have iso := jets.eventually_isLocalDiffeomorphOn hZ cK kZ (.of_forall sπ)
  have localMap : ∀ᶠ i in atTop, ∃ d : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      d.source = V ∧ d.target = π i '' V ∧ (d : E → E) = π i := by
    filter_upwards [iso,inj] with i loc one
    exact DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn isOpen_interior
      (fun z => loc ⟨z,interior_subset z.2⟩)
      (one.mono (interior_subset.trans (sub.trans (inter_subset_right.trans interior_subset))))
  have uniform : TendstoUniformlyOn π id atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨o,late⟩ := jets K cK kZ 0 (ε/2) (half_pos he)
    filter_upwards [eventually_ge_atTop o] with i hi z hz
    have bound := late i hi 0 le_rfl z hz
    rw [mapDerivNorm,norm_iteratedFDeriv_zero] at bound
    simpa only [dist_comm (id z),dist_eq_norm] using bound.trans_lt (half_lt_self he)
  have top := localMap.mono fun i ⟨d,_,tgt,_⟩ =>
    And.intro ((sπ i).continuousOn.mono kZ) (tgt ▸ d.open_target)
  obtain ⟨W,op,center,cover⟩ := closedChart_fixed_neighborhood_in_late_images id
    _root_.Topology.IsEmbedding.id K cK id continuousOn_id Function.injective_id.injOn π
    uniform top (singleton_subset_iff.mp inside)
  obtain ⟨H,cH,cen,hsub⟩ := exists_compact_between (isCompact_singleton (x := p))
    (op.inter hZ) (singleton_subset_iff.mpr ⟨center,hp⟩)
  let U := interior H
  have uH : closure U ⊆ H := closure_minimal interior_subset cH.isClosed
  have UZ : U ⊆ Z := interior_subset.trans (hsub.trans inter_subset_right)
  have good : ∀ᶠ i in atTop, ∃ f : E → E, ContDiffOn ℝ ∞ f U ∧ MapsTo f U V ∧
      (∀ x ∈ U, π i (f x) = x) ∧ ∀ x ∈ V, π i x ∈ U → f (π i x) = x := by
    filter_upwards [localMap,cover] with i ⟨d,src,tgt,eq⟩ land
    have inTarget : U ⊆ d.target := by
      rw [tgt]
      exact interior_subset.trans (hsub.trans (inter_subset_left.trans land))
    refine ⟨d.symm,d.contMDiffOn_invFun.contDiffOn.mono inTarget,?_,?_,?_⟩
    · exact fun _ hx => src ▸ d.map_target (inTarget hx)
    · intro x hx
      rw [← eq]
      exact d.right_inv (inTarget hx)
    · intro x hx _
      rw [← eq]
      exact d.left_inv (src.symm ▸ hx)
  let Φ i := if hi : ∃ f : E → E, ContDiffOn ℝ ∞ f U ∧ MapsTo f U V ∧
      (∀ x ∈ U, π i (f x) = x) ∧ ∀ x ∈ V, π i x ∈ U → f (π i x) = x then hi.choose else id
  have chosen := good.mono fun i hi => show ContDiffOn ℝ ∞ (Φ i) U ∧ MapsTo (Φ i) U V ∧
      (∀ x ∈ U, π i (Φ i x) = x) ∧ ∀ x ∈ V, π i x ∈ U → Φ i (π i x) = x from by
        simpa only [Φ,dite_eq_left hi] using hi.choose_spec
  have cu := cH.of_isClosed_subset isClosed_closure uH
  exact ⟨U,V,isOpen_interior,isOpen_interior,singleton_subset_iff.mp cen,UZ,cu,cv,vK.trans kZ,
    Φ,chosen,closedRegularSlice_forward_inverse_jets_of_retraction isOpen_interior isOpen_interior
      hZ cu cv (vK.trans kZ) π Φ sπ jets (chosen.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)⟩

end RicciFlow.VolumeDichotomy
