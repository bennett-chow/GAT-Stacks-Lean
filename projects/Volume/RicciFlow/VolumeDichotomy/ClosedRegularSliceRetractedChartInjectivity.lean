/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceProjectedInverseJets
import DifferentialGeometry.Topology.Manifold.OpenCoverLocalDiffeomorph

/-! # Local invertibility after retraction to the actual limiting manifold -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- On one fixed neighborhood of each regular point the retracted physical charts are
injective local diffeomorphisms on the whole tail. The limiting map may be any local
diffeomorphism into the given manifold. -/
theorem closedRegularSlice_eventually_injective_retracted_charts
    {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ G H}
    {U : Set E} {T : Set F} (op : IsOpen U) (tube : IsOpen T)
    (a : ℕ → E → F) (e : E → F) (q : F → M)
    (jets : MapCInfConvergenceOnCompacts U a e) (rows : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (se : ContDiffOn ℝ ∞ e U) (sq : ContMDiffOn 𝓘(ℝ, F) I ∞ q T)
    (p : E) (hp : p ∈ U) (inTube : e p ∈ T)
    (inv : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (q ∘ e) p) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ∀ᶠ i in atTop,
      MapsTo (a i) W T ∧ IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (q ∘ a i) W ∧ InjOn (q ∘ a i) W := by
  let := FiniteDimensional.proper ℝ E
  let d := inv.localInverse
  let V := T ∩ q ⁻¹' d.source
  have ov : IsOpen V := sq.continuousOn.isOpen_inter_preimage tube d.open_source
  let D := (U ∩ e ⁻¹' V) ∩ d.target
  have od : IsOpen D := (se.continuousOn.isOpen_inter_preimage op ov).inter d.open_target
  have pd : p ∈ D := ⟨⟨hp,inTube,inv.localInverse_mem_source⟩,inv.localInverse_mem_target⟩
  obtain ⟨L,cL,inside,sub⟩ := exists_compact_between (isCompact_singleton (x := p)) od
    (singleton_subset_iff.mpr pd)
  have du : D ⊆ U := fun _ hx => hx.1.1
  have cm : ContDiffOn ℝ ∞ (d ∘ q) V :=
    (inv.contMDiffOn_localInverse.comp (sq.mono inter_subset_left)
      (fun _ hx => hx.2 : MapsTo q V d.source)).contDiffOn
  have conv : MapCInfConvergenceOnCompacts D a e :=
    fun K cK hK => jets K cK (hK.trans du)
  obtain ⟨V₀,oV,contains,_,off,maps,_,diffeos,inject⟩ :=
    closedRegularSlice_retracted_inverse_jets_and_local_injectivity od ov
      a e (d ∘ q) conv (fun i => (rows i).mono du) (se.mono du) cm
      (fun _ hx => hx.1.2) (fun _ hx => inv.localInverse_left_inv hx.2) L cL sub
  have interiorPoint : p ∈ interior L := singleton_subset_iff.mp inside
  obtain ⟨B,hB,one⟩ := inject p (interior_subset interiorPoint)
  let W := interior L ∩ interior B
  have inL : W ⊆ L := inter_subset_left.trans interior_subset
  have inU := inL.trans (sub.trans du)
  refine ⟨W,isOpen_interior.inter isOpen_interior,
    ⟨interiorPoint,mem_interior_iff_mem_nhds.mpr hB⟩,inU,?_⟩
  have late : ∀ᶠ i in atTop, MapsTo (a i) V₀ V := by
    rw [← map_add_atTop_eq_nat off, eventually_map]
    exact .of_forall maps
  filter_upwards [late,diffeos,one] with i land df inj
  have target := land.mono_left (inL.trans contains)
  refine ⟨target.mono_right inter_subset_left,?_,?_⟩
  · intro x
    have qa := sq.continuousOn.continuousAt (tube.mem_nhds (target x.2).1)
    have ai := (rows i).continuousOn.continuousAt (op.mem_nhds (inU x.2))
    apply isLocalDiffeomorphAt_of_comp_right (qa.comp ai)
      (d.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (target x.2).2)
    exact df ⟨x,inL x.2⟩
  · intro x hx y hy eq
    exact inj (interior_subset hx.2) (interior_subset hy.2) (congrArg d eq)

end RicciFlow.VolumeDichotomy
