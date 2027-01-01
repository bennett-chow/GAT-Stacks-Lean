/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.RawHistory
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.SmoothReconstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionReconstruction
import DifferentialGeometry.Topology.Connected.Sum
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeSummand
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Transport
import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleSimplyConnected

/-! # Following the original prime through Ricci flow with surgery

Starting with any metric on an infinite-fundamental-group prime other than
the sphere product, there is a controlled history. At every finite time
exactly one component is diffeomorphic to that prime. All other components
are spheres. The same conclusion holds for any supplied controlled history.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint Function
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
universe u

namespace RicciFlowStacksProject.Geometrization.PrimeSurvivor

/-! ## Indexed connected sums -/

abbrev OrientedComparison (P Q : ConnectedClosedOrientedManifold.{u} 3) :=
  ClosedOrientedManifold.OrientedDiffeomorph P.toClosedOrientedManifold Q.toClosedOrientedManifold

/-- If the entire sum is a sphere, every occurrence in the list is a sphere. -/
theorem sphere_at_each_index {L : List (ConnectedClosedOrientedManifold.{u} 3)}
    (e : OrientedComparison (finiteConnectedSum L) standardThreeSphereLift)
    (i : Fin L.length) : Nonempty (OrientedComparison (L.get i) standardThreeSphereLift) := by
  rcases diffeomorph_sphere_or_orientedDiffeomorph_of_finiteConnectedSum_of_isPrime
    isPrime_standardThreeSphereLift e i with hs | h
  · obtain ⟨f⟩ := hs
    exact nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph _ f
  · exact h

/-- A recorded sum for a nonspherical prime has exactly one nonspherical slot.
The selected factor is orientedly diffeomorphic to the incoming prime. -/
theorem unique_prime_slot (P : ConnectedClosedOrientedManifold.{u} 3) (hP : IsPrime P)
    (hn : ¬ Nonempty (OrientedComparison P standardThreeSphereLift))
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (e : OrientedComparison (finiteConnectedSum L) P) :
    ∃ i : Fin L.length, Nonempty (OrientedComparison (L.get i) P) ∧
      ∀ j : Fin L.length, j ≠ i → Nonempty (OrientedComparison (L.get j) standardThreeSphereLift) := by
  induction L with
  | nil => exact (hn ⟨e.symm⟩).elim
  | cons A rest ih =>
    cases rest with
    | nil =>
      exact ⟨0, ⟨e⟩, fun j h => (h (Fin.eq_zero j)).elim⟩
    | cons B K =>
      let T := finiteConnectedSum (B :: K)
      rcases hP A T ⟨e.1.symm⟩ with ha | hb
      · obtain ⟨a⟩ := ha
        obtain ⟨s⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph A a
        obtain ⟨c⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph s
          (ClosedOrientedManifold.OrientedDiffeomorph.refl T.toClosedOrientedManifold)
        obtain ⟨v⟩ := connectedSum_sphere_left T
        obtain ⟨i, h, others⟩ := ih ((c.trans v).symm.trans e)
        refine ⟨i.succ, h, ?_⟩
        intro j
        refine Fin.cases (fun _ => ⟨s⟩) (fun k hk => others k (fun eq => hk (congrArg Fin.succ eq))) j
      · obtain ⟨b⟩ := hb
        obtain ⟨s⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph T b
        obtain ⟨c⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
          (ClosedOrientedManifold.OrientedDiffeomorph.refl A.toClosedOrientedManifold) s
        obtain ⟨v⟩ := connectedSum_sphere_right A
        refine ⟨0, ⟨(c.trans v).symm.trans e⟩, ?_⟩
        intro j
        exact Fin.cases (fun h => (h rfl).elim) (fun k _ => sphere_at_each_index s k) j

/-- A smooth identification of the underlying three-manifolds. -/
abbrev SameManifold (P Q : ConnectedClosedOrientedManifold.{u} 3) :=
  Nonempty (P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Carrier)

/-- Exactly one indexed member is the original prime and every other member is a sphere. -/
def SinglePrime (P : ConnectedClosedOrientedManifold.{u} 3) {ι : Type*}
    (F : ι → ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∃ i, SameManifold (F i) P ∧ ∀ j, j ≠ i → SameManifold (F j) standardThreeSphereLift

/-- The smooth statement also covers trees whose reconstruction map reverses orientation. -/
theorem singlePrime_of_sum (P : ConnectedClosedOrientedManifold.{u} 3) (prime : IsPrime P)
    (nonsphere : ¬ SameManifold P standardThreeSphereLift)
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (d : (finiteConnectedSum L).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ P.Carrier) :
    SinglePrime P L.get := by
  have read {Q : ConnectedClosedOrientedManifold.{u} 3} (hQ : IsPrime Q)
      (nQ : ¬ SameManifold Q standardThreeSphereLift) (e : OrientedComparison (finiteConnectedSum L) Q) :
      SinglePrime Q L.get := by
    obtain ⟨i, ⟨f⟩, h⟩ := unique_prime_slot Q hQ (fun ⟨v⟩ => nQ ⟨v.val⟩) L e
    exact ⟨i, ⟨f.val⟩, fun j hj => (h j hj).map Subtype.val⟩
  rcases d.preservesOrientation_or_preservesOrientation_opposite
      (finiteConnectedSum L).orientation P.orientation with h | h
  · exact read prime nonsphere ⟨d, h⟩
  · exact read (Q := P.opposite) ((isPrime_opposite_iff P).mpr prime) nonsphere ⟨d, h⟩

theorem spheres_of_sum {L : List (ConnectedClosedOrientedManifold.{u} 3)}
    (h : SameManifold (finiteConnectedSum L) standardThreeSphereLift) (i : Fin L.length) :
    SameManifold (L.get i) standardThreeSphereLift := by
  obtain ⟨d⟩ := h
  obtain ⟨s⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph _ d
  exact (sphere_at_each_index s i).map Subtype.val

/-- Fiberwise smooth identifications along a bijection preserve the distinguished component. -/
theorem SinglePrime.reindex {ι κ : Type*} {P : ConnectedClosedOrientedManifold.{u} 3}
    {A : ι → ConnectedClosedOrientedManifold.{u} 3} {B : κ → ConnectedClosedOrientedManifold.{u} 3}
    (h : SinglePrime P A) (e : ι ≃ κ) (d : ∀ i, SameManifold (B (e i)) (A i)) :
    SinglePrime P B := by
  obtain ⟨i, ⟨f⟩, other⟩ := h
  refine ⟨e i, ⟨(d i).some.trans f⟩, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ := e.surjective j
  exact ⟨(d k).some.trans (other k (fun eq => hj (congrArg e eq))).some⟩

/-! ## Grouping the surgery slots -/

private def componentEquivOfDiffeomorph {M N : ClosedOrientedManifold.{u} 3}
    (d : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) :
    ConnectedComponents M.Carrier ≃ ConnectedComponents N.Carrier where
  toFun := d.continuous.connectedComponentsMap
  invFun := d.symm.continuous.connectedComponentsMap
  left_inv C := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe C
    simp only [Continuous.connectedComponentsMap_mk, d.symm_apply_apply]
  right_inv C := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe C
    simp only [Continuous.connectedComponentsMap_mk, d.apply_symm_apply]

theorem SinglePrime.transport {P : ConnectedClosedOrientedManifold.{u} 3}
    {M N : ClosedOrientedManifold.{u} 3} (h : SinglePrime P M.component)
    (d : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) : SinglePrime P N.component :=
  h.reindex (componentEquivOfDiffeomorph d) fun i =>
    ⟨(ClosedOrientedManifold.diffeomorphComponent d i).symm⟩

/-- The components of a disjoint union of connected pieces are indexed by those pieces. -/
private def groupEquiv {ι : Type u} [Fintype ι] (F : ι → ConnectedClosedOrientedManifold.{u} 3) :
    ι ≃ ConnectedComponents (closedOrientedUnion (fun w => (F w).toClosedOrientedManifold)).Carrier := by
  classical
  let x (w : ι) : (F w).Carrier := Classical.choice inferInstance
  let h (w : ι) := ConnectedComponents.mk (⟨w, x w⟩ : Σ v, (F v).Carrier)
  apply Equiv.ofBijective h
  constructor
  · intro v w eq
    let : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    let pr : C((Σ v, (F v).Carrier), ι) :=
      ⟨Sigma.fst, continuous_sigma (fun _ => continuous_const)⟩
    exact congrArg pr.continuous.connectedComponentsLift eq
  · intro c
    obtain ⟨⟨w,y⟩,rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨w, ?_⟩
    have eq : ConnectedComponents.mk (x w) = ConnectedComponents.mk y := Subsingleton.elim _ _
    exact congrArg (continuous_sigmaMk (i := w) (σ := fun v => (F v).Carrier)).connectedComponentsMap eq

/-- A smooth union comparison identifies the distinguished group even when the input is disconnected. -/
theorem singlePrime_on_groups {P : ConnectedClosedOrientedManifold.{u} 3}
    {M : ClosedOrientedManifold.{u} 3} (h : SinglePrime P M.component)
    {ι : Type u} [Fintype ι] (F : ι → ConnectedClosedOrientedManifold.{u} 3)
    (d : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (Σ w, (F w).Carrier)) : SinglePrime P F := by
  let U := closedOrientedUnion fun w => (F w).toClosedOrientedManifold
  have hu : SinglePrime P U.component := h.transport d
  apply hu.reindex (groupEquiv F).symm
  intro c
  obtain ⟨w,rfl⟩ := (groupEquiv F).surjective c
  rw [Equiv.symm_apply_apply]
  let x : (F w).Carrier := Classical.choice inferInstance
  exact ⟨((F w).toClosedOrientedManifold.componentOrientedDiffeomorph (ConnectedComponents.mk x)).val.symm.trans
    (closedOrientedUnionComponent (fun v => (F v).toClosedOrientedManifold) w x).val⟩

private theorem no_product_sphere :
    ¬ SameManifold (sphereTwoTimesCircleLift.ulift.{0,u}) standardThreeSphereLift := by
  rintro ⟨d⟩
  let : SimplyConnectedSpace standardThreeSphere.Carrier :=
    inferInstanceAs (SimplyConnectedSpace SphereThree)
  let : SimplyConnectedSpace standardThreeSphereLift.{u}.Carrier :=
    Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace
  exact not_simplyConnectedSpace_sphereTwoTimesCircleLift_ulift
    (d.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance)

private theorem product_standard : isPoincareStandard (sphereTwoTimesCircleLift.ulift.{0,u}).Carrier :=
  isPoincareStandard_of_standard_factor _ (by
    apply isStandardFactor_of_isSphereTwoTimesCircleFactor
    obtain ⟨e, he⟩ := isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift
    let U := (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0,u}
      sphereTwoTimesCircleLift.toClosedOrientedManifold).symm
    exact ⟨U.val.trans e, Diffeomorph.preservesOrientation_trans U.property he⟩)

/-- No reconstruction group of a slice consisting of one nonstandard prime and spheres
contains a handle slot. This also rules out cycles on the spherical components. -/
theorem no_cycle_in_any_group {P : ConnectedClosedOrientedManifold.{u} 3}
    (prime : IsPrime P) (nonstandard : ¬ isPoincareStandard P.Carrier)
    {M Q : ClosedOrientedManifold.{u} 3} {E : SphericalCutCapTransition M Q}
    (R : GC.Surgery.CutCapSumData E) (h : SinglePrime P M.component) (w : R.Group) :
    R.sphereProducts w = 0 := by
  classical
  let := R.finite_group
  let := Fintype.ofFinite R.Group
  let L v := (R.factors v).map E.capped.component ++
    List.replicate (R.sphereProducts v) (sphereTwoTimesCircleLift.ulift.{0,u})
  obtain ⟨v, hv, other⟩ := singlePrime_on_groups h (fun v => finiteConnectedSum (L v)) R.reconstruct
  by_contra hn
  have mem : sphereTwoTimesCircleLift.ulift.{0,u} ∈ L w :=
    List.mem_append_right _ (List.mem_replicate.mpr ⟨hn, rfl⟩)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  by_cases eq : w = v
  · subst v
    obtain ⟨j, hj, rest⟩ := singlePrime_of_sum P prime
      (fun ⟨d⟩ => nonstandard (isPoincareStandard_of_diffeomorph d isPoincareStandard_sphere))
      (L w) hv.some
    by_cases ij : i = j
    · subst j
      rw [hi] at hj
      exact nonstandard (isPoincareStandard_of_diffeomorph hj.some.symm product_standard)
    · exact no_product_sphere (hi ▸ rest i ij)
  · exact no_product_sphere (hi ▸ spheres_of_sum (other w eq) i)

/-! ## The actual capped components -/

private theorem singlePrime_map {κ : Type*} (L : List κ)
    (F : κ → ConnectedClosedOrientedManifold.{u} 3) {P : ConnectedClosedOrientedManifold.{u} 3}
    (h : SinglePrime P (L.map F).get) : SinglePrime P (fun i => F (L.get i)) := by
  let e := finCongr (List.length_map (f := F) (as := L))
  apply h.reindex e
  intro i
  have eq : (L.map F).get i = F (L.get (e i)) := by
    simp only [List.get_eq_getElem, List.getElem_map]
    rfl
  rw [eq]
  exact ⟨Diffeomorph.refl _ _ ∞⟩

/-- The unique nonspherical slot belongs to an actual capped component. -/
theorem singlePrime_on_capped {P : ConnectedClosedOrientedManifold.{u} 3}
    (prime : IsPrime P) (nonstandard : ¬ isPoincareStandard P.Carrier)
    {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)
    (h : SinglePrime P M.component) : SinglePrime P E.capped.component := by
  classical
  obtain ⟨R⟩ := GC.Surgery.actual_cutCapSumData E
  let := R.finite_group
  let := Fintype.ofFinite R.Group
  let L w := (R.factors w).map E.capped.component
  have h0 := no_cycle_in_any_group prime nonstandard R h
  have groups := singlePrime_on_groups h (fun w => finiteConnectedSum (L w ++
    List.replicate (R.sphereProducts w) (sphereTwoTimesCircleLift.ulift.{0,u}))) R.reconstruct
  simp only [h0, List.replicate_zero, List.append_nil] at groups
  obtain ⟨w, main, others⟩ := groups
  have exceptional := singlePrime_of_sum P prime
    (fun ⟨d⟩ => nonstandard (isPoincareStandard_of_diffeomorph d isPoincareStandard_sphere))
    (L w) main.some
  obtain ⟨i, hi, localRest⟩ := singlePrime_map (R.factors w) _ exceptional
  let family (s : Σ v : R.Group, Fin (R.factors v).length) := E.capped.component (GC.Surgery.componentSlot R s)
  have slots : SinglePrime P family := by
    refine ⟨⟨w,i⟩, hi, ?_⟩
    rintro ⟨v,j⟩ ne
    by_cases eq : v = w
    · subst v
      exact localRest j (fun eq => ne (congrArg (Sigma.mk w) eq))
    · have each := spheres_of_sum (others v eq)
      let idx : Fin (L v).length := ⟨j.val, by simpa only [L,List.length_map] using j.isLt⟩
      have hj := each idx
      simpa only [family, GC.Surgery.componentSlot, L, List.get_eq_getElem, List.getElem_map] using hj
  exact slots.reindex (Equiv.ofBijective _ (GC.Surgery.componentSlot_bijective R))
    fun _ => ⟨Diffeomorph.refl _ _ ∞⟩

/-- Reading the presentation labels separates the outgoing manifold from the discarded one. -/
theorem singlePrime_on_retained {P : ConnectedClosedOrientedManifold.{u} 3}
    (nonstandard : ¬ isPoincareStandard P.Carrier)
    {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)
    (discarded : ∀ C, isPoincareStandard (E.discarded.component C).Carrier)
    (h : SinglePrime P E.capped.component) : SinglePrime P Q.component := by
  let labels := (GC.Surgery.presentationComponentEquiv E).trans ConnectedComponents.sumEquiv
  let F := Sum.elim Q.component E.discarded.component
  have transfer : ∀ c, SameManifold (F (labels c)) (E.capped.component c) := by
    intro c
    rcases GC.Surgery.cap_component_retained_or_discarded E c with
      ⟨q, eq, ⟨f⟩⟩ | ⟨d, eq, ⟨f⟩⟩
    · change SameManifold (F (ConnectedComponents.sumEquiv (GC.Surgery.presentationComponentEquiv E c))) _
      rw [eq]
      exact ⟨f.val.symm⟩
    · change SameManifold (F (ConnectedComponents.sumEquiv (GC.Surgery.presentationComponentEquiv E c))) _
      rw [eq]
      exact ⟨f.val.symm⟩
  obtain ⟨c, main, others⟩ := h.reindex labels transfer
  cases c with
  | inl c => exact ⟨c, main, fun j hj => others (.inl j) (fun e => hj (Sum.inl.inj e))⟩
  | inr c => exact (nonstandard (isPoincareStandard_of_diffeomorph main.some.symm (discarded c))).elim

/-! ## Following a finite history -/

/-- The finite extinction list contains no infinite-fundamental-group prime other than
the sphere product. The group tested here is based on the original manifold. -/
theorem outside_discard_list (P : ConnectedClosedOrientedManifold.{u} 3) (prime : IsPrime P)
    (p : P.Carrier) [Infinite (FundamentalGroup P.Carrier p)]
    (notProduct : ¬ Nonempty (P.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle)) :
    ¬ isPoincareStandard P.Carrier := by
  have nonsphere : ¬ SameManifold P standardThreeSphereLift := by
    rintro ⟨d⟩
    have : SimplyConnectedSpace standardThreeSphere.Carrier :=
      inferInstanceAs (SimplyConnectedSpace SphereThree)
    have : SimplyConnectedSpace standardThreeSphereLift.{u}.Carrier :=
      Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace
    have : SimplyConnectedSpace P.Carrier :=
      d.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
    exact not_finite (FundamentalGroup P.Carrier p)
  rintro ⟨record⟩
  obtain ⟨i, ⟨f⟩, -⟩ := singlePrime_of_sum P prime nonsphere record.factors record.diffeomorph.symm
  rcases record.standard _ (List.get_mem record.factors i) with ⟨G, ⟨q⟩⟩ | ⟨q, -⟩
  · let a := f.symm.trans q.val
    let e := (fundamentalGroupMulEquivOfHomotopyEquiv a.toHomeomorph.toHomotopyEquiv p
      (a p) rfl).trans (G.fundamentalGroupManifoldEquiv (a p))
    have := Finite.of_equiv G.group e.symm.toEquiv
    exact not_finite (FundamentalGroup P.Carrier p)
  · exact notProduct ⟨f.symm.trans q⟩

theorem singlePrime_through_observation (P : ConnectedClosedOrientedManifold.{u} 3)
    (prime : IsPrime P) (nonstandard : ¬ isPoincareStandard P.Carrier)
    {g : (OrientedThreeStage.ofClosedOrientedManifold P.toClosedOrientedManifold).Metric}
    (F : GC.Interface.RawSurgery (OrientedThreeStage.ofClosedOrientedManifold P.toClosedOrientedManifold) g)
    (b : ℝ) (hb : 0 ≤ b) (j : Fin ((F.observation.observe b hb).eventCount + 1)) :
    SinglePrime P ((F.observation.observe b hb).stage j).toClosedOrientedManifold.component := by
  let H := F.observation.observe b hb
  have completion := F.tower.hasCutCapCompletion_toObservationTower
    (fun n i => (F.event_control n i).2.1) b hb
  have discard := F.tower.poincareStandardDiscarded_toObservationTower
    (fun n i => (F.event_control n i).2.2) b hb
  induction j using Fin.induction with
  | zero =>
    let c := ConnectedComponents.mk (Classical.choice (inferInstance : Nonempty P.Carrier))
    have start : SinglePrime P P.toClosedOrientedManifold.component :=
      ⟨c, ⟨(P.toClosedOrientedManifold.componentOrientedDiffeomorph c).val⟩,
        fun k ne => (ne (Subsingleton.elim k c)).elim⟩
    exact start.transport (GC.Endpoint.HistoryEndpointInputs.initialOrientedDiffeomorph (F.initial b hb)).val
  | succ i ih =>
    let E := DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SphericalCutCapTransition.ofSmoothCutCapTransition
      (H.event i).transition (completion i).some
    exact singlePrime_on_retained nonstandard E (discard i) (singlePrime_on_capped prime nonstandard E ih)

/-- At every finite physical time, exactly one component of its observed slice is
diffeomorphic to the original prime. Every other component is diffeomorphic to the
standard three-sphere. This includes the outgoing stage at an event time. -/
theorem unique_surviving_prime (P : ConnectedClosedOrientedManifold.{u} 3) (prime : IsPrime P)
    (p : P.Carrier) [Infinite (FundamentalGroup P.Carrier p)]
    (notProduct : ¬ Nonempty (P.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle))
    {g : (OrientedThreeStage.ofClosedOrientedManifold P.toClosedOrientedManifold).Metric}
    (F : GC.Interface.RawSurgery (OrientedThreeStage.ofClosedOrientedManifold P.toClosedOrientedManifold) g)
    (b : ℝ) (hb : 0 ≤ b) :
    let H := F.observation.observe b hb
    let N := (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold
    ∃ c : ConnectedComponents N.Carrier,
      Nonempty ((N.component c).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ P.Carrier) ∧
        ∀ k, k ≠ c → Nonempty ((N.component k).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  exact singlePrime_through_observation P prime (outside_discard_list P prime p notProduct) F b hb _

/-- Starting with any smooth metric, the surgery construction supplies a single flow for
all observing times. The unique component is identified by its smooth manifold type. -/
theorem prime_history_from_initial_metric (P : ConnectedClosedOrientedManifold.{u} 3)
    (prime : IsPrime P) (p : P.Carrier) [Infinite (FundamentalGroup P.Carrier p)]
    (notProduct : ¬ Nonempty (P.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle))
    (g : (OrientedThreeStage.ofClosedOrientedManifold P.toClosedOrientedManifold).Metric) :
    ∃ F : GC.Interface.RawSurgery (OrientedThreeStage.ofClosedOrientedManifold P.toClosedOrientedManifold) g,
      ∀ (b : ℝ) (hb : 0 ≤ b), let H := F.observation.observe b hb
      let N := (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold
      (∃! c, SameManifold (N.component c) P) ∧
        ∀ c, SameManifold (N.component c) P ∨ SameManifold (N.component c) standardThreeSphereLift := by
  let F := GC.Interface.RawSurgery.ofInitial _ g
  refine ⟨F, ?_⟩
  intro b hb
  obtain ⟨c, h, others⟩ := unique_surviving_prime P prime p notProduct F b hb
  have n := outside_discard_list P prime p notProduct
  refine ⟨⟨c,h,?_⟩,?_⟩
  · intro k hk
    by_contra ne
    exact n (isPoincareStandard_of_diffeomorph (hk.some.symm.trans (others k ne).some)
      isPoincareStandard_sphere)
  · intro k
    by_cases eq : k = c
    · exact Or.inl (eq ▸ h)
    · exact Or.inr (others k eq)

end RicciFlowStacksProject.Geometrization.PrimeSurvivor

#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.sphere_at_each_index
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.unique_prime_slot
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.singlePrime_of_sum
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.spheres_of_sum
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.SinglePrime.reindex
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.SinglePrime.transport
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.singlePrime_on_groups
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.no_cycle_in_any_group
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.singlePrime_on_capped
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.singlePrime_on_retained
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.outside_discard_list
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.singlePrime_through_observation
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.unique_surviving_prime
#print axioms RicciFlowStacksProject.Geometrization.PrimeSurvivor.prime_history_from_initial_metric
