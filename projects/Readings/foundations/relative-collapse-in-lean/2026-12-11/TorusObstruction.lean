/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionReconstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.RawHistory
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteCoprodSupport
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeRegions
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree

/-! # An incompressible torus obstructs extinction

This companion uses the Kurosh subgroup theorem on the fundamental group supplied by finite
surgery reconstruction. Its torus map is an actual continuous map, injective on π₁ at one
chosen point. It detects survival of some material in the slice; no embedded torus is moved
through a cut in this argument.
-/
set_option autoImplicit false
noncomputable section
open Function DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ContinuousMap
universe u v
namespace RicciFlow.Geometrization.TorusObstruction

abbrev stage (M : ConnectedClosedOrientedManifold.{u} 3) :=
  OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold

/-- An actual empty observation supplies a finite controlled reconstruction of the
original connected manifold. This is the contrapositive bridge to Chapter 15. -/
theorem standard_of_empty_observation (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g)
    (b : ℝ) (hb : 0 ≤ b) (empty : IsEmpty ((F.observation.observe b hb).stage
      (Fin.last (F.observation.observe b hb).eventCount)).Carrier) : isPoincareStandard M.Carrier := by
  obtain ⟨extinction⟩ := exists_poincare_controlled_extinction_of_retainedCoreTower M g F.tower
    (F.tower.hasCutCapCompletion_toObservationTower (fun n i => (F.event_control n i).2.1))
    (F.tower.poincareStandardDiscarded_toObservationTower (fun n i => (F.event_control n i).2.2))
    ⟨b,hb,empty⟩
  exact extinction.isPoincareStandard

/-- Under the chosen van Kampen coordinates two commuting, independent torus loops
land, after a common conjugation, in the same free factor. -/
theorem identify_torus_subgroup_in_one_factor {ι : Type u} (G : ι → Type v)
    [∀ i, Group (G i)] (p : GC.Endpoint.Torus)
    (f : FundamentalGroup GC.Endpoint.Torus p →* Monoid.CoprodI G) (injective : Injective f) :
    ∃ (i : ι) (g : Monoid.CoprodI G) (fᵢ : FundamentalGroup GC.Endpoint.Torus p →* G i),
      Injective fᵢ ∧ ∀ x, Monoid.CoprodI.of (fᵢ x) = g⁻¹ * f x * g := by
  let e := MonoidHom.ofInjective (f := f) injective
  obtain ⟨indecomposable, noncyclic⟩ := GC.Seifert.indecomposableNoncyclic_torus p
  obtain ⟨i,g,contained⟩ := GC.Group.exists_le_conjugateSubgroup_of_freelyIndecomposable G
    f.range (indecomposable.of_mulEquiv e) (fun hc => noncyclic (e.isCyclic.mpr hc))
  obtain ⟨j,hj,conjugation⟩ := GC.Group.embedding_of_le_conjugate_factor G f.range i g contained
  exact ⟨i,g,j.comp e.toMonoidHom,hj.comp e.injective,fun x => conjugation (e x)⟩

private theorem torus_not_in_finite_or_cyclic {G : Type v} [Group G]
    (p : GC.Endpoint.Torus) (f : FundamentalGroup GC.Endpoint.Torus p →* G) (inj : Injective f)
    (small : Finite G ∨ IsCyclic G) : False := by
  rcases small with finite | cyclic
  · let := finite
    let := Finite.of_injective f inj
    let e := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected p (1,1)).trans GC.Topology.torusFundamentalGroup
    let := Finite.of_equiv _ e.toEquiv
    exact not_finite (Multiplicative ℤ × Multiplicative ℤ)
  · let := cyclic
    exact (GC.Seifert.indecomposableNoncyclic_torus p).2 (isCyclic_of_injective f inj)

/-- Kurosh's subgroup theorem puts an injective image of the torus group into the
conjugate of a single factor. It therefore cannot occur in a free product of finite
and cyclic groups, even if that ambient free product is nonabelian. -/
theorem no_torus_subgroup_in_finite_or_cyclic_free_product {ι : Type u} (G : ι → Type v)
    [∀ i, Group (G i)] (factor : ∀ i, Finite (G i) ∨ IsCyclic (G i))
    (p : GC.Endpoint.Torus) (f : FundamentalGroup GC.Endpoint.Torus p →* Monoid.CoprodI G) :
    ¬ Injective f := by
  intro inj
  obtain ⟨i,_g,into,intoInj,_⟩ := identify_torus_subgroup_in_one_factor G p f inj
  exact torus_not_in_finite_or_cyclic p into intoInj (factor i)

private theorem standard_factor_group (Q : ConnectedClosedOrientedManifold.{u} 3)
    (p : Q.Carrier) (standard : isStandardFactor Q) :
    Finite (FundamentalGroup Q.Carrier p) ∨ IsCyclic (FundamentalGroup Q.Carrier p) := by
  rcases standard with ⟨G, ⟨f⟩⟩ | ⟨f, _⟩
  · let eqv := (fundamentalGroupMulEquivOfHomotopyEquiv f.val.toHomeomorph.toHomotopyEquiv p
      (f.val p) rfl).trans (G.fundamentalGroupManifoldEquiv (f.val p))
    exact Or.inl (Finite.of_equiv G.group eqv.symm.toEquiv)
  · let eqv := (fundamentalGroupMulEquivOfHomotopyEquiv f.toHomeomorph.toHomotopyEquiv p
      (f p) rfl).trans (exists_fundamentalGroupMulEquivInt_sphereTwoTimesCircle (f p)).some
    exact Or.inr (eqv.isCyclic.mpr inferInstance)

/-- A torus map injective on the actual fundamental group at one point prevents total
extinction, with no commutativity hypothesis on the ambient group. -/
theorem all_observations_of_incompressible_torus
    (M : ConnectedClosedOrientedManifold.{u} 3) (torus : C(GC.Endpoint.Torus,M.Carrier))
    (p : GC.Endpoint.Torus) (injective : Injective (FundamentalGroup.map torus p))
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (b : ℝ) (hb : 0 ≤ b) :
    Nonempty ((F.observation.observe b hb).stage (Fin.last (F.observation.observe b hb).eventCount)).Carrier := by
  by_contra hempty
  obtain ⟨R⟩ := standard_of_empty_observation M F b hb (not_nonempty_iff.mp hempty)
  let x := fun i : Fin R.factors.length => chosenPoint (R.factors.get i)
  let sumEquiv := (fundamentalGroup_finiteConnectedSum_freeProduct R.factors x (R.diffeomorph (torus p))).some
  let e := (fundamentalGroupMulEquivOfHomotopyEquiv R.diffeomorph.toHomeomorph.toHomotopyEquiv
    (torus p) (R.diffeomorph (torus p)) rfl).trans sumEquiv
  let f := e.toMonoidHom.comp (FundamentalGroup.map torus p)
  apply no_torus_subgroup_in_finite_or_cyclic_free_product _ (fun i =>
    standard_factor_group (R.factors.get i) (x i) (R.standard _ (List.get_mem R.factors i))) p f
  exact e.injective.comp injective

/-- The group of the torus based at p cannot be injected at any marked point of Q. -/
private def NoTorus (p : GC.Endpoint.Torus) (Q : ConnectedClosedOrientedManifold.{u} 3) :=
  ∀ (q : Q.Carrier) (f : FundamentalGroup GC.Endpoint.Torus p →* FundamentalGroup Q.Carrier q), ¬ Injective f

private def ComponentsWithoutTorus (p : GC.Endpoint.Torus) (M : ClosedOrientedManifold.{u} 3) :=
  ∀ C : ConnectedComponents M.Carrier, NoTorus p (M.component C)

private theorem noTorus_pullback {p : GC.Endpoint.Torus} {M N : ConnectedClosedOrientedManifold.{u} 3}
    (d : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) (h : NoTorus p N) : NoTorus p M := by
  intro q f inj
  let e := fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv q (d q) rfl
  exact h (d q) (e.toMonoidHom.comp f) (e.injective.comp inj)

private theorem noTorus_connectedSum (p : GC.Endpoint.Torus) (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (without : ∀ Q ∈ L, NoTorus p Q) : NoTorus p (finiteConnectedSum L) := by
  intro y f inj
  let x := fun i : Fin L.length => chosenPoint (L.get i)
  let e := (fundamentalGroup_finiteConnectedSum_freeProduct L x y).some
  obtain ⟨i,_g,fᵢ,hᵢ,_conj⟩ := identify_torus_subgroup_in_one_factor _ p (e.toMonoidHom.comp f)
    (e.injective.comp inj)
  exact without _ (List.get_mem L i) (x i) fᵢ hᵢ

private theorem noTorus_standardFactor (p : GC.Endpoint.Torus) {N : ConnectedClosedOrientedManifold.{u} 3}
    (hN : isStandardFactor N) : NoTorus p N := by
  intro q f inj
  exact torus_not_in_finite_or_cyclic p f inj (standard_factor_group N q hN)

private theorem noTorus_standard (p : GC.Endpoint.Torus) {N : ConnectedClosedOrientedManifold.{u} 3}
    (hN : isPoincareStandard N.Carrier) : NoTorus p N := by
  obtain ⟨R⟩ := hN
  exact noTorus_pullback R.diffeomorph (noTorus_connectedSum p R.factors
    (fun Q hQ => noTorus_standardFactor p (R.standard Q hQ)))

private theorem union_without_torus (p : GC.Endpoint.Torus) {ι : Type u} [Fintype ι]
    (M : ι → ClosedOrientedManifold.{u} 3) (h : ∀ i, ComponentsWithoutTorus p (M i)) :
    ComponentsWithoutTorus p (closedOrientedUnion M) := by
  intro C
  obtain ⟨⟨i,x⟩, rfl⟩ := ConnectedComponents.surjective_coe C
  exact noTorus_pullback (closedOrientedUnionComponent M i x).val.symm (h i (ConnectedComponents.mk x))

private theorem components_noTorus_pullback (p : GC.Endpoint.Torus) {M N : ClosedOrientedManifold.{u} 3}
    (d : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) (h : ComponentsWithoutTorus p N) : ComponentsWithoutTorus p M := by
  intro C
  exact noTorus_pullback (M := M.component C) (N := N.component (d.continuous.connectedComponentsMap C))
    (ClosedOrientedManifold.diffeomorphComponent d C) (h _)

private theorem without_components_iff (p : GC.Endpoint.Torus) (M : ConnectedClosedOrientedManifold.{u} 3) :
    ComponentsWithoutTorus p M.toClosedOrientedManifold ↔ NoTorus p M := by
  constructor
  · intro h
    let C := ConnectedComponents.mk (chosenPoint M)
    exact noTorus_pullback (M.toClosedOrientedManifold.componentOrientedDiffeomorph C).val.symm (h C)
  · exact fun h C => noTorus_pullback (M.toClosedOrientedManifold.componentOrientedDiffeomorph C).val h

private theorem before_surgery (p : GC.Endpoint.Torus) {M Q : ClosedOrientedManifold.{u} 3}
    (E : DifferentialGeometry.Topology.SphericalCutCapTransition M Q)
    (retained : ComponentsWithoutTorus p Q) (discarded : ComponentsWithoutTorus p E.discarded) :
    ComponentsWithoutTorus p M := by
  obtain ⟨R⟩ := GC.Surgery.actual_cutCapSumData E
  let := R.finite_group
  let := Fintype.ofFinite R.Group
  let summand := fun w => finiteConnectedSum ((R.factors w).map E.capped.component ++
    List.replicate (R.sphereProducts w) (sphereTwoTimesCircleLift.ulift.{0,u}))
  have capped : ComponentsWithoutTorus p E.capped := by
    intro K
    rcases GC.Surgery.cap_component_retained_or_discarded E K with
      ⟨q,_,⟨d⟩⟩ | ⟨q,_,⟨d⟩⟩
    · exact noTorus_pullback d.val (retained q)
    · exact noTorus_pullback d.val (discarded q)
  have each (w : R.Group) : NoTorus p (summand w) := by
    apply noTorus_connectedSum
    intro N mem
    rcases List.mem_append.mp mem with cap | handle
    · obtain ⟨C,_,rfl⟩ := List.mem_map.mp cap
      exact capped C
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp handle
      apply noTorus_standardFactor
      apply isStandardFactor_of_isSphereTwoTimesCircleFactor
      obtain ⟨e, he⟩ := isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift
      let U := (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0,u}
        sphereTwoTimesCircleLift.toClosedOrientedManifold).symm
      exact ⟨U.val.trans e, Diffeomorph.preservesOrientation_trans U.property he⟩
  exact components_noTorus_pullback p R.reconstruct (union_without_torus p
    (fun w => (summand w).toClosedOrientedManifold) (fun w => (without_components_iff p (summand w)).mpr (each w)))

private theorem before_history (p : GC.Endpoint.Torus) (H : ObservedHistory.{u})
    (completion : (i : Fin H.eventCount) → SmoothCutCapCompletion (H.event i).transition)
    (discarded : ∀ i : Fin H.eventCount, ComponentsWithoutTorus p (H.event i).discarded.toClosedOrientedManifold)
    (final : ComponentsWithoutTorus p (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold)
    (j : Fin (H.eventCount + 1)) : ComponentsWithoutTorus p (H.stage j).toClosedOrientedManifold := by
  induction j using Fin.reverseInduction with
  | last => exact final
  | cast i ih =>
    exact before_surgery p
      (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SphericalCutCapTransition.ofSmoothCutCapTransition
      (H.event i).transition (completion i)) ih (discarded i)

/-- At each finite physical observation, one actual connected component still admits an
injection of the original torus group. This asserts a group homomorphism into that
component. The conclusion refers to group homomorphisms and their basepoints. -/
theorem torus_subgroup_in_surviving_component (M : ConnectedClosedOrientedManifold.{u} 3)
    (p : GC.Endpoint.Torus) (q : M.Carrier)
    (f : FundamentalGroup GC.Endpoint.Torus p →* FundamentalGroup M.Carrier q) (inj : Injective f)
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (b : ℝ) (hb : 0 ≤ b) :
    let H := F.observation.observe b hb
    let N := (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold
    ∃ (C : ConnectedComponents N.Carrier) (x : (N.component C).Carrier)
      (j : FundamentalGroup GC.Endpoint.Torus p →* FundamentalGroup (N.component C).Carrier x), Injective j := by
  classical
  let H := F.observation.observe b hb
  dsimp only
  by_contra fail
  have final : ComponentsWithoutTorus p (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold :=
    fun C x j inj' => fail ⟨C,x,j,inj'⟩
  have completion := F.tower.hasCutCapCompletion_toObservationTower (fun n i => (F.event_control n i).2.1) b hb
  have discarded := F.tower.poincareStandardDiscarded_toObservationTower (fun n i => (F.event_control n i).2.2) b hb
  have h0 := before_history p H (fun i => (completion i).some)
    (fun i C => noTorus_standard p (discarded i C)) final 0
  have hM := components_noTorus_pullback p
    (GC.Endpoint.HistoryEndpointInputs.initialOrientedDiffeomorph (F.initial b hb)).val h0
  apply ((without_components_iff p M).mp ?_) q f inj
  simpa only [OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold] using hM

/-- The group survives on a component outside the connected sums allowed by extinction. -/
theorem torus_subgroup_excludes_standard (N : ConnectedClosedOrientedManifold.{u} 3)
    (p : GC.Endpoint.Torus) (x : N.Carrier)
    (j : FundamentalGroup GC.Endpoint.Torus p →* FundamentalGroup N.Carrier x) (inj : Injective j) :
    ¬ isPoincareStandard N.Carrier :=
  fun standard => noTorus_standard p standard x j inj

/-- Thus an entire history of the mixed-prime seam has a surviving component outside the
spherical-space-form and sphere-times-circle connected sums at every observed time. -/
theorem surviving_component_not_standard (M : ConnectedClosedOrientedManifold.{u} 3)
    (torus : C(GC.Endpoint.Torus,M.Carrier)) (p : GC.Endpoint.Torus)
    (injective : Injective (FundamentalGroup.map torus p))
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (b : ℝ) (hb : 0 ≤ b) :
    let H := F.observation.observe b hb
    let N := (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold
    ∃ C : ConnectedComponents N.Carrier, ¬ isPoincareStandard (N.component C).Carrier := by
  obtain ⟨C,x,j,inj⟩ := torus_subgroup_in_surviving_component M p (torus p)
    (FundamentalGroup.map torus p) injective F b hb
  exact ⟨C,torus_subgroup_excludes_standard _ p x j inj⟩

#print axioms torus_subgroup_excludes_standard
#print axioms surviving_component_not_standard
#print axioms identify_torus_subgroup_in_one_factor
#print axioms torus_subgroup_in_surviving_component
#print axioms no_torus_subgroup_in_finite_or_cyclic_free_product
#print axioms all_observations_of_incompressible_torus
end RicciFlow.Geometrization.TorusObstruction
