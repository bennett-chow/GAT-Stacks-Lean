/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateDecompositionProved
import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarProduct
import DifferentialGeometry.Geometry.Collapse.GraphManifold
import DifferentialGeometry.Topology.Manifold.OpenPartialHomeomorph.InverseRegularity
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Sides
import DifferentialGeometry.Geometry.Collapse.CutMetricTransport
import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspMetricEquivalence
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree

import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionReconstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteCoprodSupport
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeRegions
import DifferentialGeometry.Topology.Manifold.LinearRechart
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SolidTorusCarrier

import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.RawHistory
import DifferentialGeometry.Topology.Homotopy.SquareFilling
import DifferentialGeometry.Topology.FundamentalGroup.CircleLoopGenerator
import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition

section MarkedFactorInput
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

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

end RicciFlow.Geometrization.TorusObstruction
end

section MarkedTransport
noncomputable section
open Function DifferentialGeometry DifferentialGeometry.Topology Set
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open RicciFlow.Geometrization.TorusObstruction
open scoped Manifold ContDiff ContinuousMap
universe u v w z
namespace RicciFlow.Geometrization.MarkedTorusTransport

/-- A specified subgroup homomorphism f factors through a split inclusion of H into
the original group. All maps are at the indicated basepoints. -/
structure MarkedFactor {A : Type u} [Group A] {G : Type v} [Group G] (f : A →* G)
    (H : Type w) [Group H] where
  inner : A →* H
  inclusion : H →* G
  retraction : G →* H
  retracts : ∀ h, retraction (inclusion h) = h
  agrees : ∀ a, inclusion (inner a) = f a

namespace MarkedFactor
variable {A : Type u} [Group A] {G : Type v} [Group G] {f : A →* G}
  {H : Type w} [Group H] {J : Type z} [Group J]

theorem inner_injective (m : MarkedFactor f H) (inj : Injective f) : Injective m.inner := by
  intro x y eqn
  apply inj
  rw [← m.agrees x,← m.agrees y,eqn]

theorem inclusion_injective (m : MarkedFactor f H) : Injective m.inclusion :=
  LeftInverse.injective m.retracts

def initial (f : A →* G) : MarkedFactor f G :=
  ⟨f,MonoidHom.id _,MonoidHom.id _,fun _ => rfl,fun _ => rfl⟩

def through (m : MarkedFactor f H) (n : MarkedFactor m.inner J) : MarkedFactor f J where
  inner := n.inner
  inclusion := m.inclusion.comp n.inclusion
  retraction := n.retraction.comp m.retraction
  retracts := fun x => by change n.retraction (m.retraction (m.inclusion (n.inclusion x))) = x; rw [m.retracts,n.retracts]
  agrees := fun x => by change m.inclusion (n.inclusion (n.inner x)) = f x; rw [n.agrees,m.agrees]

def changeGroup (m : MarkedFactor f H) (e : H ≃* J) : MarkedFactor f J :=
  m.through ⟨e.toMonoidHom.comp m.inner,e.symm.toMonoidHom,e.toMonoidHom,
    e.apply_symm_apply,fun a => e.symm_apply_apply (m.inner a)⟩

end MarkedFactor

/-- In a free product, projection to one selected factor kills every other factor.
It retracts the corresponding canonical inclusion even if the chosen factor is nonabelian. -/
private def projectTo {ι : Type u} (G : ι → Type v) [∀ i, Group (G i)] [DecidableEq ι]
    (i : ι) : Monoid.CoprodI G →* G i :=
  Monoid.CoprodI.lift fun k => if h : k = i then by subst k; exact MonoidHom.id _ else 1

private theorem projectTo_of {ι : Type u} (G : ι → Type v) [∀ i, Group (G i)] [DecidableEq ι]
    (i : ι) (a : G i) : projectTo G i (Monoid.CoprodI.of a) = a := by
  simp [projectTo,Monoid.CoprodI.lift_of]

/-- The Kurosh factor carries the actual incoming homomorphism, after including that
factor by conjugation. Projection after inverse conjugation is a left inverse. -/
theorem torus_factors_by_split_inclusion {ι : Type u} (G : ι → Type v) [∀ i, Group (G i)]
    (p : GC.Endpoint.Torus) (f : FundamentalGroup GC.Endpoint.Torus p →* Monoid.CoprodI G)
    (inj : Injective f) : ∃ i, Nonempty (MarkedFactor f (G i)) := by
  classical
  obtain ⟨i,g,j,_hj,same⟩ := identify_torus_subgroup_in_one_factor G p f inj
  let conj := MulAut.conj g
  let lift := conj.toMonoidHom.comp (Monoid.CoprodI.of : G i →* Monoid.CoprodI G)
  let drop := (projectTo G i).comp conj.symm.toMonoidHom
  refine ⟨i,⟨⟨j,lift,drop,?_,?_⟩⟩⟩
  · intro a
    change projectTo G i (conj.symm (conj (Monoid.CoprodI.of a))) = a
    rw [conj.symm_apply_apply,projectTo_of]
  · intro a
    change g * Monoid.CoprodI.of (j a) * g⁻¹ = f a
    rw [same]
    group

section History
variable {p : GC.Endpoint.Torus} {G₀ : Type v} [Group G₀] (original : FundamentalGroup GC.Endpoint.Torus p →* G₀)

private def Misses (Q : ConnectedClosedOrientedManifold.{u} 3) :=
  ∀ x : Q.Carrier, ¬ Nonempty (MarkedFactor original (FundamentalGroup Q.Carrier x))

private def AllMiss (M : ClosedOrientedManifold.{u} 3) :=
  ∀ C : ConnectedComponents M.Carrier, Misses original (M.component C)

private theorem misses_pullback {M N : ConnectedClosedOrientedManifold.{u} 3}
    (d : M.Carrier ≃ₘ⟮𝓡 3,𝓡 3⟯ N.Carrier) (h : Misses original N) : Misses original M := by
  rintro q ⟨m⟩
  let e := fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv q (d q) rfl
  exact h (d q) ⟨m.changeGroup e⟩

private theorem misses_sum (inj : Injective original) (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (pieces : ∀ Q ∈ L, Misses original Q) : Misses original (finiteConnectedSum L) := by
  rintro y ⟨m⟩
  let x := fun i : Fin L.length => chosenPoint (L.get i)
  let e := (fundamentalGroup_finiteConnectedSum_freeProduct L x y).some
  let inWords := m.changeGroup e
  obtain ⟨i,⟨factor⟩⟩ := torus_factors_by_split_inclusion _ p inWords.inner (inWords.inner_injective inj)
  exact pieces _ (List.get_mem L i) (x i) ⟨inWords.through factor⟩

private theorem misses_standard (inj : Injective original) {Q : ConnectedClosedOrientedManifold.{u} 3}
    (hQ : isPoincareStandard Q.Carrier) : Misses original Q := by
  rintro x ⟨m⟩
  exact torus_subgroup_excludes_standard Q p x m.inner (m.inner_injective inj) hQ

private theorem union_misses {ι : Type u} [Fintype ι] (M : ι → ClosedOrientedManifold.{u} 3)
    (h : ∀ i, AllMiss original (M i)) : AllMiss original (closedOrientedUnion M) := by
  intro C
  obtain ⟨⟨i,x⟩,rfl⟩ := ConnectedComponents.surjective_coe C
  exact misses_pullback original (closedOrientedUnionComponent M i x).val.symm (h i (ConnectedComponents.mk x))

private theorem all_miss_pullback {M N : ClosedOrientedManifold.{u} 3}
    (d : M.Carrier ≃ₘ⟮𝓡 3,𝓡 3⟯ N.Carrier) (h : AllMiss original N) : AllMiss original M := by
  intro C
  exact misses_pullback original (M := M.component C) (N := N.component (d.continuous.connectedComponentsMap C))
    (ClosedOrientedManifold.diffeomorphComponent d C) (h _)

private theorem all_miss_iff (M : ConnectedClosedOrientedManifold.{u} 3) :
    AllMiss original M.toClosedOrientedManifold ↔ Misses original M := by
  constructor
  · intro h
    let C := ConnectedComponents.mk (chosenPoint M)
    exact misses_pullback original (M.toClosedOrientedManifold.componentOrientedDiffeomorph C).val.symm (h C)
  · exact fun h C => misses_pullback original (M.toClosedOrientedManifold.componentOrientedDiffeomorph C).val h

private theorem prior_event (inj : Injective original) {M Q : ClosedOrientedManifold.{u} 3}
    (E : DifferentialGeometry.Topology.SphericalCutCapTransition M Q)
    (retained : AllMiss original Q) (discarded : AllMiss original E.discarded) : AllMiss original M := by
  obtain ⟨R⟩ := GC.Surgery.actual_cutCapSumData E
  let := R.finite_group
  let := Fintype.ofFinite R.Group
  let total := fun w => finiteConnectedSum ((R.factors w).map E.capped.component ++
    List.replicate (R.sphereProducts w) (sphereTwoTimesCircleLift.ulift.{0,u}))
  have capped : AllMiss original E.capped := by
    intro K
    rcases GC.Surgery.cap_component_retained_or_discarded E K with
      ⟨q,_,⟨d⟩⟩ | ⟨q,_,⟨d⟩⟩
    · exact misses_pullback original d.val (retained q)
    · exact misses_pullback original d.val (discarded q)
  have each (w : R.Group) : Misses original (total w) := by
    apply misses_sum original inj
    intro N mem
    rcases List.mem_append.mp mem with cap | handle
    · obtain ⟨C,_,rfl⟩ := List.mem_map.mp cap
      exact capped C
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp handle
      apply misses_standard original inj
      apply isPoincareStandard_of_standard_factor
      apply isStandardFactor_of_isSphereTwoTimesCircleFactor
      obtain ⟨e,he⟩ := isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift
      let U := (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0,u}
        sphereTwoTimesCircleLift.toClosedOrientedManifold).symm
      exact ⟨U.val.trans e,Diffeomorph.preservesOrientation_trans U.property he⟩
  exact all_miss_pullback original R.reconstruct (union_misses original
    (fun w => (total w).toClosedOrientedManifold) (fun w => (all_miss_iff original (total w)).mpr (each w)))

private theorem prior_history (inj : Injective original) (H : ObservedHistory.{u})
    (completion : (i : Fin H.eventCount) → SmoothCutCapCompletion (H.event i).transition)
    (discarded : ∀ i : Fin H.eventCount, AllMiss original (H.event i).discarded.toClosedOrientedManifold)
    (final : AllMiss original (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold)
    (j : Fin (H.eventCount + 1)) : AllMiss original (H.stage j).toClosedOrientedManifold := by
  induction j using Fin.reverseInduction with
  | last => exact final
  | cast i ih =>
    exact prior_event original inj
      (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SphericalCutCapTransition.ofSmoothCutCapTransition
      (H.event i).transition (completion i)) ih (discarded i)
end History

/-- At every finite observation the very same original peripheral homomorphism factors
through the fundamental group of a surviving component. The return inclusion into the
original group has a left inverse. The comparison is algebraic at chosen basepoints. -/
theorem original_torus_factors_through_observation (M : ConnectedClosedOrientedManifold.{u} 3)
    (p : GC.Endpoint.Torus) (q : M.Carrier)
    (original : FundamentalGroup GC.Endpoint.Torus p →* FundamentalGroup M.Carrier q) (inj : Injective original)
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (t : ℝ) (ht : 0 ≤ t) :
    let H := F.observation.observe t ht
    let N := (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold
    ∃ (C : ConnectedComponents N.Carrier) (x : (N.component C).Carrier),
      Nonempty (MarkedFactor original (FundamentalGroup (N.component C).Carrier x)) := by
  classical
  let H := F.observation.observe t ht
  dsimp only
  by_contra fail
  have final : AllMiss original (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold :=
    fun C x factor => fail ⟨C,x,factor⟩
  have complete := F.tower.hasCutCapCompletion_toObservationTower (fun n i => (F.event_control n i).2.1) t ht
  have discarded := F.tower.poincareStandardDiscarded_toObservationTower (fun n i => (F.event_control n i).2.2) t ht
  have h0 := prior_history original inj H (fun i => (complete i).some)
    (fun i C => misses_standard original inj (discarded i C)) final 0
  have hM := all_miss_pullback original
    (GC.Endpoint.HistoryEndpointInputs.initialOrientedDiffeomorph (F.initial t ht)).val h0
  apply ((all_miss_iff original M).mp ?_) q ⟨MarkedFactor.initial original⟩
  simpa only [OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold] using hM


end RicciFlow.Geometrization.MarkedTorusTransport
end
end MarkedTransport

end MarkedFactorInput

section BasedMapInput
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # Fill the commuting square

Every based homomorphism from the fundamental group of the torus into the fundamental
group of a space is induced by a genuine continuous, based torus map. We choose two
coordinate loops, fill their commutator, and descend the full square to its torus quotient.
-/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Topology Set Function
open scoped ContinuousMap
namespace RicciFlow.Geometrization.TorusMapRealization

abbrev Torus := (_root_.Circle × _root_.Circle)
private abbrev Source := loopCircle × loopCircle
private abbrev base : Source := (0,0)
private abbrev loopClass {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) :
    FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
private def xLoop : Path base base := circleGeneratorPath.prod (Path.refl 0)
private def yLoop : Path base base := (Path.refl 0).prod circleGeneratorPath
private abbrev groupProd := fundamentalGroupProdEquiv (0 : loopCircle) (0 : loopCircle)

private theorem xCoordinates : groupProd (loopClass xLoop) = (loopClass circleGeneratorPath,1) := by
  apply groupProd.symm.injective
  rw [MulEquiv.symm_apply_apply, fundamentalGroupProdEquiv_symm_apply]
  rfl

private theorem yCoordinates : groupProd (loopClass yLoop) = (1,loopClass circleGeneratorPath) := by
  apply groupProd.symm.injective
  rw [MulEquiv.symm_apply_apply, fundamentalGroupProdEquiv_symm_apply]
  rfl

private theorem normal_form (a : FundamentalGroup Source base) :
    ∃ m n : ℤ, a = loopClass xLoop ^ m * loopClass yLoop ^ n := by
  obtain ⟨m,hm⟩ := exists_zpow_fundamentalGroup_loopCircle (groupProd a).1
  obtain ⟨n,hn⟩ := exists_zpow_fundamentalGroup_loopCircle (groupProd a).2
  refine ⟨m,n,groupProd.injective ?_⟩
  rw [map_mul,map_zpow,map_zpow,xCoordinates,yCoordinates]
  apply Prod.ext
  · change (groupProd a).1 = loopClass circleGeneratorPath ^ m * (1 : FundamentalGroup loopCircle 0) ^ n
    simpa only [one_zpow,mul_one] using hm
  · change (groupProd a).2 = (1 : FundamentalGroup loopCircle 0) ^ m * loopClass circleGeneratorPath ^ n
    simpa only [one_zpow,one_mul] using hn

private def wrap : C(unitInterval × unitInterval,Source) :=
  ⟨fun p => ((p.1.val : loopCircle),(p.2.val : loopCircle)),
    (circleGeneratorPath.continuous.comp continuous_fst).prodMk (circleGeneratorPath.continuous.comp continuous_snd)⟩

/-- Identifying both pairs of opposite edges of a square gives the parameter torus. -/
private theorem descend_square {X : Type*} [TopologicalSpace X] (F : C(unitInterval × unitInterval,X))
    (first : ∀ s, F (0,s) = F (1,s)) (second : ∀ t, F (t,0) = F (t,1)) :
    ∃ f : C(Source,X), ∀ u v : unitInterval, f ((u.val : loopCircle),(v.val : loopCircle)) = F (u,v) := by
  have quotient : _root_.Topology.IsQuotientMap wrap := _root_.Topology.IsQuotientMap.of_surjective_continuous
    (unitInterval_to_loopCircle_surjective.prodMap unitInterval_to_loopCircle_surjective) wrap.continuous
  have respect (γ : C(unitInterval,X)) (closed : γ 0 = γ 1) (s t : unitInterval)
      (same : (s.val : loopCircle) = (t.val : loopCircle)) : γ s = γ t := by
    let path : Path (γ 0) (γ 0) := ⟨γ,rfl,closed.symm⟩
    exact (pathToCircle_coe path s).symm.trans ((congrArg (pathToCircle path) same).trans (pathToCircle_coe path t))
  have factors : FactorsThrough F wrap := by
    rintro ⟨u,v⟩ ⟨w,z⟩ equal
    have e₁ := congrArg Prod.fst equal
    have e₂ := congrArg Prod.snd equal
    have a := respect (F.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ v))) (first v) u w e₁
    have b := respect (F.comp ((ContinuousMap.const _ w).prodMk (ContinuousMap.id _))) (second w) v z e₂
    exact a.trans b
  exact ⟨quotient.lift F factors,fun u v => DFunLike.congr_fun (quotient.lift_comp F factors) (u,v)⟩

private theorem realizes_periodic_torus {X : Type*} [TopologicalSpace X] (x : X)
    (φ : FundamentalGroup Source base →* FundamentalGroup X x) :
    ∃ (f : C(Source,X)) (based : f base = x), FundamentalGroup.mapOfEq f based = φ := by
  let a : Path x x := (φ (loopClass xLoop)).toPath.out
  let b : Path x x := (φ (loopClass yLoop)).toPath.out
  have ha : loopClass a = φ (loopClass xLoop) := Quotient.out_eq _
  have hb : loopClass b = φ (loopClass yLoop) := Quotient.out_eq _
  have xy : loopClass xLoop * loopClass yLoop = loopClass yLoop * loopClass xLoop := by
    apply groupProd.injective
    simp only [map_mul,xCoordinates,yCoordinates,Prod.mk_mul_mk,one_mul,mul_one]
  have commute : (b.trans a).Homotopic (a.trans b) := by
    apply Path.Homotopic.Quotient.exact
    change loopClass a * loopClass b = loopClass b * loopClass a
    rw [ha,hb,← map_mul,← map_mul,xy]
  obtain ⟨F,bottom,top,left,right⟩ := exists_square_of_boundary_homotopic b b a a commute
  obtain ⟨f,values⟩ := descend_square F (fun s => (bottom s).trans (top s).symm)
    (fun t => (left t).trans (right t).symm)
  have atX (s : unitInterval) : f (xLoop s) = a s := (values s 0).trans (left s)
  have atY (s : unitInterval) : f (yLoop s) = b s := (values 0 s).trans (bottom s)
  have based : f base = x := by simpa only [Path.source] using atX 0
  have image (γ : Path base base) (η : Path x x) (agreement : ∀ t, f (γ t) = η t) :
      FundamentalGroup.mapOfEq f based (loopClass γ) = loopClass η := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk ((γ.map f.continuous).cast based.symm based.symm) = Path.Homotopic.Quotient.mk η
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext agreement)
  refine ⟨f,based,MonoidHom.ext fun z => ?_⟩
  obtain ⟨m,n,rfl⟩ := normal_form z
  simp only [map_mul,map_zpow,(image _ _ atX).trans ha,(image _ _ atY).trans hb]

private def torusChart (p : Torus) : Source ≃ₜ Torus :=
  ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).prodCongr
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0))).trans (Homeomorph.mulLeft p)

private theorem torusChart_base (p : Torus) : torusChart p base = p := by
  change p * ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) 0,
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) 0) = p
  simp only [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]
  exact mul_one p

/-- On the actual product of unit circles and at any prescribed marked point, every
homomorphism is the induced homomorphism of a continuous based map into X. -/
theorem realize_torus_homomorphism {X : Type*} [TopologicalSpace X] (p : Torus) (x : X)
    (φ : FundamentalGroup Torus p →* FundamentalGroup X x) :
    ∃ (f : C(Torus,X)) (based : f p = x), FundamentalGroup.mapOfEq f based = φ := by
  let chart := torusChart p
  let a : C(Source,Torus) := ⟨chart,chart.continuous⟩
  let b : C(Torus,Source) := ⟨chart.symm,chart.symm.continuous⟩
  have a0 : a base = p := torusChart_base p
  have b0 : b p = base := chart.injective ((chart.apply_symm_apply p).trans a0.symm)
  let A := FundamentalGroup.mapOfEq a a0
  let B := FundamentalGroup.mapOfEq b b0
  have inverse : A.comp B = MonoidHom.id _ := by
    ext1 z
    induction z using Path.Homotopic.Quotient.ind with
    | mk γ =>
      change FundamentalGroup.mapOfEq a a0 (FundamentalGroup.mapOfEq b b0 (loopClass γ)) = loopClass γ
      rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
      change Path.Homotopic.Quotient.mk
        ((((γ.map b.continuous).cast b0.symm b0.symm).map a.continuous).cast a0.symm a0.symm) =
        Path.Homotopic.Quotient.mk γ
      apply congrArg Path.Homotopic.Quotient.mk
      exact Path.ext (funext fun t => chart.apply_symm_apply (γ t))
  obtain ⟨t,ht,realizes⟩ := realizes_periodic_torus x (φ.comp A)
  refine ⟨t.comp b,(congrArg t b0).trans ht,?_⟩
  rw [fundamentalGroup_mapOfEq_comp b t b0 ht,realizes]
  change (φ.comp A).comp B = φ
  rw [MonoidHom.comp_assoc,inverse,MonoidHom.comp_id]

/-- If the original torus subgroup was injected, so is the induced map on fundamental
groups of the constructed continuous torus. The prescribed mark lands at x. -/
theorem realize_injective_torus_map {X : Type*} [TopologicalSpace X] (p : Torus) (x : X)
    (φ : FundamentalGroup Torus p →* FundamentalGroup X x) (inj : Injective φ) :
    ∃ (f : C(Torus,X)) (based : f p = x), FundamentalGroup.mapOfEq f based = φ ∧
      Injective (FundamentalGroup.map f p) := by
  obtain ⟨f,based,equal⟩ := realize_torus_homomorphism p x φ
  refine ⟨f,based,equal,?_⟩
  intro u v same
  apply inj
  rw [← equal]
  simp only [FundamentalGroup.mapOfEq_apply]
  exact congrArg (fun a : FundamentalGroup X (f p) => a.toPath.cast based.symm based.symm) same

open scoped Matrix
private def timesTwo : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 1]
def doubleFirst : C(Torus,Torus) := Circle.matrixContinuousMap timesTwo

theorem doubleFirst_apply (p : Torus) : doubleFirst p = (p.1 ^ (2 : ℕ),p.2) := by
  simp [doubleFirst,Circle.matrixContinuousMap,Circle.matrixMap,timesTwo]

private theorem doubleFirst_base : doubleFirst (1,1) = (1,1) :=
  Circle.matrixContinuousMap_one timesTwo

/-- This map doubles horizontal winding and preserves vertical winding. -/
theorem doubleFirst_winding (a : FundamentalGroup Torus (1,1)) :
    GC.Topology.torusFundamentalGroup (FundamentalGroup.mapOfEq doubleFirst doubleFirst_base a) =
      (Multiplicative.ofAdd (2 * (GC.Topology.torusFundamentalGroup a).1.toAdd),
        (GC.Topology.torusFundamentalGroup a).2) := by
  change GC.Topology.torusFundamentalGroup (FundamentalGroup.mapOfEq (Circle.matrixContinuousMap timesTwo)
    (Circle.matrixContinuousMap_one timesTwo) a) = _
  rw [GC.Topology.torusFundamentalGroup_map_matrix]
  simp [timesTwo,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- Distinguish injectivity on π₁ from injectivity of the underlying map: (z,w) ↦ (z²,w). -/
theorem doubleFirst_piOne_and_points :
    Injective (FundamentalGroup.map doubleFirst (1,1)) ∧ ¬ Injective doubleFirst := by
  constructor
  · intro a b agree
    have basedEqual : FundamentalGroup.mapOfEq doubleFirst doubleFirst_base a =
        FundamentalGroup.mapOfEq doubleFirst doubleFirst_base b := by
      simp only [FundamentalGroup.mapOfEq_apply]
      exact congrArg (fun u : FundamentalGroup Torus (doubleFirst (1,1)) =>
        u.toPath.cast doubleFirst_base.symm doubleFirst_base.symm) agree
    have coordinates := congrArg GC.Topology.torusFundamentalGroup basedEqual
    rw [doubleFirst_winding,doubleFirst_winding] at coordinates
    have first := congrArg (fun z : Multiplicative ℤ × Multiplicative ℤ => z.1.toAdd) coordinates
    have second := congrArg (fun z : Multiplicative ℤ × Multiplicative ℤ => z.2) coordinates
    have cancel : (GC.Topology.torusFundamentalGroup a).1.toAdd =
        (GC.Topology.torusFundamentalGroup b).1.toAdd := by
      change (2 : ℤ) * (GC.Topology.torusFundamentalGroup a).1.toAdd =
        (2 : ℤ) * (GC.Topology.torusFundamentalGroup b).1.toAdd at first
      omega
    exact GC.Topology.torusFundamentalGroup.injective (Prod.ext (Multiplicative.toAdd.injective cancel) second)
  · intro injective
    have equal : doubleFirst (-1,1) = doubleFirst (1,1) := by simp [doubleFirst_apply]
    have first : (-1 : _root_.Circle) = 1 := congrArg Prod.fst (injective equal)
    have impossible := congrArg (fun z : _root_.Circle => (z : ℂ)) first
    norm_num at impossible


end RicciFlow.Geometrization.TorusMapRealization

end
end BasedMapInput

section ThreeTorusProofs
set_option autoImplicit false
noncomputable section
open Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
universe u v w
namespace RicciFlow.Geometrization.ThreeTorusSurvival

/-- If the entire free product commutes, at most one factor has a nonidentity element. -/
theorem finite_or_cyclic_of_commutative_free_product {ι : Type u} (G : ι → Type v)
    [∀ i, Group (G i)] {Γ : Type w} [Group Γ] (e : Γ ≃* Monoid.CoprodI G)
    (comm : ∀ a b : Γ, a*b = b*a) (factor : ∀ i, Finite (G i) ∨ IsCyclic (G i)) :
    Finite Γ ∨ IsCyclic Γ := by
  classical
  by_cases someNontrivial : ∃ i, Nontrivial (G i)
  · obtain ⟨i, hi⟩ := someNontrivial
    let := hi
    obtain ⟨a, ha⟩ := exists_ne (1 : G i)
    have others (j : ι) (hj : j ≠ i) : Subsingleton (G j) := by
      by_contra h
      let := not_subsingleton_iff_nontrivial.mp h
      obtain ⟨b, hb⟩ := exists_ne (1 : G j)
      apply GC.Group.coprodI_noncommuting_letters G hj.symm a ha b hb
      apply e.symm.injective
      simpa only [map_mul] using comm (e.symm (Monoid.CoprodI.of a)) (e.symm (Monoid.CoprodI.of b))
    let f := e.symm.toMonoidHom.comp (Monoid.CoprodI.of : G i →* Monoid.CoprodI G)
    have onto : Surjective f := e.symm.surjective.comp (GC.Group.coprodI_of_surjective_of_others_trivial G i others)
    rcases factor i with finite | cyclic
    · let := finite
      exact Or.inl (Finite.of_surjective f onto)
    · let := cyclic
      exact Or.inr (isCyclic_of_surjective f onto)
  · have trivial (i : ι) : Subsingleton (G i) :=
      not_nontrivial_iff_subsingleton.mp fun h => someNontrivial ⟨i,h⟩
    let := (DifferentialGeometry.Algebra.Group.coprodI_subsingleton_iff G).mpr trivial
    exact Or.inl (Finite.of_equiv (Monoid.CoprodI G) e.symm.toEquiv)

/-- Reconstruction into spherical factors and sphere-times-circle factors prevents an
infinite, noncyclic abelian fundamental group. No classification of aspherical primes is used. -/
theorem finite_or_cyclic_of_standard (M : ConnectedClosedOrientedManifold.{u} 3)
    (p : M.Carrier) (standard : isPoincareStandard M.Carrier)
    (comm : ∀ a b : FundamentalGroup M.Carrier p, a*b = b*a) :
    Finite (FundamentalGroup M.Carrier p) ∨ IsCyclic (FundamentalGroup M.Carrier p) := by
  obtain ⟨R⟩ := standard
  let x := fun i : Fin R.factors.length => chosenPoint (R.factors.get i)
  let sumEquiv := (fundamentalGroup_finiteConnectedSum_freeProduct R.factors x (R.diffeomorph p)).some
  let e := (fundamentalGroupMulEquivOfHomotopyEquiv R.diffeomorph.toHomeomorph.toHomotopyEquiv p
    (R.diffeomorph p) rfl).trans sumEquiv
  refine finite_or_cyclic_of_commutative_free_product _ e comm ?_
  intro i
  rcases R.standard _ (List.get_mem R.factors i) with ⟨G, ⟨f⟩⟩ | ⟨f, _⟩
  · let toGroup := (fundamentalGroupMulEquivOfHomotopyEquiv f.val.toHomeomorph.toHomotopyEquiv
      (x i) (f.val (x i)) rfl).trans (G.fundamentalGroupManifoldEquiv (f.val (x i)))
    exact Or.inl (Finite.of_equiv G.group toGroup.symm.toEquiv)
  · let toInt := (fundamentalGroupMulEquivOfHomotopyEquiv f.toHomeomorph.toHomotopyEquiv
      (x i) (f (x i)) rfl).trans (exists_fundamentalGroupMulEquivInt_sphereTwoTimesCircle (f (x i))).some
    exact Or.inr (toInt.isCyclic.mpr inferInstance)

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

abbrev TorusThree := (_root_.Circle × _root_.Circle) × _root_.Circle
abbrev mark : TorusThree := ((1, 1), 1)

noncomputable def threeTorusFundamentalGroup :
    FundamentalGroup TorusThree mark ≃* (Multiplicative ℤ × Multiplicative ℤ) × Multiplicative ℤ :=
  (fundamentalGroupProdEquiv (1,1) (1 : _root_.Circle)).trans
    (GC.Topology.torusFundamentalGroup.prodCongr fundamentalGroupCircleEquivInt)

/-- This applies to every smooth closed oriented model of the three-torus, every
initial metric and every controlled surgery history, including observations at surgery times. -/
theorem every_observation_nonempty (M : ConnectedClosedOrientedManifold.{u} 3)
    (torus : M.Carrier ≃ₜ TorusThree) {g : (stage M).Metric}
    (F : GC.Interface.RawSurgery (stage M) g) (b : ℝ) (hb : 0 ≤ b) :
    Nonempty ((F.observation.observe b hb).stage (Fin.last (F.observation.observe b hb).eventCount)).Carrier := by
  let p := torus.symm mark
  let e := (fundamentalGroupMulEquivOfHomotopyEquiv torus.toHomotopyEquiv p mark
    (torus.apply_symm_apply mark)).trans threeTorusFundamentalGroup
  by_contra h
  have standard := standard_of_empty_observation M F b hb (not_nonempty_iff.mp h)
  have comm (a b : FundamentalGroup M.Carrier p) : a*b = b*a := by
    apply e.injective
    simp only [map_mul,mul_comm]
  rcases finite_or_cyclic_of_standard M p standard comm with finite | cyclic
  · let := finite
    let := Finite.of_equiv _ e.toEquiv
    exact not_finite ((Multiplicative ℤ × Multiplicative ℤ) × Multiplicative ℤ)
  · let := e.isCyclic.mp cyclic
    exact GC.Seifert.not_isCyclic_multiplicative_int_prod
      (isCyclic_of_surjective (MonoidHom.fst (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative ℤ)) Prod.fst_surjective)

theorem arbitrarily_late_three_torus_slices (M : ConnectedClosedOrientedManifold.{u} 3)
    (torus : M.Carrier ≃ₜ TorusThree) {g : (stage M).Metric}
    (F : GC.Interface.RawSurgery (stage M) g) :
    GC.LongTime.hasArbitrarilyLateNonemptySlices F.observation := by
  intro B
  obtain ⟨s, late⟩ := GC.LongTime.exists_regular_slice_after F.observation B
  exact ⟨s, late, every_observation_nonempty M torus F s.time s.positive.le⟩

private abbrev One := EuclideanSpace ℝ (Fin 1)
private abbrev Three := EuclideanSpace ℝ (Fin 3)
private abbrev ProductE := (One × One) × One
private abbrev ProductI := GC.Endpoint.torusModel.prod (𝓡 1)

private def toThree : ProductE ≃L[ℝ] Three :=
  Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by simp [Module.finrank_prod]))

private instance torusProductCharts : ChartedSpace ProductE TorusThree :=
  inferInstanceAs (ChartedSpace (ModelProd (ModelProd One One) One) TorusThree)

private instance torusProductSmooth : IsManifold 𝓘(ℝ, ProductE) ∞ TorusThree := by
  have h : IsManifold ProductI ∞ (GC.Endpoint.Torus × _root_.Circle) := inferInstance
  simpa only [ProductI, GC.Endpoint.torusModel, ← modelWithCornersSelf_prod] using h

private def torusProductOrientation : ManifoldOrientation 𝓘(ℝ, ProductE) TorusThree 3 := by
  have orient := productOrientation GC.Endpoint.torusModel (𝓡 1) (by decide : 1 ≤ 2) le_rfl
    GC.Seifert.productTorusOrientation GC.Seifert.circleOrientation
  simpa only [GC.Endpoint.torusModel, ← modelWithCornersSelf_prod] using orient

/-- Literal product of three unit circles with the product orientation, recharted into
the library's Euclidean three-dimensional local model. -/
def productThreeTorus : ConnectedClosedOrientedManifold.{0} 3 := by
  let charts := linearRechart (M := TorusThree) toThree
  let smooth := linearRechart_isManifold (M := TorusThree) toThree ∞
  let e := linearRechartDiffeomorph (M := TorusThree) toThree ∞
  let o := smoothOrientationOfManifoldOrientation 𝓘(ℝ, ProductE)
    (OrientationAssembly.reindexManifoldOrientation _
      (finCongr (by simp [Module.finrank_prod] : 3 = Module.finrank ℝ ProductE))
      torusProductOrientation)
  let co := pullbackSmoothOrientation (𝓡 3) 𝓘(ℝ, ProductE) e.symm e.symm.contMDiff
    (fun x => (e.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective) o
  let orient := OrientationAssembly.reindexManifoldOrientation (𝓡 3)
    (finCongr (by simp : Module.finrank ℝ Three = 3))
    (Classical.choose (exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 3) co))
  let : ConnectedSpace _root_.Circle :=
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).surjective.connectedSpace
      (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).continuous
  exact { Carrier := TorusThree, charts := charts, smooth := smooth, orientation := orient }

/-- Even the metric and the history have witnesses on this explicit manifold. -/
theorem concrete_three_torus_history :
    ∃ (g : (stage productThreeTorus).Metric)
      (F : GC.Interface.RawSurgery (stage productThreeTorus) g),
      GC.LongTime.hasArbitrarilyLateNonemptySlices F.observation := by
  obtain ⟨g⟩ := Geometry.nonempty_smoothRiemannianMetric_of_compact (M := productThreeTorus.Carrier) (𝓡 3)
  let F := GC.Interface.RawSurgery.ofInitial (stage productThreeTorus) g
  exact ⟨g,F,arbitrarily_late_three_torus_slices productThreeTorus (Homeomorph.refl TorusThree) F⟩

end RicciFlow.Geometrization.ThreeTorusSurvival
end
end ThreeTorusProofs

/-! # Marked cusp tori in the original late time slices

A standalone reader companion for the Ricci Flow Stacks Project.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

set_option autoImplicit false
noncomputable section
open Set Function DifferentialGeometry GC.Endpoint GC.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Geometrization.CollapseBoundary
universe u

/-- Equal embedded images determine a unique pointwise change of parameters. -/
theorem unique_reparametrization {S T X : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace X] (a : S → X) (b : T → X) (ha : Topology.IsEmbedding a)
    (hb : Topology.IsEmbedding b) (h : range a = range b) :
    ∃! e : S ≃ₜ T, ∀ s, b (e s) = a s := by
  let e := (ha.toHomeomorph.trans (Homeomorph.setCongr h)).trans hb.toHomeomorph.symm
  have he (s : S) : b (e s) = a s := by
    have hcancel := hb.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr h (ha.toHomeomorph s))
    exact congrArg Subtype.val hcancel
  refine ⟨e, he, fun f hf => ?_⟩
  ext s
  exact hb.injective ((hf s).trans (he s).symm)


variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary W g K δ) (G : RawGraphPresentation W)

/-- The two embeddings of the same boundary torus may use different coordinates.
The matching label fixes a unique reparametrization. Its correction, applied before reconstruction,
identifies every marked boundary point. -/
theorem labelled_boundary_gluing (i : Fin B.count) (j : Fin G.externalCount)
    (h : range (G.external.torusMap j) = B.component i) :
    ∃! e : Torus ≃ₜ Torus,
      ∀ t, G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j (e t))) =
        (B.collar i).toFun (t, halfZero) := by
  let a := fun t : Torus => (B.collar i).toFun (t, halfZero)
  have ha : Topology.IsEmbedding a :=
    ((B.collar i).boundary_param.1.continuous.isClosedEmbedding
      (B.collar i).boundary_param.2.1).isEmbedding
  have hmark (t : Torus) :
      G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j t)) =
        G.external.torusMap j t := by
    exact G.marked_collar j (t, halfZero) (by change (0 : ℝ) < 1; norm_num)
  obtain ⟨e, he, hu⟩ := unique_reparametrization a (G.external.torusMap j) ha
    (G.external.torusMap_isEmbedding j) ((B.collar i).boundary_image.trans h.symm)
  exact ⟨e, fun t => (hmark (e t)).trans (he t),
    fun f hf => hu f fun t => (hmark (f t)).symm.trans (hf t)⟩

/-- The change between a cusp chart of order K+1 and the graph's smooth exterior chart
has order K+1 in both directions. -/
theorem boundary_change_regularity (i : Fin B.count) (j : Fin G.externalCount)
    (e : Torus ≃ₜ Torus) (matchingPoints : ∀ t, G.external.torusMap j (e t) = (B.collar i).toFun (t, halfZero)) :
    ContMDiff torusModel torusModel (K + 1) e ∧
      ContMDiff torusModel torusModel (K + 1) e.symm := by
  let a := fun t : Torus => (B.collar i).toFun (t, halfZero)
  let c := G.external.collar j
  have ha := (B.collar i).boundary_param
  have hz (t : Torus) : (t, halfZero) ∈ c.source := by
    rw [show c.source = halfCollarSource from G.external.source_eq j]
    change (0 : ℝ) < 1
    norm_num
  have hmatch (t : Torus) : c (e t, halfZero) = a t := matchingPoints t
  have htarget (t : Torus) : a t ∈ c.target := hmatch t ▸ c.map_source (hz (e t))
  have hread (t : Torus) : c.symm (a t) = (e t, halfZero) := by
    rw [← hmatch t]
    exact c.left_inv (hz _)
  have hc : ContMDiffOn W.model halfCollarModel (K + 1) c.symm c.target :=
    c.symm.contMDiffOn.of_le (by simp)
  have hcoords := hc.comp_contMDiff ha.1 htarget
  have hf : ContMDiff torusModel torusModel (K + 1) e := by
    have h := contMDiff_fst.comp hcoords
    convert h using 1
    funext t
    exact (congrArg Prod.fst (hread t)).symm
  have hn : ((K : ℕ∞ω) + 1) ≠ 0 := by simp
  have hcomp : G.external.torusMap j ∘ e = a := funext matchingPoints
  have hinv (p : Torus) : (mfderiv torusModel torusModel e p).IsInvertible := by
    have H := ha.2.2.1 p
    change Injective (mfderiv torusModel W.model a p) at H
    rw [← hcomp, mfderiv_comp p ((G.external.torusMap_smooth j).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt hn)] at H
    have inj : Injective (mfderiv torusModel torusModel e p) :=
      fun _ _ hx => H (congrArg (mfderiv torusModel W.model (G.external.torusMap j) (e p)) hx)
    have surj : Surjective (mfderiv torusModel torusModel e p) :=
      LinearMap.injective_iff_surjective.mp inj
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr surj), rfl⟩
  have hi := DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
    (K + 1) (by omega) e.toOpenPartialHomeomorph (by simpa using hf.contMDiffOn)
    (fun p _ => hinv p)
  exact ⟨hf, contMDiffOn_univ.mp (by simpa using hi)⟩

/-- The two finite-regularity boundary parametrizations differ by exactly one diffeomorphism,
with pointwise agreement on the actual graph quotient. -/
theorem labelled_boundary_diffeomorphism (i : Fin B.count) (j : Fin G.externalCount)
    (h : range (G.external.torusMap j) = B.component i) :
    ∃! d : Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus,
      ∀ t, G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j (d t))) =
        (B.collar i).toFun (t, halfZero) := by
  obtain ⟨e, he, hu⟩ := labelled_boundary_gluing B G i j h
  have hm (t : Torus) :
      G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j t)) =
        G.external.torusMap j t :=
    G.marked_collar j (t, halfZero) (by change (0 : ℝ) < 1; norm_num)
  obtain ⟨hf, hi⟩ := boundary_change_regularity B G i j e fun t =>
    (hm (e t)).symm.trans (he t)
  let d : Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus :=
    ⟨e.toEquiv, hf, hi⟩
  refine ⟨d, he, fun f hpoints => ?_⟩
  exact Diffeomorph.ext fun t => congrArg (fun v : Torus ≃ₜ Torus => v t)
    (hu f.toHomeomorph hpoints)
open GC.Topology (TorusDecomposition)
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature

open GC.Topology (TorusDecomposition)
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold

/-- Inclusion of an original cut piece into its reconstructed time slice. -/
def sliceInclusion {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (i : Fin D.components.count) : C((D.component i).Carrier, M.Carrier) :=
  ⟨cutPieceMap D i, (contMDiff_cutPieceMap D i).continuous⟩

/-- The prescribed coordinates on a genuine cusp rim in the cut piece. -/
def cuspRim {W : CompactCarrier.{u}} {h : SmoothRiemannianMetric W.model W.Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary W h K δ) (j : Fin B.count) :
    C(Torus, W.Carrier) :=
  ⟨fun t => (B.collar j).toFun (t, halfZero), (B.collar j).boundary_param.1.continuous⟩

private def sideCoordinates {C : CompactCarrier.{u}} (G : TorusGluing C)
    (s : Fin G.count × Bool) : Torus ≃ₜ G.side s := by
  rcases s with ⟨k, _ | _⟩
  · exact G.leftParam k
  · exact G.rightParam k

private def sideOwner {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (s : Fin D.boundary.count × Bool) : Fin D.components.count :=
  if s.2 then D.rightPiece s.1 else D.leftPiece s.1

private theorem side_owned {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (s : Fin D.boundary.count × Bool) : D.boundary.side s ⊆ D.components.piece (sideOwner D s) := by
  rcases s with ⟨k, _ | _⟩
  · exact D.left_owned k
  · exact D.right_owned k

private abbrev OwnedSide {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (i : Fin D.components.count) := {s : Fin D.boundary.count × Bool // sideOwner D s = i}

private def sideInPiece {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (i : Fin D.components.count) (s : OwnedSide D i) : C(Torus, (D.component i).Carrier) :=
  ⟨fun t => ⟨(sideCoordinates D.boundary s.val t).val,
    Eq.mp (congrArg (fun k => (sideCoordinates D.boundary s.val t).val ∈ D.components.piece k) s.property)
      (side_owned D s.val (sideCoordinates D.boundary s.val t).property)⟩,
   (continuous_subtype_val.comp (sideCoordinates D.boundary s.val).continuous).subtype_mk _⟩

private theorem range_sideInPiece {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count) (s : OwnedSide D i) :
    range (sideInPiece D i s) = Subtype.val ⁻¹' D.boundary.side s.val := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (sideCoordinates D.boundary s.val t).property
  · intro hx
    exact ⟨(sideCoordinates D.boundary s.val).symm ⟨x.val, hx⟩, Subtype.ext <|
      congrArg (fun y : D.boundary.side s.val => y.val) ((sideCoordinates D.boundary s.val).apply_symm_apply ⟨x.val, hx⟩)⟩

private theorem cusp_matches_side {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary (D.component i) h K δ) (j : Fin B.count) :
    ∃ (s : OwnedSide D i) (e : Torus ≃ₜ Torus), ∀ t, sideInPiece D i s (e t) = cuspRim B j t := by
  have : ConnectedSpace Circle := (AddCircle.homeomorphCircle one_ne_zero).surjective.connectedSpace
    (AddCircle.homeomorphCircle one_ne_zero).continuous
  have hdis : Pairwise (Disjoint on (fun s : OwnedSide D i => range (sideInPiece D i s))) := by
    intro s t hst
    change Disjoint (range (sideInPiece D i s)) (range (sideInPiece D i t))
    rw [range_sideInPiece, range_sideInPiece]
    exact (D.boundary.pairwise_disjoint_side (fun heq => hst (Subtype.ext heq))).preimage Subtype.val
  have hcov : (D.component i).model.boundary (D.component i).Carrier =
      ⋃ s : OwnedSide D i, range (sideInPiece D i s) := by
    change D.carrier.model.boundary (D.components.piece i) = _
    rw [D.carrier.model.boundary_open, ← D.boundary.iUnion_side]
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp (show x.val ∈ ⋃ s, D.boundary.side s from hx)
      have hown : sideOwner D s = i := by
        by_contra hne
        exact (D.components.disjoint hne).le_bot ⟨side_owned D s hs, x.property⟩
      refine mem_iUnion.mpr ⟨⟨s, hown⟩, ?_⟩
      rw [range_sideInPiece]
      exact hs
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      rw [range_sideInPiece] at hs
      exact mem_iUnion.mpr ⟨s.val, hs⟩
  obtain ⟨labels, same⟩ := finite_connected_partitions_equiv B.component
    (fun s : OwnedSide D i => range (sideInPiece D i s)) B.connected
    (fun s => isConnected_range (sideInPiece D i s).continuous) B.closed
    (fun s => (isCompact_range (sideInPiece D i s).continuous).isClosed) B.disjoint hdis
    (B.covers.trans hcov)
  let s := labels j
  have ha := (((B.collar j).boundary_param.1.continuous).isClosedEmbedding
    (B.collar j).boundary_param.2.1).isEmbedding
  have hb : Injective (sideInPiece D i s) := fun t u he =>
    (sideCoordinates D.boundary s.val).injective (Subtype.ext (congrArg (fun y : (D.component i).Carrier => y.val) he))
  obtain ⟨e, he, _⟩ := unique_reparametrization (cuspRim B j) (sideInPiece D i s) ha
    (((sideInPiece D i s).continuous.isClosedEmbedding hb).isEmbedding)
    ((B.collar j).boundary_image.trans (same j))
  exact ⟨s, e, he⟩

/-- A prescribed cusp rim is a complete original seam in the time slice. A right-side
parametrization is converted to left-side coordinates using the original attaching map. -/
theorem cusp_rim_is_original_seam {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary (D.component i) h K δ) (j : Fin B.count) :
    ∃ (k : Fin D.boundary.count) (e : Torus ≃ₜ Torus),
      (sliceInclusion D i).comp (cuspRim B j) =
        (D.reconstructionAtlas.torusInPrime D.reconstruction k).comp (e : C(Torus, Torus)) := by
  obtain ⟨⟨⟨k, side⟩, own⟩, e, he⟩ := cusp_matches_side D i B j
  cases side
  · exact ⟨k, e, ContinuousMap.ext fun t => congrArg (sliceInclusion D i) (he t).symm⟩
  · refine ⟨k, e.trans (D.boundary.matching k).symm.toHomeomorph, ContinuousMap.ext fun t => ?_⟩
    have ht := congrArg (sliceInclusion D i) (he t).symm
    refine ht.trans (congrArg D.reconstruction.val ?_)
    exact ((congrArg (D.boundary.rightTorusMap k)
      ((D.boundary.matching k).apply_symm_apply (e t))).symm.trans
      (D.boundary.rightTorusMap_matching k ((D.boundary.matching k).symm (e t))))

/-- At every marked point, a cusp rim is π₁-injective in the original time slice
and in its own cut piece. Only the original cutting tori need be incompressible. -/
theorem cusp_rim_incompressible {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (inc : D.reconstructionAtlas.Incompressible D.reconstruction)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary (D.component i) h K δ) (j : Fin B.count) :
    (∀ t, Injective (FundamentalGroup.map ((sliceInclusion D i).comp (cuspRim B j)) t)) ∧
      ∀ t, Injective (FundamentalGroup.map (cuspRim B j) t) := by
  obtain ⟨k, e, he⟩ := cusp_rim_is_original_seam D i B j
  have ambient : ∀ t, Injective (FundamentalGroup.map ((sliceInclusion D i).comp (cuspRim B j)) t) := by
    rw [he]
    exact (GC.Topology.forall_injective_fundamentalGroup_map_comp_iff _ e).mpr (inc k)
  exact ⟨ambient, fun t => GC.Topology.injective_inner_of_composite _ _ t (ambient t)⟩


/-- The unpaired torus of the graph presentation, in the reconstructed thin piece. -/
def graphRim {W : CompactCarrier.{u}} (G : RawGraphPresentation W) (k : Fin G.externalCount) :
    C(Torus, W.Carrier) := ⟨G.external.torusMap k, (G.external.torusMap_smooth k).continuous⟩

/-- Replacing the cusp parametrization by the graph presentation's exterior parametrization
preserves injectivity in the time slice and in the cut piece, at every basepoint. -/
theorem graph_rim_incompressible {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (inc : D.reconstructionAtlas.Incompressible D.reconstruction)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary (D.component i) h K δ)
    (G : RawGraphPresentation (D.component i)) (j : Fin B.count) (k : Fin G.externalCount)
    (matched : range (G.external.torusMap k) = B.component j) :
    (∀ t, Injective (FundamentalGroup.map ((sliceInclusion D i).comp (graphRim G k)) t)) ∧
      ∀ t, Injective (FundamentalGroup.map (graphRim G k) t) := by
  obtain ⟨e, he, _⟩ := labelled_boundary_gluing B G j k matched
  have same : (graphRim G k).comp (e : C(Torus, Torus)) = cuspRim B j := by
    apply ContinuousMap.ext
    intro t
    exact (G.marked_collar k (e t, halfZero) (by change (0 : ℝ) < 1; norm_num)).symm.trans (he t)
  obtain ⟨ambient, piece⟩ := cusp_rim_incompressible D i inc B j
  rw [← same] at ambient piece
  exact ⟨(GC.Topology.forall_injective_fundamentalGroup_map_comp_iff _ e).mp ambient,
    (GC.Topology.forall_injective_fundamentalGroup_map_comp_iff _ e).mp piece⟩

/-- Once the cut metric is identified, each analytic cusp rim has a unique original
cut index and a unique C^(K+1) parametrization of that original seam. -/
theorem cusp_rim_unique_smooth_seam {M : ConnectedClosedOrientedManifold.{u} 3}
    (gM : SmoothRiemannianMetric (𝓡 3) M.Carrier) (D : TorusDecomposition M)
    (i : Fin D.components.count)
    {h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier}
    (induced : isInducedCutMetric gM D i h) {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary (D.component i) h K δ) (j : Fin B.count) :
    ∃! k : Fin D.boundary.count, ∃! e : Torus ≃ₘ^(K+1)⟮torusModel, torusModel⟯ Torus,
      ∀ t, D.reconstructionAtlas.torusInPrime D.reconstruction k (e t) =
        (sliceInclusion D i) (cuspRim B j t) := by
  obtain ⟨k, e, he⟩ := cusp_rim_is_original_seam D i B j
  let a : Torus → M.Carrier := cutPieceMap D i ∘ (cuspRim B j)
  let b := D.reconstructionAtlas.torusInPrime D.reconstruction k
  let c := D.reconstructionAtlas.primeSeam D.reconstruction k
  have hmatch (t : Torus) : b (e t) = a t := (congrArg (fun f : C(Torus, M.Carrier) => f t) he).symm
  have hz (t : Torus) : (t, (0 : ℝ)) ∈ c.source := by
    rw [show c.source = signedCollarSource from D.reconstructionAtlas.primeSeam_source D.reconstruction k]
    exact ⟨by norm_num, by norm_num⟩
  have hzero (t : Torus) : c (t, 0) = b t := D.reconstructionAtlas.primeSeam_zero D.reconstruction k t
  have to_chart (t : Torus) : c (e t, 0) = a t := (hzero _).trans (hmatch t)
  have read_chart (t : Torus) : c.symm (a t) = (e t, 0) := by
    rw [← to_chart]
    exact c.left_inv (hz _)
  have harim : ContMDiff torusModel (D.component i).model (K+1) (cuspRim B j) :=
    (B.collar j).boundary_param.1
  have ha : ContMDiff torusModel (𝓡 3) (K+1) a :=
    ((contMDiff_cutPieceMap D i).of_le (by simp)).comp harim
  have hcinv : ContMDiffOn (𝓡 3) signedCollarModel (K+1) c.symm c.target := c.symm.contMDiffOn.of_le (by simp)
  have coords := hcinv.comp_contMDiff ha
    (fun t => to_chart t ▸ c.map_source (hz (e t)))
  have smooth : ContMDiff torusModel torusModel (K+1) e := by
    convert contMDiff_fst.comp coords using 1
    exact funext fun t => (congrArg Prod.fst (read_chart t)).symm
  have hn : ((K : ℕ∞ω) + 1) ≠ 0 := by simp
  have inm (x : (D.component i).Carrier) :
      Injective (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) x) := by
    intro v w hvw
    apply sub_eq_zero.mp
    by_contra nonzero
    have positive := h.pos x (v-w) nonzero
    rw [induced, map_sub, hvw, sub_self] at positive
    simp at positive
  have hi (p : Torus) : (mfderiv torusModel torusModel e p).IsInvertible := by
    have cc := mfderiv_comp p ((contMDiff_cutPieceMap D i).mdifferentiableAt (by simp))
      (harim.mdifferentiableAt hn)
    have injA : Injective (mfderiv torusModel (𝓡 3) a p) := by
      rw [show a = cutPieceMap D i ∘ (cuspRim B j) from rfl, cc]
      exact (inm _).comp ((B.collar j).boundary_param.2.2.1 p)
    have hb := D.reconstructionAtlas.torusInPrime_smooth D.reconstruction k
    rw [← (funext hmatch : b ∘ e = a),
      mfderiv_comp p (hb.mdifferentiableAt (by simp)) (smooth.mdifferentiableAt hn)] at injA
    have inj : Injective (mfderiv torusModel torusModel e p) :=
      fun _ _ eq => injA (congrArg (mfderiv torusModel (𝓡 3) b (e p)) eq)
    have surj : Surjective (mfderiv torusModel torusModel e p) :=
      LinearMap.injective_iff_surjective.mp inj
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr surj), rfl⟩
  have inverse := DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
    (K+1) (by omega) e.toOpenPartialHomeomorph (by simpa using smooth.contMDiffOn) (fun p _ => hi p)
  have invSmooth : ContMDiff torusModel torusModel (K+1) e.symm := by
    apply contMDiffOn_univ.mp
    simpa using inverse
  let d : Torus ≃ₘ^(K+1)⟮torusModel, torusModel⟯ Torus := ⟨e.toEquiv, smooth, invSmooth⟩
  refine ⟨k, ⟨d, hmatch, fun f hf => Diffeomorph.ext fun t => ?_⟩, ?_⟩
  · apply (D.reconstructionAtlas.torusInPrime_isEmbedding D.reconstruction k).injective
    exact (hf t).trans (hmatch t).symm
  · rintro l ⟨d', hd', _⟩
    by_contra different
    have one : Torus := (1, 1)
    have equal : D.boundary.torusMap l (d' one) = D.boundary.torusMap k (e one) :=
      D.reconstruction.val.injective ((hd' one).trans (hmatch one).symm)
    exact (D.boundary.torusMap_pairwise_disjoint different).le_bot ⟨⟨_, equal⟩, ⟨_, rfl⟩⟩


open GC.Topology (TorusDecomposition)
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature

/-- The cusp metric comparison still measures the two vectors in the *original slice* after
applying its cut-piece reconstruction map. It uses the actual induced cut metric. -/
theorem cusp_metric_in_original_slice {M : ConnectedClosedOrientedManifold.{u} 3}
    (gM : SmoothRiemannianMetric (𝓡 3) M.Carrier) (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric gM D i h) {X : Set (D.component i).Carrier}
    {K : ℕ} {δ : ℝ} (E : CuspEmbedding (D.component i) h K δ X)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (v w : TangentSpace halfCollarModel p) :
    let f := cutPieceMap D i ∘ E.toFun
    |gM.inner (f p) (mfderiv halfCollarModel (𝓡 3) f p v) (mfderiv halfCollarModel (𝓡 3) f p w) -
      E.cusp.metric.inner p v w| ≤
      δ * Real.sqrt (E.cusp.metric.inner p v v) * Real.sqrt (E.cusp.metric.inner p w w) := by
  have hopen : IsOpen cuspDomain := isOpen_lt
    (contMDiff_halfSpaceOneCoordinate.continuous.comp continuous_snd) continuous_const
  have hd := (E.contMDiffOn.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have chain := mfderiv_comp p ((contMDiff_cutPieceMap D i).mdifferentiableAt (by simp)) hd
  dsimp only
  rw [chain]
  change |gM.inner _ (mfderiv _ _ (cutPieceMap D i) _ _) (mfderiv _ _ (cutPieceMap D i) _ _) -
    E.cusp.metric.inner p v w| ≤ _
  rw [← hind]
  exact E.abs_pullback_inner_sub_le hp v w

/-- A closed cut piece already fills the connected time-slice component. The original
decomposition then has exactly one piece, zero torus seams, and the cut-piece map is a
diffeomorphism onto the ambient component. -/
theorem closed_piece_fills_component {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (closed : (D.component i).model.boundary (D.component i).Carrier = ∅) :
    D.boundary.count = 0 ∧ D.components.count = 1 ∧
      ∃ e : (D.component i).Carrier ≃ₘ⟮(D.component i).model, 𝓡 3⟯ M.Carrier,
        ∀ x, e x = cutPieceMap D i x := by
  have onto := surjective_cutPieceMap_of_closed D i closed
  have covers (y : D.carrier.Carrier) : y ∈ D.components.piece i := by
    obtain ⟨x, hx⟩ := onto (D.reconstruction.val (D.boundary.quotientMap y))
    have same := D.boundary.interior_fiber_singleton (mem_interior_of_closed_cut_component D i closed x)
      (D.reconstruction.val.injective hx)
    exact same ▸ x.property
  have noCuts : D.boundary.count = 0 := by
    by_contra positive
    let k : Fin D.boundary.count := ⟨0, Nat.pos_of_ne_zero positive⟩
    let y := D.boundary.leftParam k (1, 1)
    have interior := mem_interior_of_closed_cut_component D i closed ⟨y.val, covers y.val⟩
    have boundary : y.val ∈ D.carrier.model.boundary D.carrier.Carrier := by
      rw [← D.boundary.iUnion_side]
      exact mem_iUnion.mpr ⟨(k, false), y.property⟩
    exact D.carrier.model.disjoint_interior_boundary.le_bot ⟨interior, boundary⟩
  have unique (j : Fin D.components.count) : i = j := by
    let := D.components.connected j
    let x : D.components.piece j := Classical.choice inferInstance
    by_contra different
    exact (D.components.disjoint different).le_bot ⟨covers x.val, x.property⟩
  have sub : Subsingleton (Fin D.components.count) := ⟨fun j k => (unique j).symm.trans (unique k)⟩
  have le := Fintype.card_le_one_iff_subsingleton.mpr sub
  rw [Fintype.card_fin] at le
  exact ⟨noCuts, by have := D.components.count_pos; omega,
    exists_diffeomorph_of_closed_cut_component M D i closed⟩

/-- The alternatives for one actual late cut component. The relative case retains the induced
metric, the volume and derivative tests, and the marked exterior tori. The exceptional
geometric alternative is confined to a *closed* component. -/
inductive RecognizedCutPiece {M : ConnectedClosedOrientedManifold.{u} 3}
    (gM : SmoothRiemannianMetric (𝓡 3) M.Carrier) (D : TorusDecomposition M)
    (K : ℕ) (A : ℝ → ℝ) (δ : ℝ) (i : Fin D.components.count) : Prop where
  | hyperbolic (geometry : D.carrier.InteriorGeometry (D.components.piece i))
      (type : isHyperbolicInteriorGeometry geometry)
  | relative (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
      (induced : isInducedCutMetric gM D i h) (B : NearlyCuspidalBoundary (D.component i) h K δ)
      (volume : boundaryVolumeCollapsed (D.component i) h δ)
      (derivatives : curvatureDerivativesControlled h K A δ)
      (G : RawGraphPresentation (D.component i)) (labels : Fin B.count ≃ Fin G.externalCount)
      (same : ∀ j, range (G.external.torusMap (labels j)) = B.component j)
      (points : ∀ j, ∃! e : Torus ≃ₘ^(K+1)⟮torusModel, torusModel⟯ Torus, ∀ t,
        G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap (labels j) (e t))) =
          (B.collar j).toFun (t, halfZero))
      (original_seams : ∀ j, ∃! k : Fin D.boundary.count,
        ∃! e : Torus ≃ₘ^(K+1)⟮torusModel, torusModel⟯ Torus, ∀ t,
          D.reconstructionAtlas.torusInPrime D.reconstruction k (e t) =
            (sliceInclusion D i) (cuspRim B j t))
      (boundary_injective : ∀ j, (∀ t, Injective (FundamentalGroup.map
        ((sliceInclusion D i).comp (graphRim G (labels j))) t)) ∧
        ∀ t, Injective (FundamentalGroup.map (graphRim G (labels j)) t))
  | closed (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
      (induced : isInducedCutMetric gM D i h)
      (boundary_empty : (D.component i).model.boundary (D.component i).Carrier = ∅)
      (whole : D.boundary.count = 0 ∧ D.components.count = 1 ∧
        ∃ e : (D.component i).Carrier ≃ₘ⟮(D.component i).model, 𝓡 3⟯ M.Carrier,
          ∀ x, e x = cutPieceMap D i x)
      (geometry : Nonempty (RawGraphPresentation (D.component i)) ∨
        ∃ structure' : GC.Geometry.GeometricStructure (D.component i).model (D.component i).Carrier,
          structure'.model = .spherical ∨ structure'.model = .sphericalProduct ∨ structure'.model = .euclidean)

private theorem recognize_cut_piece {M : ConnectedClosedOrientedManifold.{u} 3}
    {gM : SmoothRiemannianMetric (𝓡 3) M.Carrier} {D : TorusDecomposition M}
    {K : ℕ} {A : ℝ → ℝ} {δ : ℝ} {i : Fin D.components.count}
    (inc : D.reconstructionAtlas.Incompressible D.reconstruction)
    (piece : HyperbolicOrCollapsed gM D K A δ i)
    (classify : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier), staticCollapseHypotheses W g K A δ →
        Nonempty (RawGraphPresentation W) ∨ (W.model.boundary W.Carrier = ∅ ∧
          ∃ H : GC.Geometry.GeometricStructure W.model W.Carrier,
            H.model = .spherical ∨ H.model = .sphericalProduct ∨ H.model = .euclidean)) :
    RecognizedCutPiece gM D K A δ i := by
  have : ConnectedSpace (D.component i).Carrier := D.components.connected i
  cases piece with
  | hyperbolic geometry hmodel => exact .hyperbolic geometry hmodel
  | nonnegative h induced empty hsec =>
      exact .closed h induced empty (closed_piece_fills_component D i empty) (Or.inr
        (GC.Geometry.closed_nonnegative_sectional_classification_unconditional _ h empty hsec))
  | collapsed h induced tests =>
      obtain graph | exceptional := classify _ h tests
      · obtain closed | ⟨⟨B⟩, hv, hd⟩ := tests
        · exact .closed h induced closed.1 (closed_piece_fills_component D i closed.1) (Or.inl graph)
        · obtain ⟨G⟩ := graph
          obtain ⟨labels, same⟩ := G.external_matching B
          exact .relative h induced B hv hd G labels same
            (fun j => labelled_boundary_diffeomorphism B G j (labels j) (same j))
            (fun j => cusp_rim_unique_smooth_seam gM D i induced B j)
            (fun j => graph_rim_incompressible D i inc B G j (labels j) (same j))
      · exact .closed h induced exceptional.1 (closed_piece_fills_component D i exceptional.1) (Or.inr exceptional.2)

open GC.LongTime DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

/-- The observed metric before parabolic normalization, on the same connected component. -/
def physicalComponentMetric {P : OrientedThreeStage.{u}} {g : P.Metric} {T : ObservationTower P g}
    (s : RegularSlice T) (C : ConnectedComponents s.stage.Carrier) :
    SmoothRiemannianMetric (𝓡 3) (s.stage.toClosedOrientedManifold.component C).Carrier :=
  s.metric.restrictOpen (s.stage.toClosedOrientedManifold.componentOpen C)

/-- At the unscaled observation time t the model quadratic form is t times the normalized
cusp metric. The error in the bilinear metric estimate scales by the very same factor. -/
theorem physical_cusp_metric {P : OrientedThreeStage.{u}} {g : P.Metric} {T : ObservationTower P g}
    (s : RegularSlice T) (C : ConnectedComponents s.stage.Carrier)
    (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C))
    (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (induced : isInducedCutMetric (s.componentMetric C) D i h)
    {X : Set (D.component i).Carrier} {K : ℕ} {δ : ℝ} (E : CuspEmbedding (D.component i) h K δ X)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (v w : TangentSpace halfCollarModel p) :
    let f := cutPieceMap D i ∘ E.toFun
    let d := mfderiv halfCollarModel (𝓡 3) f p
    |(physicalComponentMetric s C).inner (f p) (d v) (d w) - s.time * E.cusp.metric.inner p v w| ≤
      s.time * (δ * Real.sqrt (E.cusp.metric.inner p v v) * Real.sqrt (E.cusp.metric.inner p w w)) := by
  have normalized := cusp_metric_in_original_slice (s.componentMetric C) D i h induced E hp v w
  dsimp only at normalized ⊢
  have scale (x : (s.stage.toClosedOrientedManifold.component C).Carrier) (a b : TangentSpace (𝓡 3) x) :
      (physicalComponentMetric s C).inner x a b = s.time * (s.componentMetric C).inner x a b := by
    have hscale : (s.componentMetric C).inner x a b =
        s.time⁻¹ * (physicalComponentMetric s C).inner x a b := rfl
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ s.positive.ne', one_mul]
  rw [scale, ← mul_sub, abs_mul, abs_of_pos s.positive]
  exact mul_le_mul_of_nonneg_left normalized s.positive.le


open GC.LongTime DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

/-- Apply the paper's *joint* threshold at its actual call site. The sequence of original
slices supplies A; that same threshold then chooses a late tail and the incompressible torus
cuts. Every genuine boundary piece returns its original cusp markings. -/
theorem marked_late_complements {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : 10 ≤ K) (tests : hasLateSequenceTests F K)
    (slices : ℕ → RegularSlice F.observation) (late : ∀ n : ℕ, (n : ℝ) < (slices n).time)
    (nonempty : ∀ n, Nonempty (slices n).stage.Carrier) :
    ∃ (A : ℝ → ℝ) (δ : ℝ) (N : ℕ),
      (∀ w : ℝ, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) ∧
      0 < δ ∧ δ < euclideanThreeUnitBallVolume ∧
      ∀ n ≥ N, ∀ C : ConnectedComponents (slices n).stage.Carrier,
        ∃ D : TorusDecomposition ((slices n).stage.toClosedOrientedManifold.component C),
          D.reconstructionAtlas.Incompressible D.reconstruction ∧
          ∀ i, RecognizedCutPiece ((slices n).componentMetric C) D K A δ i := by
  obtain ⟨A, hA, tail⟩ := tests slices late nonempty
  obtain ⟨δ, hδ, hupper, classify⟩ := exists_graph_threshold_disj_univ_UL.{u} K hK A hA
  obtain ⟨N, hN⟩ := tail δ hδ hupper
  refine ⟨A, δ, N, hA, hδ, hupper, fun n hn C => ?_⟩
  obtain ⟨D, ⟨pieces⟩, area⟩ := hN n hn C
  have inc := hasExteriorAreaObstructionAfter_iff.mp area.toObstruction
  exact ⟨D, inc, fun i => recognize_cut_piece inc (pieces i) classify⟩

/-- Classification of an observed regular slice with its original, incompressible torus family.
A and w are the derivative control and the static collapse threshold in that observation. -/
def HasMarkedSlice {P : OrientedThreeStage.{u}} {g : P.Metric} (F : GC.Interface.RawSurgery P g)
    (K : ℕ) (s : RegularSlice F.observation) : Prop :=
  ∃ (A : ℝ → ℝ) (w : ℝ), (∀ v, 0 < v → v < euclideanThreeUnitBallVolume → 0 < A v) ∧
    0 < w ∧ w < euclideanThreeUnitBallVolume ∧
    ∀ C : ConnectedComponents s.stage.Carrier,
      ∃ D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C),
        D.reconstructionAtlas.Incompressible D.reconstruction ∧
        ∀ i, RecognizedCutPiece (s.componentMetric C) D K A w i

private theorem eventually_marked_slices_of_tests {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : 10 ≤ K) (tests : hasLateSequenceTests F K) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T < s.time → Nonempty s.stage.Carrier →
      HasMarkedSlice F K s := by
  classical
  by_contra! fail
  have bad (j : ℕ) : ∃ s : RegularSlice F.observation,
      (j : ℝ) < s.time ∧ Nonempty s.stage.Carrier ∧ ¬ HasMarkedSlice F K s := fail j
  choose slices late nonempty missing using bad
  obtain ⟨A, w, N, hA, hw, hupper, hN⟩ := marked_late_complements F K hK tests slices late nonempty
  exact missing N ⟨A, w, hA, hw, hupper, hN N le_rfl⟩

/-- Either one finite observation has already become empty, with no subsequent surgery, or
there is a strictly increasing sequence of genuinely nonempty marked regular observations.
In the latter case the very same derivative control and collapse threshold work throughout. -/
theorem extinction_or_marked_sequence {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : 10 ≤ K) (tests : hasLateSequenceTests F K) :
    (∃ (a : ℝ) (_ha : 0 ≤ a), (∀ (b : ℝ) (hb : 0 ≤ b), a ≤ b →
      IsEmpty ((F.observation.observe b hb).stage (Fin.last (F.observation.observe b hb).eventCount)).Carrier) ∧
      ∀ s ∈ F.observation.eventTimes, s ≤ a) ∨
    ∃ (A : ℝ → ℝ) (w : ℝ) (slices : ℕ → RegularSlice F.observation),
      (∀ v, 0 < v → v < euclideanThreeUnitBallVolume → 0 < A v) ∧
      0 < w ∧ w < euclideanThreeUnitBallVolume ∧ StrictMono (fun j => (slices j).time) ∧
      ∀ j : ℕ, (j : ℝ) < (slices j).time ∧ Nonempty (slices j).stage.Carrier ∧
        ∀ C : ConnectedComponents (slices j).stage.Carrier,
          ∃ D : TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C),
            D.reconstructionAtlas.Incompressible D.reconstruction ∧
            ∀ i, RecognizedCutPiece ((slices j).componentMetric C) D K A w i := by
  classical
  obtain extinct | survive := GC.Surgery.late_nonempty_or_absorbing_empty F.observation
  · exact Or.inl extinct
  right
  have supply (b : ℝ) : ∃ s : RegularSlice F.observation, b < s.time ∧ Nonempty s.stage.Carrier := by
    obtain ⟨t, ht, hbt, regular, preceding, nonempty⟩ := survive b
    exact ⟨⟨t, ht, regular, preceding⟩, hbt, nonempty⟩
  choose pick later inhabited using supply
  let sequence : ℕ → RegularSlice F.observation := Nat.rec (pick 0)
    (fun j previous => pick (max ((j + 1 : ℕ) : ℝ) previous.time))
  have next (j : ℕ) : sequence (j+1) = pick (max ((j + 1 : ℕ) : ℝ) (sequence j).time) := rfl
  have grows : StrictMono (fun j => (sequence j).time) :=
    strictMono_nat_of_lt_succ fun j => by
      rw [next]
      exact (le_max_right _ _).trans_lt (later _)
  have beyond (j : ℕ) : (j : ℝ) < (sequence j).time := by
    cases j with
    | zero => simpa only [sequence, Nat.cast_zero, Nat.rec_zero] using later 0
    | succ j =>
      rw [next]
      exact (le_max_left _ _).trans_lt (later _)
  have hasPoints (j : ℕ) : Nonempty (sequence j).stage.Carrier := by
    cases j with
    | zero => exact inhabited 0
    | succ j => rw [next]; exact inhabited _
  obtain ⟨A, w, N, hA, hw, upper, recognized⟩ := marked_late_complements F K hK tests sequence beyond hasPoints
  refine ⟨A, w, fun j => sequence (N+j), hA, hw, upper, fun j k hjk => grows (by omega), ?_⟩
  intro j
  exact ⟨(by exact_mod_cast Nat.le_add_left j N : (j : ℝ) ≤ ((N+j : ℕ) : ℝ)).trans_lt (beyond _),
    hasPoints _, recognized _ (by omega)⟩

/-- One late time bound works for every later nonempty regular observation on this flow.
The input here is an enhanced surgery flow; the public thick-thin and disk-area proofs construct
the sequence tests needed by the intermediate theorem. -/
theorem eventually_marked_slices_of_enhanced {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : 20 ≤ K) (δ : ℝ → ℝ)
    (enhanced : Ch11.hasEnhancedAdmissibilityFull_C11F F δ)
    (decays : ∀ ε : ℝ, 0 < ε → ∃ T, ∀ t : ℝ, T < t → δ t < ε) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T < s.time → Nonempty s.stage.Carrier →
      HasMarkedSlice F K s := by
  exact eventually_marked_slices_of_tests F K (by omega)
    (hasLateSequenceTests_of_thick_thin_and_obstruction F K hK δ enhanced decays)

/-- Starting from the original stage and metric, the native surgery existence theorem supplies
a flow with decaying cutoffs. Every nonempty regular slice after some time has the marked
geometric decomposition, including the genuine relative collapse conclusion. -/
theorem exists_flow_with_marked_late_slices (P : OrientedThreeStage.{u}) (g : P.Metric)
    (K : ℕ) (hK : 20 ≤ K) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (T : ℝ),
      (∀ t : ℝ, 0 ≤ t → 0 < δ t ∧ δ t < 1) ∧ AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t, B < t → δ t < ε) ∧
      hasCommonNeckAccuracy F δ ∧ Ch11.hasEnhancedAdmissibilityFull_C11F F δ ∧
      ∀ s : RegularSlice F.observation,
        T < s.time → Nonempty s.stage.Carrier → HasMarkedSlice F K s := by
  classical
  obtain ⟨δ, F, hmono, hdec, enhanced⟩ := exists_surgery_with_decaying_accuracy_enhanced P g
  obtain ⟨profile⟩ := Ch11.hasAnalyticAdmissibility_of_full_C11F enhanced
  obtain ⟨T, good⟩ := eventually_marked_slices_of_enhanced F K hK δ enhanced hdec
  exact ⟨δ, F, T, profile.commonNeckAccuracy.bounds, hmono, hdec, profile.commonNeckAccuracy, enhanced, good⟩

/-- On the literal three-torus the surviving branch is forced. For any initial metric the
flow has a common collapse threshold along a strictly increasing sequence of regular slices.
Every one of their components has an actual classified cut piece. -/
theorem exists_marked_sequence_on_three_torus
    (g : (ThreeTorusSurvival.stage ThreeTorusSurvival.productThreeTorus).Metric)
    (K : ℕ) (hK : 20 ≤ K) :
    ∃ (F : GC.Interface.RawSurgery (ThreeTorusSurvival.stage ThreeTorusSurvival.productThreeTorus) g)
      (T : ℝ) (A : ℝ → ℝ) (w : ℝ) (slices : ℕ → RegularSlice F.observation),
      (∀ b (hb : 0 ≤ b), Nonempty ((F.observation.observe b hb).stage
        (Fin.last (F.observation.observe b hb).eventCount)).Carrier) ∧
      (∀ s : RegularSlice F.observation, T < s.time → HasMarkedSlice F K s) ∧
      (∀ v, 0 < v → v < euclideanThreeUnitBallVolume → 0 < A v) ∧
      0 < w ∧ w < euclideanThreeUnitBallVolume ∧ StrictMono (fun j => (slices j).time) ∧
      ∀ j : ℕ, (j : ℝ) < (slices j).time ∧ Nonempty (slices j).stage.Carrier ∧
        ∀ C : ConnectedComponents (slices j).stage.Carrier,
          ∃ D : TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C),
            D.reconstructionAtlas.Incompressible D.reconstruction ∧
            (∃ i, RecognizedCutPiece ((slices j).componentMetric C) D K A w i) ∧
            ∀ i, RecognizedCutPiece ((slices j).componentMetric C) D K A w i := by
  obtain ⟨δ,F,T,_bounds,_antitone,decays,_accuracy,enhanced,late⟩ :=
    exists_flow_with_marked_late_slices _ g K hK
  have inhabited := ThreeTorusSurvival.every_observation_nonempty
    ThreeTorusSurvival.productThreeTorus (Homeomorph.refl ThreeTorusSurvival.TorusThree) F
  have tests := hasLateSequenceTests_of_thick_thin_and_obstruction F K hK δ enhanced decays
  rcases extinction_or_marked_sequence F K (by omega) tests with extinct | survive
  · obtain ⟨a,ha,empties,_past⟩ := extinct
    exact ((not_nonempty_iff.mpr (empties a ha le_rfl)) (inhabited a ha)).elim
  · obtain ⟨A,w,slices,hA,hw,hupper,hmono,all⟩ := survive
    refine ⟨F,T,A,w,slices,inhabited,?_,hA,hw,hupper,hmono,?_⟩
    · exact fun s hs => late s hs (inhabited s.time s.positive.le)
    · intro j
      obtain ⟨time,points,marked⟩ := all j
      refine ⟨time,points,?_⟩
      intro C
      obtain ⟨D,injective,pieces⟩ := marked C
      exact ⟨D,injective,⟨⟨0,D.components.count_pos⟩,pieces _⟩,pieces⟩

section PeripheralObservation

/-- Start with a π₁-injective torus in the original manifold. The surgery flow obtained
from its metric admits, on every sufficiently late regular slice, an actual component C
together with both its marked geometric decomposition and a continuous peripheral torus map.
The induced map returns to the *specified* original homomorphism under a split group inclusion.
The torus map into C and the tori along which C is cut are separate witnesses. -/
theorem geometric_component_with_original_torus
    (M : ConnectedClosedOrientedManifold.{u} 3) (p : GC.Endpoint.Torus)
    (original : C(GC.Endpoint.Torus,M.Carrier)) (inc : Injective (FundamentalGroup.map original p))
    (g : (TorusObstruction.stage M).Metric) (K : ℕ) (hK : 20 ≤ K) :
    ∃ (F : GC.Interface.RawSurgery (TorusObstruction.stage M) g) (T : ℝ),
      ∀ s : RegularSlice F.observation, T < s.time →
        ∃ (A : ℝ → ℝ) (w : ℝ) (C : ConnectedComponents s.stage.Carrier)
          (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C))
          (x : (s.stage.toClosedOrientedManifold.component C).Carrier)
          (v : C(GC.Endpoint.Torus,(s.stage.toClosedOrientedManifold.component C).Carrier)) (based : v p = x)
          (back : FundamentalGroup (s.stage.toClosedOrientedManifold.component C).Carrier x →*
            FundamentalGroup M.Carrier (original p))
          (retract : FundamentalGroup M.Carrier (original p) →*
            FundamentalGroup (s.stage.toClosedOrientedManifold.component C).Carrier x),
          (∀ h, retract (back h) = h) ∧ back.comp (FundamentalGroup.mapOfEq v based) = FundamentalGroup.map original p ∧
          Injective (FundamentalGroup.map v p) ∧ ¬ isPoincareStandard (s.stage.toClosedOrientedManifold.component C).Carrier ∧
          (∀ μ, 0 < μ → μ < euclideanThreeUnitBallVolume → 0 < A μ) ∧ 0 < w ∧ w < euclideanThreeUnitBallVolume ∧
          D.reconstructionAtlas.Incompressible D.reconstruction ∧
          (∃ i, RecognizedCutPiece (s.componentMetric C) D K A w i) ∧
          ∀ i, RecognizedCutPiece (s.componentMetric C) D K A w i := by
  obtain ⟨_δ,F,T,_bounds,_mono,_decays,_accuracy,_enhanced,late⟩ :=
    exists_flow_with_marked_late_slices (TorusObstruction.stage M) g K hK
  refine ⟨F,T,?_⟩
  intro s later
  obtain ⟨C,x,⟨mark⟩⟩ := MarkedTorusTransport.original_torus_factors_through_observation M p (original p)
    (FundamentalGroup.map original p) inc F s.time s.positive.le
  obtain ⟨A,w,hA,hw,hu,classifies⟩ := late s later ⟨x.val⟩
  obtain ⟨D,indecomp,pieces⟩ := classifies C
  have hj := mark.inner_injective inc
  obtain ⟨v,based,realizes,hv⟩ := TorusMapRealization.realize_injective_torus_map p x mark.inner hj
  refine ⟨A,w,C,D,x,v,based,mark.inclusion,mark.retraction,mark.retracts,?_,hv,
    TorusObstruction.torus_subgroup_excludes_standard _ p x mark.inner hj,hA,hw,hu,indecomp,
    ⟨⟨0,D.components.count_pos⟩,pieces _⟩,pieces⟩
  rw [realizes]
  exact MonoidHom.ext mark.agrees

end PeripheralObservation

#print axioms GC.LongTime.exists_surgery_with_late_sequence_tests
#print axioms cusp_rim_is_original_seam
#print axioms cusp_rim_unique_smooth_seam
#print axioms cusp_rim_incompressible
#print axioms graph_rim_incompressible
#print axioms cusp_metric_in_original_slice
#print axioms physical_cusp_metric
#print axioms closed_piece_fills_component
#print axioms marked_late_complements
#print axioms extinction_or_marked_sequence
#print axioms eventually_marked_slices_of_enhanced
#print axioms exists_flow_with_marked_late_slices
#print axioms exists_marked_sequence_on_three_torus
#print axioms geometric_component_with_original_torus
end RicciFlow.Geometrization.CollapseBoundary
