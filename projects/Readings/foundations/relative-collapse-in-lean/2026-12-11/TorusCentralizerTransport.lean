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

end RicciFlow.Geometrization.TorusObstruction
end

section CentralizerTransport
noncomputable section
open Function DifferentialGeometry DifferentialGeometry.Topology Set
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open RicciFlow.Geometrization.TorusObstruction
open scoped Manifold ContDiff ContinuousMap
universe u v w z
namespace RicciFlow.Geometrization.CentralizerTransport

/-- A specified subgroup homomorphism f factors through a split inclusion of H into
the original group. All maps are at the indicated basepoints. -/
structure TrackedFactor {A : Type u} [Group A] {G : Type v} [Group G] (f : A →* G)
    (H : Type w) [Group H] where
  inner : A →* H
  inclusion : H →* G
  retraction : G →* H
  retracts : ∀ h, retraction (inclusion h) = h
  agrees : ∀ a, inclusion (inner a) = f a
  /-- A conjugating word that relates two nonidentity elements of the factor lies in it. -/
  conjugator : ∀ {a b : H} {g : G}, a ≠ 1 → g⁻¹ * inclusion a * g = inclusion b → ∃ j, inclusion j = g

namespace TrackedFactor
variable {A : Type u} [Group A] {G : Type v} [Group G] {f : A →* G}
  {H : Type w} [Group H] {J : Type z} [Group J]

theorem inner_injective (m : TrackedFactor f H) (inj : Injective f) : Injective m.inner := by
  intro x y eqn
  apply inj
  rw [← m.agrees x,← m.agrees y,eqn]

theorem inclusion_injective (m : TrackedFactor f H) : Injective m.inclusion :=
  LeftInverse.injective m.retracts

def initial (f : A →* G) : TrackedFactor f G :=
  ⟨f,MonoidHom.id _,MonoidHom.id _,fun _ => rfl,fun _ => rfl,fun {_ _ g} _ _ => ⟨g,rfl⟩⟩

def through (m : TrackedFactor f H) (n : TrackedFactor m.inner J) : TrackedFactor f J where
  inner := n.inner
  inclusion := m.inclusion.comp n.inclusion
  retraction := n.retraction.comp m.retraction
  retracts := fun x => by change n.retraction (m.retraction (m.inclusion (n.inclusion x))) = x; rw [m.retracts,n.retracts]
  agrees := fun x => by change m.inclusion (n.inclusion (n.inner x)) = f x; rw [n.agrees,m.agrees]
  conjugator := by
    intro a b g ha eqn
    have hin : n.inclusion a ≠ 1 := fun he => ha (n.inclusion_injective (he.trans (map_one n.inclusion).symm))
    obtain ⟨j,hj⟩ := m.conjugator hin eqn
    subst g
    have localEq : j⁻¹ * n.inclusion a * j = n.inclusion b := m.inclusion_injective (by
      simpa only [map_mul,map_inv,MonoidHom.comp_apply] using eqn)
    obtain ⟨k,hk⟩ := n.conjugator ha localEq
    exact ⟨k,congrArg m.inclusion hk⟩

def changeGroup (m : TrackedFactor f H) (e : H ≃* J) : TrackedFactor f J :=
  m.through ⟨e.toMonoidHom.comp m.inner,e.symm.toMonoidHom,e.toMonoidHom,
    e.apply_symm_apply,fun a => e.symm_apply_apply (m.inner a),fun {_ _ g} _ _ => ⟨e g,e.symm_apply_apply g⟩⟩

end TrackedFactor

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
    (inj : Injective f) : ∃ i, Nonempty (TrackedFactor f (G i)) := by
  classical
  obtain ⟨i,g,j,_hj,same⟩ := identify_torus_subgroup_in_one_factor G p f inj
  let conj := MulAut.conj g
  let lift := conj.toMonoidHom.comp (Monoid.CoprodI.of : G i →* Monoid.CoprodI G)
  let drop := (projectTo G i).comp conj.symm.toMonoidHom
  refine ⟨i,⟨⟨j,lift,drop,?_,?_,?_⟩⟩⟩
  · intro a
    change projectTo G i (conj.symm (conj (Monoid.CoprodI.of a))) = a
    rw [conj.symm_apply_apply,projectTo_of]
  · intro a
    change g * Monoid.CoprodI.of (j a) * g⁻¹ = f a
    rw [same]
    group

  · intro a b h ha eqn
    have he := congrArg conj.symm eqn
    change conj.symm (h⁻¹ * conj (Monoid.CoprodI.of a) * h) = conj.symm (conj (Monoid.CoprodI.of b)) at he
    simp only [map_mul,map_inv,conj.symm_apply_apply] at he
    obtain ⟨y,hy⟩ := GC.Group.coprodI_mem_range_of_of_conj_eq ha he
    exact ⟨y,(congrArg conj hy).trans (conj.apply_symm_apply h)⟩

section History
variable {p : GC.Endpoint.Torus} {G₀ : Type v} [Group G₀] (original : FundamentalGroup GC.Endpoint.Torus p →* G₀)

private def Misses (Q : ConnectedClosedOrientedManifold.{u} 3) :=
  ∀ x : Q.Carrier, ¬ Nonempty (TrackedFactor original (FundamentalGroup Q.Carrier x))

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
      Nonempty (TrackedFactor original (FundamentalGroup (N.component C).Carrier x)) := by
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
  apply ((all_miss_iff original M).mp ?_) q ⟨TrackedFactor.initial original⟩
  simpa only [OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold] using hM

/-- The surviving centralizer maps *onto* the original centralizer for every
nonidentity slope of the specified incoming peripheral torus. -/
theorem centralizer_image {A : Type u} [Group A] {H : Type v} [Group H]
    {G : Type w} [Group G] {original : A →* G} (record : TrackedFactor original H)
    (hinj : Injective original) {z : A} (hz : z ≠ 1) :
    (Subgroup.centralizer {record.inner z}).map record.inclusion = Subgroup.centralizer {original z} := by
  apply le_antisymm
  · rintro g ⟨y,hy,rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← record.agrees z,← map_mul,← map_mul,Subgroup.mem_centralizer_singleton_iff.mp hy]
  · intro g hg
    have nontriv : record.inner z ≠ 1 := fun he => hz ((record.inner_injective hinj) (he.trans (map_one _).symm))
    have comm := Subgroup.mem_centralizer_singleton_iff.mp hg
    have conjugated : g⁻¹ * record.inclusion (record.inner z) * g = record.inclusion (record.inner z) := by
      rw [record.agrees]
      calc
        g⁻¹ * original z * g = g⁻¹ * (original z * g) := mul_assoc _ _ _
        _ = g⁻¹ * (g * original z) := congrArg ((g⁻¹) * ·) comm.symm
        _ = original z := inv_mul_cancel_left _ _
    obtain ⟨y,hy⟩ := record.conjugator nontriv conjugated
    refine ⟨y,Subgroup.mem_centralizer_singleton_iff.mpr (record.inclusion_injective ?_),hy⟩
    rw [map_mul,map_mul,hy,record.agrees,comm]

/-- In one and the same observed component all nonidentity slopes retain exactly their
original centralizers. Inclusion and retraction still recover the originally specified
peripheral homomorphism on every loop. -/
theorem all_peripheral_centralizers_at_observation (M : ConnectedClosedOrientedManifold.{u} 3)
    (p : GC.Endpoint.Torus) (q : M.Carrier)
    (original : FundamentalGroup GC.Endpoint.Torus p →* FundamentalGroup M.Carrier q) (hinj : Injective original)
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (t : ℝ) (ht : 0 ≤ t) :
    let H := F.observation.observe t ht
    let N := (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold
    ∃ (C : ConnectedComponents N.Carrier) (x : (N.component C).Carrier)
      (record : TrackedFactor original (FundamentalGroup (N.component C).Carrier x)),
      ∀ z, z ≠ 1 → (Subgroup.centralizer {record.inner z}).map record.inclusion = Subgroup.centralizer {original z} := by
  obtain ⟨C,x,⟨record⟩⟩ := original_torus_factors_through_observation M p q original hinj F t ht
  exact ⟨C,x,record,fun _ hz => centralizer_image record hinj hz⟩

#print axioms centralizer_image
#print axioms all_peripheral_centralizers_at_observation

#print axioms original_torus_factors_through_observation

#print axioms torus_factors_by_split_inclusion
end RicciFlow.Geometrization.CentralizerTransport
end
end CentralizerTransport
