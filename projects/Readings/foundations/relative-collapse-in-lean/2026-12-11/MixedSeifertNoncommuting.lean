/- The lifted vertical period and the two small rim circles. The section TwoPunctures
constructs the two explicit surface loops and proves they do not commute. The last theorem
transports this pair into an actual observed surgery component. This file includes all
book dependencies for independent checking at the cited DifferentialGeometry revision. -/
/-
Ricci Flow Stacks Project. Central fiber and the full group of the marked Seifert side.
The collared-cover argument uses the open-cover construction in the DifferentialGeometry
paper revision, Topology/FundamentalGroup/CollaredClosedCover.lean, extended from
the interface group to an entire side. The adapted covering argument below retains
its attribution and Apache license. Pin bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
-/
import DifferentialGeometry.Topology.FundamentalGroup.CircleLoopGenerator
import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Incompressibility
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.PushoutI
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Topology.Homotopy.Lifting
import DifferentialGeometry.Topology.FundamentalGroup.ConnectedComponent
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import Mathlib.GroupTheory.GroupAction.FixedPoints
import DifferentialGeometry.Topology.FundamentalGroup.CollaredClosedCover
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionReconstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.RawHistory
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteCoprodSupport
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeRegions
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Gluing
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Sides
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree

/-
Ricci Flow Stacks Project. The common torus in Figures 1.7 and 1.8.
The covering-square proof is adapted from the DifferentialGeometry contributors' Apache-2.0
source at bafefb7ce5ce7e40417641d67e6e95727b7bba1f, with attribution and license below.
The remaining sections are new book material.
Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e,
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
-/

/-! A concrete incompressible torus from the product rim, the cusp covering and van Kampen. -/

/- The two boundary generators in the free-group and surface-bundle models. -/
section

namespace RicciFlow.Geometrization.MixedPrimeTorus

universe u

abbrev Winding := Multiplicative ℤ
abbrev Slopes := Winding × Winding
abbrev SurfaceGroup := FreeGroup Bool

/-- The oriented sides of the punctured square read in order. -/
def boundaryWord : SurfaceGroup :=
  FreeGroup.of false * FreeGroup.of true * (FreeGroup.of false)⁻¹ * (FreeGroup.of true)⁻¹

theorem boundaryWord_ne_one : boundaryWord ≠ 1 := by decide

/-- Distinct signed windings about the puncture remain distinct in the free group. -/
theorem boundaryPowers_injective : Function.Injective (zpowersHom SurfaceGroup boundaryWord) := by
  have hi : Function.Injective (fun m : ℤ => boundaryWord ^ m) :=
    injective_zpow_iff_not_isOfFinOrder.mpr fun h => boundaryWord_ne_one
      ((isOfFinOrder_iff_eq_one _).mp h)
  exact hi.comp Multiplicative.toAdd.injective

/-- In the surface product, the boundary loop and the circle fiber are independent. -/
def surfaceProductPeripheral : Slopes →* SurfaceGroup × Winding :=
  (zpowersHom SurfaceGroup boundaryWord).prodMap (MonoidHom.id Winding)

theorem surfaceProductPeripheral_injective : Function.Injective surfaceProductPeripheral := by
  intro x y h
  exact Prod.ext (boundaryPowers_injective (congrArg Prod.fst h))
    (congrArg (fun z : SurfaceGroup × Winding => z.2) h)

/-- In a surface mapping torus, boundary winding lies in the surface group; winding in
the base circle is the second component. A boundary-fixing action makes this a homomorphism. -/
def mappingTorusPeripheral (φ : Winding →* MulAut SurfaceGroup)
    (hfix : ∀ n, φ n boundaryWord = boundaryWord) : Slopes →* SurfaceGroup ⋊[φ] Winding where
  toFun p := ⟨boundaryWord ^ p.1.toAdd, p.2⟩
  map_one' := SemidirectProduct.ext (zpow_zero _) rfl
  map_mul' p q := by
    apply SemidirectProduct.ext
    · change boundaryWord ^ (p.1.toAdd + q.1.toAdd) =
      boundaryWord ^ p.1.toAdd * φ p.2 (boundaryWord ^ q.1.toAdd)
      rw [zpow_add, map_zpow, hfix]
    · rfl

theorem mappingTorusPeripheral_injective (φ : Winding →* MulAut SurfaceGroup)
    (hfix : ∀ n, φ n boundaryWord = boundaryWord) :
    Function.Injective (mappingTorusPeripheral φ hfix) := by
  intro x y h
  exact Prod.ext (boundaryPowers_injective (congrArg SemidirectProduct.left h))
    (congrArg SemidirectProduct.right h)

/-- The two images of the same interface group in the topological amalgam. -/
def twoPeripheralGroups (H G : Type u) : Bool → Type u :=
  fun b => bif b then H else G

instance twoPeripheralGroupsGroup (H G : Type u) [Group H] [Group G] (b : Bool) :
    Group (twoPeripheralGroups H G b) := by cases b <;> assumption

def peripheralDiagram {H G : Type u} [Group H] [Group G]
    (h : Slopes →* H) (g : Slopes →* G) (e : Slopes ≃* Slopes) :
    (b : Bool) → Slopes →* twoPeripheralGroups H G b
  | false => g
  | true => h.comp e.toMonoidHom

/-- An arbitrary boundary isomorphism preserves the entire common subgroup in the amalgam. -/
theorem interface_injective {H G : Type u} [Group H] [Group G]
    (h : Slopes →* H) (g : Slopes →* G) (e : Slopes ≃* Slopes)
    (hh : Function.Injective h) (hg : Function.Injective g) :
    Function.Injective (Monoid.PushoutI.base (peripheralDiagram h g e)) := by
  apply Monoid.PushoutI.base_injective
  intro b
  cases b with
  | false => exact hg
  | true => exact hh.comp e.injective

/-- The classes with coordinates (2,1) and (1,2) have the same, nonidentity image
on opposite sides of the meridian–longitude interchange. -/
theorem slope_two_one {H : Type} [Group H] (cusp : Slopes →* H)
    (hinj : Function.Injective cusp) :
    let d := peripheralDiagram cusp surfaceProductPeripheral MulEquiv.prodComm
    let x : Slopes := (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)
    let y : Slopes := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 2)
    Monoid.PushoutI.of (φ := d) false (surfaceProductPeripheral x) =
      Monoid.PushoutI.of (φ := d) true (cusp y) ∧
      Monoid.PushoutI.of (φ := d) false (surfaceProductPeripheral x) ≠ 1 := by
  intro d x y
  have hG := Monoid.PushoutI.of_apply_eq_base d false x
  have hH := Monoid.PushoutI.of_apply_eq_base d true x
  refine ⟨hG.trans hH.symm, ?_⟩
  have hx : x ≠ 1 := by decide
  intro hf
  exact hx (interface_injective cusp surfaceProductPeripheral _ hinj
    surfaceProductPeripheral_injective ((hG.symm.trans hf).trans (map_one _).symm))

/-- An explicit meridian–longitude interchange, with either signed winding allowed. -/
theorem swap_preserves_all_slopes (φ : Winding →* MulAut SurfaceGroup)
    (hfix : ∀ n, φ n boundaryWord = boundaryWord) :
    Function.Injective (Monoid.PushoutI.base (peripheralDiagram (mappingTorusPeripheral φ hfix)
      surfaceProductPeripheral MulEquiv.prodComm)) :=
  interface_injective _ _ _ (mappingTorusPeripheral_injective φ hfix)
    surfaceProductPeripheral_injective

end RicciFlow.Geometrization.MixedPrimeTorus

end

/- Adapted from `DifferentialGeometry.Topology.Covering.FundamentalGroup.CoveringSquareInjective` at bafefb7ce5ce7e40417641d67e6e95727b7bba1f for the book's 10ddf1ae pin. -/
section

set_option autoImplicit false

open scoped unitInterval

namespace RicciFlow.Geometrization.MixedPrimeTorus

open DifferentialGeometry.Topology

theorem fundamentalGroup_map_injective_of_covering_square
    {L T E H : Type*} [TopologicalSpace L] [TopologicalSpace T]
    [TopologicalSpace E] [TopologicalSpace H]
    (q : C(L, T)) (p : C(E, H)) (i : C(T, H)) (j : C(L, E))
    (hq : IsCoveringMap q) (hp : IsCoveringMap p)
    (comm : ∀ z, p (j z) = i (q z)) (hj : Function.Injective j)
    (s : L) [SimplyConnectedSpace (connectedComponent s)] :
    Function.Injective (FundamentalGroup.map i (q s)) := by
  refine (injective_iff_map_eq_one (FundamentalGroup.map i (q s))).mpr ?_
  intro a
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  intro ha
  obtain ⟨Γ, hΓq, hΓ0⟩ := hq.exists_path_lifts γ s γ.source
  have hΓt (t : I) : q (Γ t) = γ t := congrFun hΓq t
  have hnull : (γ.map (map_continuous i)).Homotopic (Path.refl (i (q s))) :=
    Path.Homotopic.Quotient.eq.mp ha
  have hstart : (γ.map (map_continuous i)).toContinuousMap 0 = p (j s) :=
    (DFunLike.congr_arg i γ.source).trans (comm s).symm
  have hx : i (q s) = p (j s) := (comm s).symm
  have hend :
      hp.liftPath (γ.map (map_continuous i)).toContinuousMap (j s) hstart 1 = j s :=
    (hp.liftPath_apply_one_eq_of_homotopicRel hnull (j s) hstart hx).trans
      (DFunLike.congr_fun (hp.liftPath_const hx) 1)
  have hlift : j.comp Γ =
      hp.liftPath (γ.map (map_continuous i)).toContinuousMap (j s) hstart := by
    refine (hp.eq_liftPath_iff' hstart).mpr ⟨?_, ?_⟩
    · funext t
      exact (comm (Γ t)).trans (DFunLike.congr_arg i (hΓt t))
    · exact DFunLike.congr_arg j hΓ0
  have hjΓ : j (Γ 1) = j s := (DFunLike.congr_fun hlift 1).trans hend
  have hΓ1 : Γ 1 = s := hj hjΓ
  let δ : Path s s := ⟨Γ, hΓ0, hΓ1⟩
  have hδq : δ.map (map_continuous q) = γ := by
    ext t
    exact hΓt t
  have hsub : Subsingleton (FundamentalGroup L s) :=
    subsingleton_fundamentalGroup_of_simplyConnected_connectedComponent s
  have hδ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = 1 :=
    @Subsingleton.elim _ hsub _ _
  have hmap : FundamentalGroup.map q s
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
    congrArg Path.Homotopic.Quotient.mk hδq
  exact hmap.symm.trans ((congrArg (FundamentalGroup.map q s) hδ).trans
    (map_one (FundamentalGroup.map q s)))

theorem fundamentalGroup_subtype_map_injective_of_covering_preimage
    {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    (p : C(E, H)) (hp : IsCoveringMap p) (T : Set H)
    (s : p ⁻¹' T) [SimplyConnectedSpace (connectedComponent s)] :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T, H)) ⟨p s, s.property⟩) :=
  fundamentalGroup_map_injective_of_covering_square
    (⟨T.restrictPreimage p, (map_continuous p).restrictPreimage⟩ : C(p ⁻¹' T, T)) p
    ⟨Subtype.val, continuous_subtype_val⟩ ⟨Subtype.val, continuous_subtype_val⟩
    (hp.restrictPreimage T) hp (fun _ => rfl) Subtype.val_injective s

end RicciFlow.Geometrization.MixedPrimeTorus

end

/- The actual covering and winding coordinates of a horosphere modulo translations. -/
section

namespace RicciFlow.Geometrization.MixedPrimeTorus

open Set

abbrev Plane := ℝ × ℝ
/-- Coordinates (horizontal position, logarithm of positive height). -/
abbrev UpperHalfSpace := Plane × ℝ

/-- Coordinates on a horosphere quotient obtained from the deck group of its plane covering.
A marking is a basis of the translation lattice itself. -/
noncomputable def horosphereWindings (Λ : AddSubgroup Plane) (hΛ : IsDiscrete (Λ : Set Plane))
    (basis : Λ ≃+ ℤ × ℤ) (z : Plane) :
    FundamentalGroup (Plane ⧸ Λ) (QuotientAddGroup.mk z) ≃* Slopes :=
  ((Λ.isAddQuotientCoveringMap_of_comm hΛ).fundamentalGroupEquiv
    (⟨z, rfl⟩ : (QuotientAddGroup.mk (s := Λ)) ⁻¹' {QuotientAddGroup.mk z})).trans
      (MulOpposite.opMulEquiv.symm.trans (basis.toMultiplicative.trans
        (MulEquiv.prodMultiplicative ℤ ℤ)))

/-- For a genuine covering of the ambient hyperbolic manifold in upper half-space
coordinates, a horizontal horosphere embeds upstairs. Covering homotopy detects
every loop in its quotient by a discrete translation subgroup. -/
theorem horosphereInclusion_injective {H : Type*} [TopologicalSpace H]
    (Λ : AddSubgroup Plane) (hΛ : IsDiscrete (Λ : Set Plane))
    (p : C(UpperHalfSpace, H)) (hp : IsCoveringMap p)
    (level : ℝ) (i : C(Plane ⧸ Λ, H))
    (hlevel : ∀ v, p (v, level) = i (QuotientAddGroup.mk v)) (z : Plane) :
    Function.Injective (FundamentalGroup.map i (QuotientAddGroup.mk z)) := by
  let q : C(Plane, Plane ⧸ Λ) := ⟨_, QuotientAddGroup.continuous_mk⟩
  let j : C(Plane, UpperHalfSpace) := ⟨fun v => (v, level), continuous_id.prodMk continuous_const⟩
  have : SimplyConnectedSpace (connectedComponent z) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact (Homeomorph.Set.univ Plane).toHomotopyEquiv.simplyConnectedSpace
  exact fundamentalGroup_map_injective_of_covering_square q p i j
    (Λ.isAddQuotientCoveringMap_of_comm hΛ).isCoveringMap hp hlevel
    (fun _ _ h => congrArg Prod.fst h) z

/-- Every pair of signed windings is detected after inclusion into the hyperbolic manifold. -/
theorem cuspLattice_injective {H : Type*} [TopologicalSpace H]
    (Λ : AddSubgroup Plane) (hΛ : IsDiscrete (Λ : Set Plane)) (basis : Λ ≃+ ℤ × ℤ)
    (p : C(UpperHalfSpace, H)) (hp : IsCoveringMap p)
    (level : ℝ) (i : C(Plane ⧸ Λ, H))
    (hlevel : ∀ v, p (v, level) = i (QuotientAddGroup.mk v)) (z : Plane) :
    Function.Injective ((FundamentalGroup.map i (QuotientAddGroup.mk z)).comp
      (horosphereWindings Λ hΛ basis z).symm.toMonoidHom) :=
  (horosphereInclusion_injective Λ hΛ p hp level i hlevel z).comp
    (horosphereWindings Λ hΛ basis z).symm.injective

end RicciFlow.Geometrization.MixedPrimeTorus

end

/- An explicit boundary-fixing monodromy with figure-eight homology matrix. -/
section

namespace RicciFlow.Geometrization.MixedPrimeTorus

private abbrev a : SurfaceGroup := FreeGroup.of false
private abbrev b : SurfaceGroup := FreeGroup.of true

/-- The two elementary twists (in opposite twist senses) giving trace three. -/
private def twistWord (axis backwards : Bool) : SurfaceGroup →* SurfaceGroup :=
  FreeGroup.lift fun i =>
    if axis then (if i then b else a * (if backwards then b⁻¹ else b))
    else (if i then b * (if backwards then a⁻¹ else a) else a)

private theorem twists_cancel (axis backwards : Bool) :
    (twistWord axis (!backwards)).comp (twistWord axis backwards) = MonoidHom.id _ := by
  apply FreeGroup.lift.symm.injective
  funext i
  change twistWord axis (!backwards) (twistWord axis backwards (FreeGroup.of i)) = FreeGroup.of i
  cases axis <;> cases backwards <;> cases i <;> simp [twistWord, a, b, mul_assoc]

private def twist (axis : Bool) : MulAut SurfaceGroup :=
  { twistWord axis false with
    invFun := twistWord axis true
    left_inv := DFunLike.congr_fun (twists_cancel axis false)
    right_inv := DFunLike.congr_fun (twists_cancel axis true) }

/-- Compose b ↦ ba with a ↦ ab. Both fix the based commutator. -/
def figureEightMonodromy : MulAut SurfaceGroup := (twist true).trans (twist false)

theorem figureEightMonodromy_on_generators :
    figureEightMonodromy a = a * (b * a) ∧ figureEightMonodromy b = b * a := by
  change (twistWord false false) (twistWord true false a) = _ ∧
    (twistWord false false) (twistWord true false b) = _
  simp [twistWord, a, b]

theorem figureEightMonodromy_fixes_boundary : figureEightMonodromy boundaryWord = boundaryWord := by
  change figureEightMonodromy (a * b * a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹
  simp only [map_mul, map_inv, figureEightMonodromy_on_generators.1,
    figureEightMonodromy_on_generators.2]
  group

/-- The specified section gives the longitude/section basis in the mapping torus. -/
def figureEightAction : Winding →* MulAut SurfaceGroup :=
  zpowersHom (MulAut SurfaceGroup) figureEightMonodromy

theorem figureEightAction_fixes_boundary (n : Winding) : figureEightAction n boundaryWord =
    boundaryWord :=
  MulAction.mem_fixedBy_zpow
    (g := figureEightMonodromy) (a := boundaryWord) figureEightMonodromy_fixes_boundary n.toAdd

/-- The entire torus, including all nonprimitive slopes and both generators, survives the
explicit interchange into the nontrivial bundle model. -/
theorem figureEightSwap_injective :
    Function.Injective (Monoid.PushoutI.base (peripheralDiagram
      (mappingTorusPeripheral figureEightAction figureEightAction_fixes_boundary)
      surfaceProductPeripheral MulEquiv.prodComm)) :=
  swap_preserves_all_slopes figureEightAction figureEightAction_fixes_boundary

end RicciFlow.Geometrization.MixedPrimeTorus

end

/- Actual maps on fundamental groups for the two sides and their collared union. -/
section

open Set DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RicciFlow.Geometrization.MixedPrimeTorus

/-- It suffices to identify the image of the single oriented boundary generator of the square. -/
theorem surfaceBoundary_injective {F : Type*} [TopologicalSpace F] (c : C(Circle, F))
    (marking : FundamentalGroup F (c 1) ≃* SurfaceGroup)
    (hword : marking (FundamentalGroup.map c 1 (fundamentalGroupCircleEquivInt.symm
      (Multiplicative.ofAdd 1))) = boundaryWord) :
    Function.Injective (FundamentalGroup.map c 1) := by
  let f := (marking.toMonoidHom.comp (FundamentalGroup.map c 1)).comp
    fundamentalGroupCircleEquivInt.symm.toMonoidHom
  have hf : f = zpowersHom SurfaceGroup boundaryWord := by
    apply (zpowersHom SurfaceGroup).symm.injective
    rw [Equiv.symm_apply_apply]
    exact hword
  intro x y h
  apply fundamentalGroupCircleEquivInt.injective
  apply boundaryPowers_injective
  rw [← hf]
  simpa only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    using congrArg marking h

/-- The surface boundary remains incompressible after taking its product with any circle
or other topological space. The map is induced by the actual product of continuous maps. -/
theorem productBoundary_injective {B F K : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace K] (c : C(B, F)) (b : B) (k : K)
    (hc : Function.Injective (FundamentalGroup.map c b)) :
    Function.Injective (FundamentalGroup.map (c.prodMap (ContinuousMap.id K)) (b, k)) := by
  intro x y h
  apply (fundamentalGroupProdEquiv b k).injective
  apply Prod.ext
  · apply hc
    have ht := congrArg (FundamentalGroup.map (ContinuousMap.fst : C(F × K, F)) (c b, k)) h
    cases x using Path.Homotopic.Quotient.ind
    cases y using Path.Homotopic.Quotient.ind
    exact ht
  · have ht := congrArg (FundamentalGroup.map (ContinuousMap.snd : C(F × K, K)) (c b, k)) h
    cases x using Path.Homotopic.Quotient.ind
    cases y using Path.Homotopic.Quotient.ind
    exact ht

/-- A based interchange of the two actual circles interchanges the two winding numbers. -/
theorem torusSwap_windings (p : FundamentalGroup (Circle × Circle) (1, 1)) :
    let e := (fundamentalGroupProdEquiv (1 : Circle) (1 : Circle)).trans
      (fundamentalGroupCircleEquivInt.prodCongr fundamentalGroupCircleEquivInt)
    e (FundamentalGroup.map (ContinuousMap.prodSwap : C(Circle × Circle, Circle × Circle))
        (1, 1) p) = (e p).swap := by
  cases p using Path.Homotopic.Quotient.ind
  rfl

/-- A boundary homeomorphism merely changes the marking of a peripheral group. -/
theorem boundaryMap_precompose_homeomorph {T S H : Type*} [TopologicalSpace T]
    [TopologicalSpace S] [TopologicalSpace H] (e : S ≃ₜ T) (i : C(T, H)) (s : S)
    (hi : Function.Injective (FundamentalGroup.map i (e s))) :
    Function.Injective (FundamentalGroup.map (i.comp (⟨e, e.continuous⟩ : C(S, T))) s) := by
  intro x y h
  apply injective_fundamentalGroup_map_of_leftInverse (⟨e, e.continuous⟩ : C(S, T))
    (⟨e.symm, e.symm.continuous⟩ : C(T, S)) e.left_inv s
  apply hi
  cases x using Path.Homotopic.Quotient.ind
  cases y using Path.Homotopic.Quotient.ind
  exact h

open DifferentialGeometry.Topology.ThreeManifold

/-- The common torus injects in the glued space itself. The collar thickens the two closed
pieces to a van Kampen cover; both maps here are the inclusions of its zero section. -/
theorem collaredInterface_injective {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [PathConnectedSpace S] {e : S → X} (c : TwoSidedCollar e)
    {P Q : Set X} [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q) (s : S)
    (hP : Function.Injective (FundamentalGroup.map
      (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_left)) s))
    (hQ : Function.Injective (FundamentalGroup.map
      (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_right)) s)) :
    Function.Injective (FundamentalGroup.map (⟨e, c.continuous_e⟩ : C(S, X)) s) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  by_contra h
  obtain ⟨a, ha, haP | haQ⟩ :=
    c.exists_nontrivial_fundamentalGroup_kernel_of_closed_cover hcover hmeet hPcl hQcl s g h hg
  · exact ha (hP (haP.trans (map_one _).symm))
  · exact ha (hQ (haQ.trans (map_one _).symm))

/-- Detecting loops in any target detects loops before applying the second map. -/
theorem injective_of_comp {A B C' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C'] (i : C(A, B)) (v : C(B, C')) (a : A)
    (h : Function.Injective (FundamentalGroup.map (v.comp i) a)) :
    Function.Injective (FundamentalGroup.map i a) := by
  intro p q hpq
  apply h
  have hm := congrArg (FundamentalGroup.map v (i a)) hpq
  cases p using Path.Homotopic.Quotient.ind
  cases q using Path.Homotopic.Quotient.ind
  exact hm

/-- The marked common torus in the actual union. On the product side we read one
boundary generator in the surface. On the hyperbolic side we lift its horosphere.
These conditions involve continuous maps, a discrete lattice and a genuine cover. -/
theorem mixedTorus_incompressible_of_product {X H : Type*} [TopologicalSpace X]
    [TopologicalSpace H] {e : Circle × Circle → X} (c : TwoSidedCollar e)
    {P Q : Set X} [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (hproduct : Function.Injective (FundamentalGroup.map
      (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_left)) (1, 1)))
    (Λ : AddSubgroup Plane) (hΛ : IsDiscrete (Λ : Set Plane))
    (glue : Circle × Circle ≃ₜ (Plane ⧸ Λ))
    (p : C(UpperHalfSpace, H)) (hp : IsCoveringMap p)
    (level : ℝ) (i : C(Plane ⧸ Λ, H)) (z : Plane)
    (hz : QuotientAddGroup.mk z = glue (1, 1))
    (hlevel : ∀ w, p (w, level) = i (QuotientAddGroup.mk w))
    (k : C(Q, H))
    (hcusp : k.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_right)) =
      i.comp (⟨glue, glue.continuous⟩ : C(Circle × Circle, Plane ⧸ Λ))) :
    Function.Injective (FundamentalGroup.map (⟨e, c.continuous_e⟩ : C(Circle × Circle, X))
      (1, 1)) := by
  apply collaredInterface_injective c hcover hmeet hPcl hQcl
  · exact hproduct
  · apply injective_of_comp _ k
    rw [hcusp]
    apply boundaryMap_precompose_homeomorph
    rw [← hz]
    exact horosphereInclusion_injective Λ hΛ p hp level i hlevel z

end RicciFlow.Geometrization.MixedPrimeTorus

end

/- The boundary of the actual punctured flat torus lifts to a circle around one deleted disk. -/
section

open Set Metric DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RicciFlow.Geometrization.MixedPrimeTorus

noncomputable section

variable (Λ : AddSubgroup ℂ)

/-- Remove the image of an open Euclidean disk from the torus of translations. -/
def puncturedSurface (r : ℝ) : Set (ℂ ⧸ Λ) :=
  (QuotientAddGroup.mk '' ball (0 : ℂ) r)ᶜ

/-- A discrete deck group supplies a disk on whose closure projection is injective. -/
theorem exists_embedded_disk_radius (hΛ : IsDiscrete (Λ : Set ℂ)) :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r) := by
  obtain ⟨U, hU, h₀, hUinj⟩ :=
    (Λ.isAddQuotientCoveringMap_of_comm hΛ).isCoveringMap.isLocalHomeomorph.isLocallyInjective 0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 h₀
  exact ⟨ε / 2, half_pos hε, hUinj.mono ((closedBall_subset_ball (half_lt_self hε)).trans hεU)⟩

private def planeProjection : C(ℂ, ℂ ⧸ Λ) := ⟨_, QuotientAddGroup.continuous_mk⟩

private abbrev LiftedSurface (r : ℝ) :=
  (QuotientAddGroup.mk (s := Λ)) ⁻¹' puncturedSurface Λ r

private theorem rim_norm (r : ℝ) (hr : 0 < r) (w : Circle) : ‖(r : ℂ) * w‖ = r := by
  simp [Complex.norm_real, Real.norm_of_nonneg hr.le]

private theorem rim_mem (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    ∀ w : Circle, (r : ℂ) * w ∈ LiftedSurface Λ r := by
  intro w
  rintro ⟨v, hv, hvw⟩
  have hw : (r : ℂ) * w ∈ closedBall 0 r := by
    rw [mem_closedBall, dist_zero_right, rim_norm r hr]
  have hveq := hinj (ball_subset_closedBall hv) hw hvw
  rw [hveq, mem_ball, dist_zero_right, rim_norm r hr] at hv
  exact lt_irrefl r hv

private def liftedRim (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    C(Circle, LiftedSurface Λ r) :=
  ⟨fun w => ⟨(r : ℂ) * w, rim_mem Λ r hr hinj w⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

private theorem avoids_origin {r : ℝ} (hr : 0 < r) (x : LiftedSurface Λ r) : x.val ≠ 0 := by
  rintro h
  exact x.property ⟨0, mem_ball_self hr, congrArg QuotientAddGroup.mk h.symm⟩

private def unitDirection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

/-- Radial projection of the whole punctured cover about the central deleted disk. -/
private def radialMap (r : ℝ) (hr : 0 < r) : C(LiftedSurface Λ r, Circle) where
  toFun x := unitDirection x.val (avoids_origin Λ hr x)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (avoids_origin Λ hr x))

private def restrictedProjection (r : ℝ) : C(LiftedSurface Λ r, puncturedSurface Λ r) :=
  ⟨(puncturedSurface Λ r).restrictPreimage (planeProjection Λ),
    (planeProjection Λ).continuous.restrictPreimage⟩

/-- The actual inclusion of the positively parameterized rim. -/
def punctureRim (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    C(Circle, puncturedSurface Λ r) := (restrictedProjection Λ r).comp (liftedRim Λ r hr hinj)

/-- The rim maps homeomorphically onto its image in the punctured surface. -/
theorem punctureRim_isClosedEmbedding [T2Space (ℂ ⧸ Λ)] (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    Topology.IsClosedEmbedding (punctureRim Λ r hr hinj) := by
  apply (punctureRim Λ r hr hinj).continuous.isClosedEmbedding
  intro v w h
  have hwin (z : Circle) : (r : ℂ) * z ∈ closedBall 0 r := by
    rw [mem_closedBall, dist_zero_right, rim_norm r hr]
  have he := hinj (hwin v) (hwin w) (congrArg Subtype.val h)
  exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') he)

/-- The image of the rim is the whole frontier of the removed disk. -/
theorem punctureRim_frontier [T2Space (ℂ ⧸ Λ)] (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    range (fun z => (punctureRim Λ r hr hinj z).val) = frontier (puncturedSurface Λ r) := by
  let q := QuotientAddGroup.mk (s := Λ)
  have hcl : closure (q '' ball 0 r) = q '' closedBall 0 r := by
    apply le_antisymm
    · exact closure_minimal (image_mono ball_subset_closedBall)
        (((isCompact_closedBall (0 : ℂ) r).image QuotientAddGroup.continuous_mk).isClosed)
    · rw [← closure_ball (0 : ℂ) hr.ne']
      exact image_closure_subset_closure_image QuotientAddGroup.continuous_mk
  have hopen : IsOpen (q '' ball 0 r) := QuotientAddGroup.isOpenMap_coe _ isOpen_ball
  change _ = frontier (q '' ball 0 r)ᶜ
  rw [frontier_compl, frontier, hopen.interior_eq, hcl]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨(r : ℂ) * w, ?_, rfl⟩, (punctureRim Λ r hr hinj w).property⟩
    rw [mem_closedBall, dist_zero_right, rim_norm r hr]
  · rintro ⟨⟨v, hv, rfl⟩, h⟩
    have hn : ‖v‖ = r := by
      apply le_antisymm (by simpa only [mem_closedBall, dist_zero_right] using hv)
      exact le_of_not_gt fun hlt => h ⟨v, by simpa only [mem_ball, dist_zero_right] using hlt, rfl⟩
    have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
    use unitDirection v hv₀
    apply congrArg q
    change (r : ℂ) * (v / (‖v‖ : ℂ)) = v
    rw [hn, mul_div_assoc', mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem punctureRim_injective (hΛ : IsDiscrete (Λ : Set ℂ)) (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) (w : Circle) :
    Function.Injective (FundamentalGroup.map (punctureRim Λ r hr hinj) w) := by
  let l := liftedRim Λ r hr hinj
  have hret : Function.LeftInverse (radialMap Λ r hr) l := by
    intro z
    apply Subtype.ext
    change ((r : ℂ) * z) / (‖(r : ℂ) * z‖ : ℂ) = z
    rw [rim_norm r hr]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  have hl := injective_fundamentalGroup_map_of_leftInverse l (radialMap Λ r hr) hret w
  let p := restrictedProjection Λ r
  have hp : IsCoveringMap p :=
    (Λ.isAddQuotientCoveringMap_of_comm hΛ).isCoveringMap.restrictPreimage (puncturedSurface Λ r)
  have hp' : Function.Injective (FundamentalGroup.map p (l w)) :=
    hp.injective_path_homotopic_map (l w) (l w)
  intro u v huv
  apply hl
  apply hp'
  cases u using Path.Homotopic.Quotient.ind
  cases v using Path.Homotopic.Quotient.ind
  exact huv

/-- For every embedded disk radius and every basepoint, the actual common torus
maps injectively into the punctured-surface product. -/
theorem puncturedTorusProduct_injective (hΛ : IsDiscrete (Λ : Set ℂ))
    (r : ℝ) (hr : 0 < r) (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r))
    (w f : Circle) :
    Function.Injective (FundamentalGroup.map
      ((punctureRim Λ r hr hinj).prodMap (ContinuousMap.id Circle)) (w, f)) :=
  productBoundary_injective _ w f (punctureRim_injective Λ hΛ r hr hinj w)

end

end RicciFlow.Geometrization.MixedPrimeTorus

end

/- An explicit full-rank translation quotient realizing the covering hypotheses. -/
section

namespace RicciFlow.Geometrization.MixedPrimeTorus

open Set DifferentialGeometry.Topology

/-- A rectangular horosphere lattice, with no assumption on any fundamental-group map. -/
def integerLattice : AddSubgroup Plane :=
  (AddSubgroup.zmultiples (1 : ℝ)).prod (AddSubgroup.zmultiples (1 : ℝ))

private theorem prod_discrete {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] (S : AddSubgroup A) (T : AddSubgroup B)
    [DiscreteTopology S] [DiscreteTopology T] : IsDiscrete (S.prod T : Set (A × B)) :=
  isDiscrete_iff_discreteTopology.mpr
    (Homeomorph.Set.prod (S : Set A) (T : Set B)).symm.discreteTopology

theorem integerLattice_discrete : IsDiscrete (integerLattice : Set Plane) :=
  prod_discrete _ _

noncomputable def integerLatticeBasis : integerLattice ≃+ ℤ × ℤ :=
  (AddSubgroup.prodEquiv _ _).trans (intEquivZMultiplesOne.symm.prodCongr
    intEquivZMultiplesOne.symm)

/-- The same translations act on the upper half-space by preserving log height. -/
def horizontalTranslations : AddSubgroup UpperHalfSpace := integerLattice.prod ⊥

theorem horizontalTranslations_discrete :
    IsDiscrete (horizontalTranslations : Set UpperHalfSpace) := by
  have : DiscreteTopology integerLattice :=
    isDiscrete_iff_discreteTopology.mp integerLattice_discrete
  exact prod_discrete _ _

noncomputable def standardHorosphere : C(Plane ⧸ integerLattice,
    UpperHalfSpace ⧸ horizontalTranslations) := by
  let f := AddMonoidHom.inl Plane ℝ
  have hf : integerLattice ≤ horizontalTranslations.comap f := fun _ h => ⟨h, rfl⟩
  let i := QuotientAddGroup.map integerLattice horizontalTranslations f hf
  refine ⟨i, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_⟩
  exact QuotientAddGroup.continuous_mk.comp (continuous_id.prodMk continuous_const)

theorem standardHorosphere_injective :
    let w := horosphereWindings integerLattice integerLattice_discrete integerLatticeBasis 0
    Function.Injective ((FundamentalGroup.map standardHorosphere
      (QuotientAddGroup.mk (0 : Plane))).comp w.symm.toMonoidHom) :=
  cuspLattice_injective integerLattice integerLattice_discrete integerLatticeBasis
    ⟨_, QuotientAddGroup.continuous_mk⟩
    (horizontalTranslations.isAddQuotientCoveringMap_of_comm
      horizontalTranslations_discrete).isCoveringMap
    0 standardHorosphere (fun _ => rfl) 0

end RicciFlow.Geometrization.MixedPrimeTorus

end

/- A square flat torus with an actual embedded radius-one-quarter disk removed. -/
section

open Set Metric DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RicciFlow.Geometrization.MixedPrimeTorus

noncomputable section

def gaussianLattice : AddSubgroup ℂ :=
  integerLattice.comap Complex.equivRealProdAddHom.toAddMonoidHom

theorem gaussianLattice_discrete : IsDiscrete (gaussianLattice : Set ℂ) :=
  integerLattice_discrete.preimage Complex.equivRealProdCLM.continuous.continuousOn
    Complex.equivRealProdAddHom.injective

private abbrev WindingCircle := AddCircle (1 : ℝ)

private def gaussianCoordinates : ℂ →+ WindingCircle × WindingCircle :=
  ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).prodMap
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))).comp
    Complex.equivRealProdAddHom.toAddMonoidHom

private theorem gaussianCoordinates_ker : gaussianCoordinates.ker = gaussianLattice := by
  ext z
  change ((z.re : WindingCircle), (z.im : WindingCircle)) = 0 ↔
    z.re ∈ AddSubgroup.zmultiples (1 : ℝ) ∧ z.im ∈ AddSubgroup.zmultiples (1 : ℝ)
  rw [Prod.mk_eq_zero]
  exact and_congr (QuotientAddGroup.eq_zero_iff _) (QuotientAddGroup.eq_zero_iff _)

/-- Project real and imaginary coordinates modulo the integers. This identifies the
quotient by the square lattice with the topological product of two actual circles. -/
def gaussianTorusHomeomorph : (ℂ ⧸ gaussianLattice) ≃ₜ Circle × Circle := by
  let f := QuotientAddGroup.lift gaussianLattice gaussianCoordinates gaussianCoordinates_ker.ge
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro z hz
      induction z using QuotientAddGroup.induction_on with
      | _ z =>
        apply (QuotientAddGroup.eq_zero_iff z).mpr
        rw [← gaussianCoordinates_ker]
        exact hz
    · rintro ⟨x, y⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨QuotientAddGroup.mk (Complex.mk a b), rfl⟩
  let e := Equiv.ofBijective f hf
  refine (e.toHomeomorphOfContinuousOpen ?_ ?_).trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero))
  · apply (QuotientAddGroup.isQuotientMap_mk gaussianLattice).continuous_iff.mpr
    exact (QuotientAddGroup.continuous_mk.prodMap QuotientAddGroup.continuous_mk).comp
      Complex.equivRealProdCLM.continuous
  · apply IsOpenMap.of_comp (QuotientAddGroup.continuous_mk (N := gaussianLattice))
      QuotientAddGroup.mk_surjective
    exact (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap

private theorem short_integer_eq_zero {x : ℝ} (hx : x ∈ AddSubgroup.zmultiples (1 : ℝ))
    (h : |x| < 1) : x = 0 := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have hxm : (m : ℝ) = x := by simpa using hm
  rw [← hxm] at h ⊢
  have hlo : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp h).1
  have hhi : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp h).2
  have hm₀ : m = 0 := by omega
  simp [hm₀]

/-- Two points of the closed quarter disk differ by a vector of norm at most one half.
No such nonzero vector can translate the square lattice to itself. -/
theorem quarterDisk_embedded :
    Set.InjOn (QuotientAddGroup.mk (s := gaussianLattice)) (closedBall 0 (1 / 4 : ℝ)) := by
  intro x hx y hy he
  have hsub := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hxy : ‖x - y‖ < 1 := by
    rw [mem_closedBall, dist_zero_right] at hx hy
    linarith [norm_sub_le x y]
  apply sub_eq_zero.mp
  apply Complex.ext
  · exact short_integer_eq_zero hsub.1 ((Complex.abs_re_le_norm _).trans_lt hxy)
  · exact short_integer_eq_zero hsub.2 ((Complex.abs_im_le_norm _).trans_lt hxy)

abbrev squareRim : C(Circle, puncturedSurface gaussianLattice (1 / 4 : ℝ)) :=
  punctureRim gaussianLattice (1 / 4) (by norm_num) quarterDisk_embedded

/-- The actual boundary in the square model, with its parameterization. -/
theorem squareRim_is_boundary :
    Topology.IsClosedEmbedding squareRim ∧
      range (fun z => (squareRim z).val) = frontier (puncturedSurface gaussianLattice (1 / 4)) := by
  have : T2Space (ℂ ⧸ gaussianLattice) := gaussianTorusHomeomorph.isEmbedding.t2Space
  exact ⟨punctureRim_isClosedEmbedding _ _ _ quarterDisk_embedded,
    punctureRim_frontier _ _ _ quarterDisk_embedded⟩

theorem squareTorusProduct_injective (w f : Circle) :
    Function.Injective (FundamentalGroup.map
      (squareRim.prodMap (ContinuousMap.id Circle)) (w, f)) :=
  puncturedTorusProduct_injective _ gaussianLattice_discrete _ _ quarterDisk_embedded w f

open DifferentialGeometry.Topology.ThreeManifold

/-- In the mixed compact union all boundary slopes survive. The product-side input identifies
the actual rim of the square model. The other boundary is attached by any torus homeomorphism
to an actual horizontal lift in a cover of the complete manifold. -/
theorem squareMixedTorus_incompressible {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {e : Circle × Circle → X} (c : TwoSidedCollar e) {P Q : Set X}
    [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (v : C(P, puncturedSurface gaussianLattice (1 / 4 : ℝ) × Circle))
    (hproduct : v.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_left)) =
      squareRim.prodMap (ContinuousMap.id Circle))
    (Λ : AddSubgroup Plane) (hΛ : IsDiscrete (Λ : Set Plane))
    (glue : Circle × Circle ≃ₜ (Plane ⧸ Λ))
    (p : C(UpperHalfSpace, H)) (hp : IsCoveringMap p)
    (level : ℝ) (i : C(Plane ⧸ Λ, H)) (z : Plane)
    (hz : QuotientAddGroup.mk z = glue (1, 1))
    (hlevel : ∀ w, p (w, level) = i (QuotientAddGroup.mk w))
    (k : C(Q, H))
    (hcusp : k.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_right)) =
      i.comp (⟨glue, glue.continuous⟩ : C(Circle × Circle, Plane ⧸ Λ))) :
    Function.Injective (FundamentalGroup.map (⟨e, c.continuous_e⟩ : C(Circle × Circle, X))
      (1, 1)) := by
  apply mixedTorus_incompressible_of_product c hcover hmeet hPcl hQcl _ Λ hΛ glue p hp
    level i z hz hlevel k hcusp
  apply injective_of_comp _ v
  rw [hproduct]
  exact squareTorusProduct_injective 1 1

end

end RicciFlow.Geometrization.MixedPrimeTorus

end

/- Original covering-square file attribution.
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described below.
Authors: DifferentialGeometry contributors

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/-  Glue the actual square product to a cusp of the native curvature-normalized model. -/

namespace RicciFlow.Geometrization.MixedPrimeTorus

open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open scoped ContinuousMap

/-- At the native paper pin, the cusp covering and the two peripheral injections are
conclusions. The cusp-side diagram only identifies the boundary with the marked component
of a genuine compact truncation in the complete hyperbolic model of curvature −1/4. -/
theorem mixedTorus_of_hyperbolicTruncation {X : Type*} [TopologicalSpace X]
    {e : Circle × Circle → X} (c : TwoSidedCollar e) {P Q : Set X}
    [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (v : C(P, puncturedSurface gaussianLattice (1 / 4 : ℝ) × Circle))
    (hproduct : v.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_left)) =
      squareRim.prodMap (ContinuousMap.id Circle))
    (H : FiniteVolumeHyperbolicModel) (Tr : HyperbolicTruncation H) (b : Fin Tr.count)
    (glue : Circle × Circle ≃ₜ GC.Endpoint.Torus) (k : C(Q, Tr.core.Carrier))
    (hcusp : k.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_right)) =
      (Tr.boundary.boundaryMap b).comp (⟨glue, glue.continuous⟩ : C(Circle × Circle, _))) :
    Function.Injective (FundamentalGroup.map (⟨e, c.continuous_e⟩ : C(Circle × Circle, X))
      (1, 1)) := by
  apply collaredInterface_injective c hcover hmeet hPcl hQcl
  · apply injective_of_comp _ v
    rw [hproduct]
    exact squareTorusProduct_injective 1 1
  · apply injective_of_comp _ k
    rw [hcusp]
    exact boundaryMap_precompose_homeomorph glue (Tr.boundary.boundaryMap b) (1, 1)
      (Tr.boundary_incompressible b (glue (1, 1)))

end RicciFlow.Geometrization.MixedPrimeTorus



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



end RicciFlow.Geometrization.CentralizerTransport
end
end CentralizerTransport

section CollaredSides
noncomputable section
open Set Function DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold VanKampen
open scoped ContinuousMap
namespace RicciFlow.Geometrization.SeifertSide

/-- If the central surface is incompressible in a collared union, the whole closed side
injects as well, at any of its basepoints. Thickening the two sides gives the genuine
open cover in van Kampen; the overlap retracts onto the surface. -/
theorem closed_side_injective {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [PathConnectedSpace S] {e : S → X} (c : TwoSidedCollar e)
    {P Q : Set X} [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q) (s : S)
    (inc : Injective (FundamentalGroup.map (⟨e,c.continuous_e⟩ : C(S,X)) s)) (y : P) :
    Injective (FundamentalGroup.map (subsetToAmbient P) y) := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hPf : frontier P = Set.range e := (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = Set.range e := (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans ((inter_comm Q P).trans hmeet)
  obtain ⟨d,_,hdP,hdrQ,hUV,hUVinter⟩ := c.exists_open_cover_of_closed_cover hcover hmeet hPcl hQcl
  let U := d.domainNeighborhood P
  let V := d.reverse.domainNeighborhood Q
  let _ : PathConnectedSpace U := d.pathConnectedSpace_domainNeighborhood hP hPf.subset hdP
  let _ : PathConnectedSpace V := d.reverse.pathConnectedSpace_domainNeighborhood hQ hQf.subset hdrQ
  let j : d.range ≃ₜ ↑(U ∩ V) := (Homeomorph.setCongr hUVinter).symm
  let _ : PathConnectedSpace d.range := d.homeomorphRange.surjective.pathConnectedSpace d.homeomorphRange.continuous
  let _ : PathConnectedSpace (↑(U ∩ V)) := j.surjective.pathConnectedSpace j.continuous
  let z : C(S,↑(U ∩ V)) := (⟨j,j.continuous⟩ : C(d.range,↑(U ∩ V))).comp d.zeroSection
  let ep : ↑(U ∩ V) ≃ₕ S := j.symm.toHomotopyEquiv.trans d.rangeHomotopyEquiv
  have hinv : LeftInverse ep z := fun a => by
    change d.rangeHomotopyEquiv (j.symm (j (d.zeroSection a))) = a
    rw [j.symm_apply_apply,d.rangeHomotopyEquiv_zeroSection]
  have onto := (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse ep z hinv s).2
  have grow {Y : Set X} (i : C(↑(U ∩ V),Y)) (v : C(Y,X))
      (shape : v.comp (i.comp z) = ⟨e,c.continuous_e⟩) : Injective (FundamentalGroup.map i (z s)) := by
    have all : Injective (FundamentalGroup.map (v.comp (i.comp z)) s) := by rw [shape]; exact inc
    have first := GC.Topology.injective_inner_of_composite (i.comp z) v s all
    intro a b he
    obtain ⟨a',rfl⟩ := onto a
    obtain ⟨b',rfl⟩ := onto b
    apply congrArg (FundamentalGroup.map z s) (first ?_)
    rw [GC.Topology.fundamentalGroup_map_comp]
    exact he
  have sL : (subsetToAmbient U).comp ((interToLeft U V).comp z) = (⟨e,c.continuous_e⟩ : C(S,X)) := by
    ext a
    exact d.zeroSection_coe a
  have sR : (subsetToAmbient V).comp ((interToRight U V).comp z) = (⟨e,c.continuous_e⟩ : C(S,X)) := by
    ext a
    exact d.zeroSection_coe a
  have l := grow (interToLeft U V) (subsetToAmbient U) sL
  have r := grow (interToRight U V) (subsetToAmbient V) sR
  have left := GC.Seifert.injective_fundamentalGroup_map_left U V (d.isOpen_domainNeighborhood P)
    (d.reverse.isOpen_domainNeighborhood Q) hUV (z s) l r
  let add := d.domainInclusion hP hPf.subset
  have ri := injective_fundamentalGroup_map_of_leftInverse add (d.domainRetraction hdP)
      (d.domainRetraction_leftInverse hP hPf.subset hdP) y
  have at_y := (GC.Topology.injective_fundamentalGroup_map_iff_of_path (subsetToAmbient U)
    (PathConnectedSpace.somePath (interToLeft U V (z s)) (add y))).mp left
  have eq : (subsetToAmbient U).comp add = subsetToAmbient P := rfl
  rw [← eq,GC.Topology.fundamentalGroup_map_comp]
  exact at_y.comp ri

end RicciFlow.Geometrization.SeifertSide
end
end CollaredSides

section CentralFiber
noncomputable section
open Function DifferentialGeometry DifferentialGeometry.Topology Set
open RicciFlow.Geometrization.TorusObstruction RicciFlow.Geometrization.CentralizerTransport
open scoped Manifold ContinuousMap
universe u
namespace RicciFlow.Geometrization.SeifertSide

def circleGenerator : FundamentalGroup Circle 1 := fundamentalGroupCircleEquivInt.symm (Multiplicative.ofAdd (1 : ℤ))

private theorem circleGenerator_ne_one : circleGenerator ≠ 1 := by
  intro h
  have eq := congrArg (fun k => (fundamentalGroupCircleEquivInt k).toAdd) h
  change (fundamentalGroupCircleEquivInt (fundamentalGroupCircleEquivInt.symm _)).toAdd = (fundamentalGroupCircleEquivInt 1).toAdd at eq
  rw [MulEquiv.apply_symm_apply,map_one fundamentalGroupCircleEquivInt] at eq
  exact one_ne_zero (α := ℤ) eq

/-- The vertical fiber is an actual map of circles into the product. -/
def fiberCircle {Y : Type*} [TopologicalSpace Y] (y : Y) : C(Circle,Y × Circle) :=
  ⟨fun t => (y,t),continuous_const.prodMk continuous_id⟩

private theorem fiber_coordinates {Y : Type*} [TopologicalSpace Y] (y : Y) (g : FundamentalGroup Circle 1) :
    fundamentalGroupProdEquiv y (1 : Circle) (FundamentalGroup.map (fiberCircle y) 1 g) = (1,g) := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    apply Prod.ext
    · change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk (Path.refl y)
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
    · change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk γ
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- The second coordinate of the peripheral torus gives a specific nonidentity element. -/
def fiberSlope : FundamentalGroup GC.Endpoint.Torus (1,1) := FundamentalGroup.map (fiberCircle (1 : Circle)) 1 circleGenerator

theorem fiberSlope_nonzero : fiberSlope ≠ 1 := by
  intro h
  have eq := congrArg (fun k => (fundamentalGroupProdEquiv (1 : Circle) (1 : Circle) k).2) h
  rw [fiberSlope,fiber_coordinates,map_one (fundamentalGroupProdEquiv (1 : Circle) (1 : Circle))] at eq
  exact circleGenerator_ne_one eq

/-- At the boundary of F × S¹ the second coordinate commutes with every loop in the
whole product, independently of what relations hold in π₁(F). -/
theorem fiber_central_in_product {Y : Type*} [TopologicalSpace Y] (boundary : C(Circle,Y))
    (a : FundamentalGroup (Y × Circle) (boundary 1,1)) :
    Commute a (FundamentalGroup.map (boundary.prodMap (ContinuousMap.id Circle)) (1,1) fiberSlope) := by
  let i := boundary.prodMap (ContinuousMap.id Circle)
  let coords := fundamentalGroupProdEquiv (boundary 1) (1 : Circle)
  have v : FundamentalGroup.map i (1,1) fiberSlope = FundamentalGroup.map (fiberCircle (boundary 1)) 1 circleGenerator := by
    have comp := GC.Topology.fundamentalGroup_map_comp (fiberCircle (1 : Circle)) i 1
    exact (congrArg (fun f : FundamentalGroup Circle 1 →* FundamentalGroup (Y × Circle) (boundary 1,1) => f circleGenerator) comp).symm
  let z : FundamentalGroup (Y × Circle) (boundary 1,1) := FundamentalGroup.map i (1,1) fiberSlope
  change a * z = z * a
  apply coords.injective
  rw [map_mul,map_mul,show z = _ from v]
  change coords a * fundamentalGroupProdEquiv (boundary 1) 1 (FundamentalGroup.map (fiberCircle _) 1 circleGenerator) =
    fundamentalGroupProdEquiv (boundary 1) 1 (FundamentalGroup.map (fiberCircle _) 1 circleGenerator) * coords a
  rw [fiber_coordinates]
  apply Prod.ext
  · exact (mul_one _).trans (one_mul _).symm
  · change (coords a).2 * circleGenerator = circleGenerator * (coords a).2
    apply fundamentalGroupCircleEquivInt.injective
    rw [map_mul,map_mul,mul_comm]

/-- At a finite observation the whole product-side group has a specified injection
into the surviving component. The split inclusion into the initial group returns its
actual initial homomorphism, and restriction to the boundary gives the tracked torus
homomorphism. The hypotheses involve genuine Y × S¹ and boundary maps. -/
theorem product_side_survives {Y : Type*} [TopologicalSpace Y] (boundary : C(Circle,Y))
    (M : ConnectedClosedOrientedManifold.{u} 3) (initial : C(Y × Circle,M.Carrier))
    (sideInjects : Injective (FundamentalGroup.map initial (boundary 1,1)))
    (rimInjects : Injective (FundamentalGroup.map (boundary.prodMap (ContinuousMap.id Circle)) (1,1)))
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (t : ℝ) (ht : 0 ≤ t) :
    let H := F.observation.observe t ht
    let N := (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold
    let side := FundamentalGroup.map initial (boundary 1,1)
    let rim := FundamentalGroup.map (boundary.prodMap (ContinuousMap.id Circle)) (1,1)
    ∃ (C : ConnectedComponents N.Carrier) (x : (N.component C).Carrier)
      (record : TrackedFactor (side.comp rim) (FundamentalGroup (N.component C).Carrier x))
      (j : FundamentalGroup (Y × Circle) (boundary 1,1) →* FundamentalGroup (N.component C).Carrier x),
      Injective j ∧ record.inclusion.comp j = side ∧ j.comp rim = record.inner := by
  let rim := FundamentalGroup.map (boundary.prodMap (ContinuousMap.id Circle)) (1,1)
  let side := FundamentalGroup.map initial (boundary 1,1)
  have inj : Injective (side.comp rim) := sideInjects.comp rimInjects
  obtain ⟨C,x,record,all⟩ := all_peripheral_centralizers_at_observation M (1,1) (initial (boundary 1,1))
    (side.comp rim) inj F t ht
  let j := record.retraction.comp side
  have back (a : FundamentalGroup (Y × Circle) (boundary 1,1)) : record.inclusion (j a) = side a := by
    have cent : side a ∈ Subgroup.centralizer {(side.comp rim) fiberSlope} := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact (fiber_central_in_product boundary a).map side
    rw [← all fiberSlope fiberSlope_nonzero] at cent
    obtain ⟨b,_,hb⟩ := cent
    change record.inclusion (record.retraction (side a)) = side a
    rw [← hb,record.retracts]
  refine ⟨C,x,record,j,?_,MonoidHom.ext back,?_⟩
  · intro a b eq
    apply sideInjects
    rw [← back,← back,eq]
  · ext1 a
    apply record.inclusion_injective
    exact (back (rim a)).trans (record.agrees a).symm

end RicciFlow.Geometrization.SeifertSide
end
end CentralFiber

section MixedSurfaceProduct
noncomputable section
open Set Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open RicciFlow.Geometrization.MixedPrimeTorus RicciFlow.Geometrization.TorusObstruction RicciFlow.Geometrization.CentralizerTransport
open scoped ContinuousMap Manifold ContDiff
universe u

namespace RicciFlow.Geometrization.SeifertSide

abbrev PuncturedTorus := puncturedSurface gaussianLattice (1 / 4 : ℝ)
abbrev WholeProduct := PuncturedTorus × Circle

end RicciFlow.Geometrization.SeifertSide
end
end MixedSurfaceProduct
section SurfaceWinding
noncomputable section
open Set Metric Function DifferentialGeometry.Topology
open RicciFlow.Geometrization.MixedPrimeTorus
open scoped ContinuousMap
namespace RicciFlow.Geometrization.SeifertSide

private def imagCoordinates : ℂ →+ AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp Complex.imCLM.toLinearMap.toAddMonoidHom

/-- Imaginary coordinate modulo one on the square lattice quotient. -/
def surfaceHeight : C(ℂ ⧸ gaussianLattice,AddCircle (1 : ℝ)) where
  toFun := QuotientAddGroup.lift gaussianLattice imagCoordinates (fun _ hz => (QuotientAddGroup.eq_zero_iff _).mpr hz.2)
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk gaussianLattice).continuous_iff.mpr
    ((AddCircle.continuous_mk' (1 : ℝ)).comp Complex.continuous_im)

private theorem rim_base : (squareRim 1).val = QuotientAddGroup.mk (s := gaussianLattice) (Complex.mk (1/4) 0) := by
  change QuotientAddGroup.mk (s := gaussianLattice) (((1/4:ℝ):ℂ) * (1 : Circle)) = _
  apply congrArg QuotientAddGroup.mk
  apply Complex.ext <;> norm_num

private theorem in_punctured (s : ℝ) : QuotientAddGroup.mk (s := gaussianLattice) (Complex.mk (1/4) s) ∈ PuncturedTorus := by
  rintro ⟨z,hz,eq⟩
  have lattice := QuotientAddGroup.eq_iff_sub_mem.mp eq
  have mem : z.re - 1/4 ∈ AddSubgroup.zmultiples (1 : ℝ) := lattice.1
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
  have small : |z.re| < 1/4 := (Complex.abs_re_le_norm _).trans_lt (by simpa only [mem_ball,dist_zero_right] using hz)
  have sides := abs_lt.mp small
  have hn' : (n : ℝ) = z.re - 1/4 := by simpa using hn
  by_cases pos : 0 ≤ n
  · have : 0 ≤ (n : ℝ) := by exact_mod_cast pos
    linarith
  · have hle : n ≤ -1 := by omega
    have : (n : ℝ) ≤ -1 := by exact_mod_cast hle
    linarith

/-- A genuine loop on the punctured surface, tangent to the deleted disk at its basepoint.
Its lift in the square lattice plane is (1/4,s), 0 ≤ s ≤ 1. -/
def surfaceLoop : Path (squareRim 1) (squareRim 1) where
  toFun s := ⟨QuotientAddGroup.mk (s := gaussianLattice) (Complex.mk (1/4) s),in_punctured s⟩
  continuous_toFun := (QuotientAddGroup.continuous_mk.comp
    (show Continuous (fun s : unitInterval => Complex.mk (1/4) s) by
      change Continuous (fun s : unitInterval => Complex.equivRealProdCLM.symm ((1/4:ℝ),(s:ℝ)))
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val))).subtype_mk _
  source' := Subtype.ext rim_base.symm
  target' := by
    apply Subtype.ext
    rw [rim_base]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    constructor
    · change (1/4:ℝ) - 1/4 ∈ AddSubgroup.zmultiples (1 : ℝ)
      simp
    · change (1:ℝ) - 0 ∈ AddSubgroup.zmultiples (1 : ℝ)
      simp

/-- The detector first forgets the Seifert fiber and then records imaginary winding. -/
def detectHeight : C(WholeProduct,AddCircle (1 : ℝ)) :=
  surfaceHeight.comp (⟨fun y => y.1.val,continuous_subtype_val.comp continuous_fst⟩ : C(WholeProduct,ℂ ⧸ gaussianLattice))

theorem detectHeight_base : detectHeight (squareRim 1,1) = 0 := by
  change surfaceHeight (squareRim 1).val = 0
  rw [rim_base]
  rfl

private def rimLift : C(GC.Endpoint.Torus,ℝ) :=
  ⟨fun t => (((1/4:ℝ):ℂ) * (t.1 : ℂ)).im,Complex.continuous_im.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))⟩

/-- All loops on the peripheral torus have zero height winding, since the height of
the small round rim lifts to its ordinary real-valued imaginary coordinate. -/
theorem boundary_height_is_zero (b : FundamentalGroup GC.Endpoint.Torus (1,1)) :
    FundamentalGroup.mapOfEq detectHeight detectHeight_base
      (FundamentalGroup.map (squareRim.prodMap (ContinuousMap.id Circle)) (1,1) b) = 1 := by
  let rim := squareRim.prodMap (ContinuousMap.id Circle)
  let modOne : C(ℝ,AddCircle (1 : ℝ)) := ⟨_,AddCircle.continuous_mk' 1⟩
  have hR := fundamentalGroup_mapOfEq_comp (x := ((1:Circle),1)) (y := (squareRim 1,(1:Circle))) (z := (0 : AddCircle (1 : ℝ)))
    rim detectHeight rfl detectHeight_base
  have liftBase : rimLift (1,1) = 0 := by change (((1/4:ℝ):ℂ) * (1 : Circle)).im = 0; simp
  have hL := fundamentalGroup_mapOfEq_comp (x := ((1:Circle),1)) (y := (0:ℝ)) (z := (0 : AddCircle (1 : ℝ)))
    rimLift modOne liftBase rfl
  have eq := hR.symm.trans hL
  have htriv : FundamentalGroup.mapOfEq rimLift liftBase b = 1 := Subsingleton.elim _ _
  have hplain : FundamentalGroup.mapOfEq rim (rfl : rim (1,1) = rim (1,1)) = FundamentalGroup.map rim (1,1) := by
    ext p
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  have eqb := congrArg (fun m : FundamentalGroup GC.Endpoint.Torus (1,1) →* FundamentalGroup (AddCircle (1 : ℝ)) 0 => m b) eq
  change FundamentalGroup.mapOfEq detectHeight detectHeight_base (FundamentalGroup.mapOfEq rim rfl b) =
    FundamentalGroup.mapOfEq modOne rfl (FundamentalGroup.mapOfEq rimLift liftBase b) at eqb
  rw [hplain,htriv] at eqb
  exact eqb.trans (map_one (FundamentalGroup.mapOfEq modOne (rfl : modOne 0 = 0)))

/-- A particular loop on the whole product has winding one and cannot come from its boundary torus. -/
theorem surface_loop_outside_boundary :
    ∃ a : FundamentalGroup WholeProduct (squareRim 1,1),
      FundamentalGroup.mapOfEq detectHeight detectHeight_base a = Path.Homotopic.Quotient.mk circleGeneratorPath ∧
      ∀ b : FundamentalGroup GC.Endpoint.Torus (1,1), FundamentalGroup.map (squareRim.prodMap (ContinuousMap.id Circle)) (1,1) b ≠ a := by
  let γ := surfaceLoop.prod (Path.refl (1 : Circle))
  let a : FundamentalGroup WholeProduct (squareRim 1,1) := Path.Homotopic.Quotient.mk γ
  have m : FundamentalGroup.mapOfEq detectHeight detectHeight_base a = Path.Homotopic.Quotient.mk circleGeneratorPath := by
    rw [FundamentalGroup.mapOfEq_apply]
    change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ) detectHeight).cast _ _ = _
    rw [← Path.Homotopic.Quotient.mk_map,← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext rfl
  refine ⟨a,m,?_⟩
  intro b eq
  have zero := boundary_height_is_zero b
  rw [eq,m] at zero
  have hm := monodromy_circleGeneratorPath
  rw [zero] at hm
  change circleQuotientCovering.isCoveringMap.monodromy (Path.Homotopic.Quotient.refl 0) circleFiberZero = circleFiberOne at hm
  rw [IsCoveringMap.monodromy_refl] at hm
  have unequal := congrArg (fun u : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {(0 : AddCircle (1 : ℝ))} => u.val) hm
  exact zero_ne_one unequal

end RicciFlow.Geometrization.SeifertSide
end
end SurfaceWinding

section MixedSurfaceProduct
noncomputable section
open Set Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open RicciFlow.Geometrization.MixedPrimeTorus RicciFlow.Geometrization.TorusObstruction RicciFlow.Geometrization.CentralizerTransport
open scoped ContinuousMap Manifold ContDiff
universe u

namespace RicciFlow.Geometrization.SeifertSide



/-- When the whole Seifert side is identified, this transports its full based group,
with its marked boundary subgroup, through actual time slices from any initial metric.
The attaching homeomorphism on the genuine hyperbolic cusp is arbitrary. -/
theorem mixed_product_side_at_observation (M : ConnectedClosedOrientedManifold.{u} 3)
    {e : GC.Endpoint.Torus → M.Carrier} (c : TwoSidedCollar e)
    {P Q : Set M.Carrier} [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (product : WholeProduct ≃ₜ P)
    (hproduct : (product : C(WholeProduct,P)).comp (squareRim.prodMap (ContinuousMap.id Circle)) =
      c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_left))
    (H : FiniteVolumeHyperbolicModel) (Tr : HyperbolicTruncation H) (b : Fin Tr.count)
    (glue : GC.Endpoint.Torus ≃ₜ GC.Endpoint.Torus) (k : C(Q,Tr.core.Carrier))
    (hcusp : k.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_right)) =
      (Tr.boundary.boundaryMap b).comp (glue : C(GC.Endpoint.Torus,GC.Endpoint.Torus)))
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (t : ℝ) (ht : 0 ≤ t) :
    let obs := F.observation.observe t ht
    let N := (obs.stage (Fin.last obs.eventCount)).toClosedOrientedManifold
    let initial := (VanKampen.subsetToAmbient P).comp (product : C(WholeProduct,P))
    let side := FundamentalGroup.map initial (squareRim 1,1)
    let rim := FundamentalGroup.map (squareRim.prodMap (ContinuousMap.id Circle)) (1,1)
    ∃ (C : ConnectedComponents N.Carrier) (x : (N.component C).Carrier)
      (record : TrackedFactor (side.comp rim) (FundamentalGroup (N.component C).Carrier x))
      (j : FundamentalGroup WholeProduct (squareRim 1,1) →* FundamentalGroup (N.component C).Carrier x),
      Injective j ∧ record.inclusion.comp j = side ∧ j.comp rim = record.inner ∧
      ∃ a : FundamentalGroup WholeProduct (squareRim 1,1),
        FundamentalGroup.mapOfEq detectHeight detectHeight_base a = Path.Homotopic.Quotient.mk circleGeneratorPath ∧
        j a ∉ record.inner.range := by
  let rim := squareRim.prodMap (ContinuousMap.id Circle)
  let base := (squareRim 1,(1 : Circle))
  have boundary_recovered :
      (product.symm : C(P,WholeProduct)).comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_left)) = rim := by
    rw [← hproduct]
    exact ContinuousMap.ext (fun z => product.symm_apply_apply (rim z))
  have seam := mixedTorus_of_hyperbolicTruncation c hcover hmeet hPcl hQcl
    (product.symm : C(P,WholeProduct)) boundary_recovered H Tr b glue k hcusp
  have side := closed_side_injective c hcover hmeet hPcl hQcl (1,1) seam (product base)
  let inc := (VanKampen.subsetToAmbient P).comp (product : C(WholeProduct,P))
  have hinc : Injective (FundamentalGroup.map inc base) := by
    rw [show inc = _ from rfl,GC.Topology.fundamentalGroup_map_comp]
    exact side.comp (injective_fundamentalGroup_map_of_leftInverse (product : C(WholeProduct,P))
      (product.symm : C(P,WholeProduct)) product.symm_apply_apply base)
  obtain ⟨C,x,record,j,inj,back,along⟩ := product_side_survives squareRim M inc hinc (squareTorusProduct_injective 1 1) F t ht
  obtain ⟨a,winding,outside⟩ := surface_loop_outside_boundary
  refine ⟨C,x,record,j,inj,back,along,a,winding,?_⟩
  rintro ⟨b,hb⟩
  apply outside b
  apply inj
  exact (DFunLike.congr_fun along b).trans hb

end RicciFlow.Geometrization.SeifertSide
end
end MixedSurfaceProduct

section TwoPunctures
noncomputable section
open Set Metric Function DifferentialGeometry.Topology
open RicciFlow.Geometrization.MixedPrimeTorus
open RicciFlow.Geometrization.SeifertSide
open scoped ContinuousMap
namespace RicciFlow.Geometrization.SeifertSide

/- Vertical translation gives two different lifts of the same rim circle. -/
private abbrev Plane := MixedPrimeTorus.LiftedSurface gaussianLattice (1/4)
private abbrev project : C(Plane,PuncturedTorus) := MixedPrimeTorus.restrictedProjection gaussianLattice (1/4)
private abbrev lower : C(Circle,Plane) := MixedPrimeTorus.liftedRim gaussianLattice (1/4) (by norm_num) quarterDisk_embedded
private abbrev radial : C(Plane,Circle) := MixedPrimeTorus.radialMap gaussianLattice (1/4) (by norm_num)

private theorem translated_point (v : ℂ) :
    QuotientAddGroup.mk (s := gaussianLattice) (Complex.I + v) =
      QuotientAddGroup.mk (s := gaussianLattice) v := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [add_sub_cancel_right]
  exact ⟨by simp,by simp⟩

private def upper : C(Circle,Plane) where
  toFun w := ⟨Complex.I + (lower w).val,by
    change QuotientAddGroup.mk (s := gaussianLattice) _ ∈ PuncturedTorus
    rw [translated_point]
    exact (lower w).property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_subtype_val.comp lower.continuous)

private theorem upper_projects (w : Circle) : project (upper w) = squareRim w :=
  Subtype.ext (translated_point _)

private theorem lower_radial : radial.comp lower = ContinuousMap.id Circle := by
  ext1 w
  apply Subtype.ext
  change (((1/4:ℝ):ℂ) * w) / (‖((1/4:ℝ):ℂ) * w‖ : ℂ) = w
  rw [MixedPrimeTorus.rim_norm (1/4) (by norm_num) w]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by norm_num))

private def verticalLift : Path (lower 1) (upper 1) where
  toFun s := ⟨Complex.mk (1/4) s,in_punctured s⟩
  continuous_toFun := (show Continuous (fun s : unitInterval => Complex.mk (1/4) s) by
    change Continuous (fun s : unitInterval => Complex.equivRealProdCLM.symm ((1/4:ℝ),(s:ℝ)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  source' := by apply Subtype.ext; apply Complex.ext <;> norm_num [lower,MixedPrimeTorus.liftedRim]
  target' := by apply Subtype.ext; apply Complex.ext <;> norm_num [upper,lower,MixedPrimeTorus.liftedRim]

/- The lifted rim bounds an ordinary Euclidean disk after applying the radial
projection about 0, since the disk centered at i is disjoint from 0. -/
private abbrev HighDisk := closedBall Complex.I (1/4 : ℝ)

private def intoHighDisk : C(Circle,HighDisk) where
  toFun w := ⟨(upper w).val,by
    change dist (Complex.I + ((1/4:ℝ):ℂ) * w) Complex.I ≤ 1/4
    rw [dist_eq_norm,add_sub_cancel_left,MixedPrimeTorus.rim_norm _ (by norm_num)]
    ⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp upper.continuous

private theorem high_avoids_zero (z : HighDisk) : z.val ≠ 0 := by
  intro hz
  have hm := z.property
  change dist z.val Complex.I ≤ 1/4 at hm
  rw [hz,dist_zero_left,Complex.norm_I] at hm
  norm_num at hm

private def diskRadial : C(HighDisk,Circle) where
  toFun z := MixedPrimeTorus.unitDirection z.val (high_avoids_zero z)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (high_avoids_zero x))

private theorem upper_radial_factors : radial.comp upper = diskRadial.comp intoHighDisk := rfl

private theorem map_change {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) {a b : X} {x y : Y} (ha : p a = x) (hb : p b = y)
    (δ : Path a b) (g : FundamentalGroup X b) :
    FundamentalGroup.mapOfEq p ha (fundamentalGroupChangeBasepoint δ g) =
      fundamentalGroupChangeBasepoint ((δ.map p.continuous).cast ha.symm hb.symm)
        (FundamentalGroup.mapOfEq p hb g) := by
  subst x
  subst y
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    rw [fundamentalGroupChangeBasepoint_apply, fundamentalGroupChangeBasepoint_apply]
    simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl,
      Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk''_eq_mk,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_map]
    apply congrArg Path.Homotopic.Quotient.mk
    rw [Path.map_trans,Path.map_trans]
    rfl

private theorem mapped_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (r : C(X,Y)) (p : C(Y,Z)) (f : C(X,Z)) (h : p.comp r = f) (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq p (ContinuousMap.congr_fun h x) (FundamentalGroup.map r x g) =
      FundamentalGroup.map f x g := by
  subst f
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ => rfl

private theorem mapped_id {X : Type*} [TopologicalSpace X] {x : X} (g : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x g = g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ => rfl

private theorem mapped_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) a = FundamentalGroup.map f x a := by
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

private theorem upper_degree_zero (g : FundamentalGroup Circle 1) :
    FundamentalGroup.mapOfEq radial (rfl : radial (upper 1) = radial (upper 1))
      (FundamentalGroup.map upper 1 g) = 1 := by
  let : ContractibleSpace HighDisk := (convex_closedBall Complex.I (1/4:ℝ)).contractibleSpace
    (Metric.nonempty_closedBall.mpr (by norm_num))
  have kill : FundamentalGroup.map intoHighDisk 1 g = 1 := Subsingleton.elim _ _
  have h := mapped_comp upper radial (diskRadial.comp intoHighDisk) upper_radial_factors 1 g
  have j := mapped_comp intoHighDisk diskRadial (diskRadial.comp intoHighDisk) rfl 1 g
  rw [kill] at j
  exact h.trans (j.symm.trans (map_one _))

/-- The vertical period and the positively parameterized boundary rim do
not commute in the fundamental group of the square torus minus the open quarter disk. -/
theorem surface_period_rim_noncommuting :
    ¬ @Commute (FundamentalGroup PuncturedTorus (squareRim 1)) _ (Path.Homotopic.Quotient.mk surfaceLoop : FundamentalGroup PuncturedTorus (squareRim 1))
      (FundamentalGroup.map squareRim 1 circleGenerator) := by
  let a : FundamentalGroup PuncturedTorus (squareRim 1) := Path.Homotopic.Quotient.mk surfaceLoop
  let β := FundamentalGroup.map squareRim 1 circleGenerator
  let β₀ := FundamentalGroup.map lower 1 circleGenerator
  let β₁ := FundamentalGroup.map upper 1 circleGenerator
  let z := squareRim 1
  have low0 : project (lower 1) = z := rfl
  have high1 : project (upper 1) = z := upper_projects 1
  have lower_image : FundamentalGroup.mapOfEq project low0 β₀ = β := mapped_comp lower project squareRim rfl 1 circleGenerator
  have upper_image : FundamentalGroup.mapOfEq project high1 β₁ = β := mapped_comp upper project squareRim (ContinuousMap.ext upper_projects) 1 circleGenerator
  have path_eq : ((verticalLift.map project.continuous).cast low0.symm high1.symm) = surfaceLoop := Path.ext rfl
  intro commute
  have conjugate_fixed : fundamentalGroupChangeBasepoint surfaceLoop β = β := by
    change a⁻¹ * (β * a) = β
    rw [← (show a * β = β * a from commute.eq),inv_mul_cancel_left]
  have projected := map_change project low0 high1 verticalLift β₁
  rw [path_eq,upper_image,conjugate_fixed,← lower_image] at projected
  have cov : IsCoveringMap project :=
    (gaussianLattice.isAddQuotientCoveringMap_of_comm gaussianLattice_discrete).isCoveringMap.restrictPreimage PuncturedTorus
  have hi : Function.Injective (FundamentalGroup.map project (lower 1)) :=
    cov.injective_path_homotopic_map (lower 1) (lower 1)
  have agree : fundamentalGroupChangeBasepoint verticalLift β₁ = β₀ := by
    apply hi
    exact (mapped_rfl project _ _).symm.trans (projected.trans (mapped_rfl project _ _))
  have low_rad : radial (lower 1) = 1 := ContinuousMap.congr_fun lower_radial 1
  have low_degree : FundamentalGroup.mapOfEq radial low_rad β₀ = circleGenerator :=
    (mapped_comp lower radial (ContinuousMap.id Circle) lower_radial 1 circleGenerator).trans (mapped_id _)
  have result := map_change radial low_rad (rfl : radial (upper 1) = radial (upper 1)) verticalLift β₁
  rw [agree,low_degree,(show FundamentalGroup.mapOfEq radial rfl β₁ = 1 from upper_degree_zero _),map_one] at result
  exact circleGenerator_ne_one result

#print axioms surface_period_rim_noncommuting

/-- The section of the product at fiber coordinate one. -/
def surfaceSection : C(PuncturedTorus,WholeProduct) :=
  ⟨fun p => (p,1), continuous_id.prodMk continuous_const⟩

/-- The loop around the lower quarter-disk, keeping the circle fiber fixed. -/
def punctureLoop : FundamentalGroup WholeProduct (squareRim 1,1) :=
  FundamentalGroup.map surfaceSection (squareRim 1) (FundamentalGroup.map squareRim 1 circleGenerator)

/-- The vertical period between the two drawn rims, keeping the same circle fiber fixed. -/
def verticalPeriod : FundamentalGroup WholeProduct (squareRim 1,1) :=
  FundamentalGroup.map surfaceSection (squareRim 1) (Path.Homotopic.Quotient.mk surfaceLoop)

private theorem injective_reflects_commutation {A B : Type*} [Group A] [Group B]
    (φ : A →* B) (inj : Injective φ) {x y : A} (h : Commute (φ x) (φ y)) : Commute x y := by
  apply inj
  simpa only [map_mul] using h.eq

/-- The selected vertical period and boundary loop remain noncommuting under
every injective image of the *whole* Seifert product group. -/
theorem product_period_rim_noncommuting {G : Type*} [Group G]
    (j : FundamentalGroup WholeProduct (squareRim 1,1) →* G) (inj : Injective j) :
    ¬ Commute (j verticalPeriod) (j punctureLoop) := by
  have hi : Injective (FundamentalGroup.map surfaceSection (squareRim 1)) :=
    injective_fundamentalGroup_map_of_leftInverse surfaceSection (ContinuousMap.fst : C(WholeProduct,PuncturedTorus))
      (fun _ => rfl) (squareRim 1)
  intro com
  apply surface_period_rim_noncommuting
  apply injective_reflects_commutation _ hi
  exact injective_reflects_commutation j inj com

#print axioms product_period_rim_noncommuting

end RicciFlow.Geometrization.SeifertSide
end
end TwoPunctures

section MixedSurfaceProduct
noncomputable section
open Set Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open RicciFlow.Geometrization.MixedPrimeTorus RicciFlow.Geometrization.TorusObstruction RicciFlow.Geometrization.CentralizerTransport
open scoped ContinuousMap Manifold ContDiff
universe u

namespace RicciFlow.Geometrization.SeifertSide



/-- The geometric mixed-prime history recovers the two specified noncommuting loops
in one actual surviving component, on every finite observed slice. -/
theorem observed_period_rim_noncommuting (M : ConnectedClosedOrientedManifold.{u} 3)
    {e : GC.Endpoint.Torus → M.Carrier} (c : TwoSidedCollar e)
    {P Q : Set M.Carrier} [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (product : WholeProduct ≃ₜ P)
    (hproduct : (product : C(WholeProduct,P)).comp (squareRim.prodMap (ContinuousMap.id Circle)) =
      c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_left))
    (H : FiniteVolumeHyperbolicModel) (Tr : HyperbolicTruncation H) (b : Fin Tr.count)
    (glue : GC.Endpoint.Torus ≃ₜ GC.Endpoint.Torus) (k : C(Q,Tr.core.Carrier))
    (hcusp : k.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_right)) =
      (Tr.boundary.boundaryMap b).comp (glue : C(GC.Endpoint.Torus,GC.Endpoint.Torus)))
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (t : ℝ) (ht : 0 ≤ t) :
    let obs := F.observation.observe t ht
    let N := (obs.stage (Fin.last obs.eventCount)).toClosedOrientedManifold
    let initial := (VanKampen.subsetToAmbient P).comp (product : C(WholeProduct,P))
    let side := FundamentalGroup.map initial (squareRim 1,1)
    let rim := FundamentalGroup.map (squareRim.prodMap (ContinuousMap.id Circle)) (1,1)
    ∃ (C : ConnectedComponents N.Carrier) (x : (N.component C).Carrier)
      (record : TrackedFactor (side.comp rim) (FundamentalGroup (N.component C).Carrier x))
      (j : FundamentalGroup WholeProduct (squareRim 1,1) →* FundamentalGroup (N.component C).Carrier x),
      Injective j ∧ record.inclusion.comp j = side ∧ j.comp rim = record.inner ∧
      ¬ Commute (j verticalPeriod) (j punctureLoop) := by
  obtain ⟨C,x,record,j,inj,back,along,_⟩ := mixed_product_side_at_observation M c hcover hmeet hPcl hQcl
    product hproduct H Tr b glue k hcusp F t ht
  exact ⟨C,x,record,j,inj,back,along,product_period_rim_noncommuting j inj⟩

#print axioms observed_period_rim_noncommuting
end RicciFlow.Geometrization.SeifertSide
end
end MixedSurfaceProduct
