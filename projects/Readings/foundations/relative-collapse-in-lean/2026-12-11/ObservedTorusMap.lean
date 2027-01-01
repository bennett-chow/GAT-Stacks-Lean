/-
Ricci Flow Stacks Project. Realization of an actual torus map in a surviving component.
The mixed-cusp package below preserves all attributions and the Apache license
for the adapted native covering argument. Pin bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
-/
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
import DifferentialGeometry.Topology.Homotopy.SquareFilling
import DifferentialGeometry.Topology.FundamentalGroup.CircleLoopGenerator
import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionReconstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.RawHistory
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteCoprodSupport
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeRegions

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


section MapSource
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
end MapSource

section SurgeryMaps
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic Set Function
open RicciFlow.Geometrization.TorusObstruction RicciFlow.Geometrization.TorusMapRealization
open RicciFlow.Geometrization.MarkedTorusTransport
open RicciFlow.Geometrization.MixedPrimeTorus
open scoped Manifold ContDiff ContinuousMap
universe u
namespace RicciFlow.Geometrization.ObservedTorusMap

/-- For each observation, first locate a surviving torus subgroup by cut-and-cap reconstruction;
then realize its chosen injection at its chosen point by an actual continuous torus map. -/
theorem torus_map_on_observed_component (M : ConnectedClosedOrientedManifold.{u} 3)
    (p : GC.Endpoint.Torus) (q : M.Carrier)
    (original : FundamentalGroup GC.Endpoint.Torus p →* FundamentalGroup M.Carrier q)
    (injective : Injective original) {g : (stage M).Metric}
    (F : GC.Interface.RawSurgery (stage M) g) (t : ℝ) (ht : 0 ≤ t) :
    let obs := F.observation.observe t ht
    let N := (obs.stage (Fin.last obs.eventCount)).toClosedOrientedManifold
    ∃ (C : ConnectedComponents N.Carrier) (x : (N.component C).Carrier)
      (v : C(GC.Endpoint.Torus,(N.component C).Carrier)) (based : v p = x)
      (back : FundamentalGroup (N.component C).Carrier x →* FundamentalGroup M.Carrier q)
      (retract : FundamentalGroup M.Carrier q →* FundamentalGroup (N.component C).Carrier x),
      (∀ h, retract (back h) = h) ∧ back.comp (FundamentalGroup.mapOfEq v based) = original ∧
        Injective (FundamentalGroup.map v p) ∧ ¬ isPoincareStandard (N.component C).Carrier := by
  obtain ⟨C,x,⟨factor⟩⟩ := original_torus_factors_through_observation M p q original injective F t ht
  have innerInj := factor.inner_injective injective
  obtain ⟨v,based,realizes,hv⟩ := realize_injective_torus_map p x factor.inner innerInj
  refine ⟨C,x,v,based,factor.inclusion,factor.retraction,factor.retracts,?_,hv,
    torus_subgroup_excludes_standard _ p x factor.inner innerInj⟩
  rw [realizes]
  exact MonoidHom.ext factor.agrees

/-- Starting with the hyperbolic and Seifert boundary diagrams (arbitrary gluing), produce a
continuous π₁-injective torus in an actual component of every finite surgical observation.
The split return homomorphism carries its induced map back to the original seam map on every loop. -/
theorem mixed_observed_torus_map (M : ConnectedClosedOrientedManifold.{u} 3)
    {e : _root_.Circle × _root_.Circle → M.Carrier} (c : TwoSidedCollar e) {P Q : Set M.Carrier}
    [PathConnectedSpace P] [PathConnectedSpace Q] (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (v : C(P, puncturedSurface gaussianLattice (1 / 4 : ℝ) × _root_.Circle))
    (hproduct : v.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_left)) =
      squareRim.prodMap (ContinuousMap.id _root_.Circle))
    (H : FiniteVolumeHyperbolicModel) (Tr : HyperbolicTruncation H) (b : Fin Tr.count)
    (glue : _root_.Circle × _root_.Circle ≃ₜ GC.Endpoint.Torus) (k : C(Q, Tr.core.Carrier))
    (hcusp : k.comp (c.domainBoundaryInclusion (hmeet.symm.subset.trans inter_subset_right)) =
      (Tr.boundary.boundaryMap b).comp (⟨glue,glue.continuous⟩ : C(_root_.Circle × _root_.Circle,_)))
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g) (t : ℝ) (ht : 0 ≤ t) :
    let seam : C(GC.Endpoint.Torus,M.Carrier) := ⟨e,c.continuous_e⟩
    let obs := F.observation.observe t ht
    let N := (obs.stage (Fin.last obs.eventCount)).toClosedOrientedManifold
    Injective (FundamentalGroup.map seam (1,1)) ∧
      ∃ (C : ConnectedComponents N.Carrier) (x : (N.component C).Carrier)
        (torus : C(GC.Endpoint.Torus,(N.component C).Carrier)) (based : torus (1,1) = x)
        (back : FundamentalGroup (N.component C).Carrier x →* FundamentalGroup M.Carrier (e (1,1)))
        (retract : FundamentalGroup M.Carrier (e (1,1)) →* FundamentalGroup (N.component C).Carrier x),
        (∀ h, retract (back h) = h) ∧
          back.comp (FundamentalGroup.mapOfEq torus based) = FundamentalGroup.map seam (1,1) ∧
          Injective (FundamentalGroup.map torus (1,1)) ∧ ¬ isPoincareStandard (N.component C).Carrier := by
  let seam : C(GC.Endpoint.Torus,M.Carrier) := ⟨e,c.continuous_e⟩
  have inc := mixedTorus_of_hyperbolicTruncation c hcover hmeet hPcl hQcl v hproduct H Tr b glue k hcusp
  exact ⟨inc,torus_map_on_observed_component M (1,1) (e (1,1)) (FundamentalGroup.map seam (1,1)) inc F t ht⟩

#print axioms torus_map_on_observed_component
#print axioms mixed_observed_torus_map
end RicciFlow.Geometrization.ObservedTorusMap
end
end SurgeryMaps
