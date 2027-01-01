/-
Ricci Flow Stacks Project. The common torus in Figures 1.7 and 1.8.
The covering-square proof is adapted from the DifferentialGeometry contributors' Apache-2.0
source at bafefb7ce5ce7e40417641d67e6e95727b7bba1f, with attribution and license below.
The remaining sections are new book material.
Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e,
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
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

#print axioms DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation.exists_native_cover_square_of_curvature_identity
#print axioms DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation.continuousCuspMap_fundamentalGroup_injective
#print axioms DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation.boundary_incompressible
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.mixedTorus_of_hyperbolicTruncation

#print axioms RicciFlow.Geometrization.MixedPrimeTorus.boundaryWord
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.boundaryWord_ne_one
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.boundaryPowers_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.surfaceProductPeripheral
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.surfaceProductPeripheral_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.mappingTorusPeripheral
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.mappingTorusPeripheral_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.twoPeripheralGroups
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.peripheralDiagram
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.interface_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.slope_two_one
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.swap_preserves_all_slopes
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.fundamentalGroup_map_injective_of_covering_square
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.fundamentalGroup_subtype_map_injective_of_covering_preimage
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.horosphereWindings
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.horosphereInclusion_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.cuspLattice_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.figureEightMonodromy
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.figureEightMonodromy_on_generators
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.figureEightMonodromy_fixes_boundary
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.figureEightAction
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.figureEightAction_fixes_boundary
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.figureEightSwap_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.surfaceBoundary_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.productBoundary_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.torusSwap_windings
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.boundaryMap_precompose_homeomorph
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.collaredInterface_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.injective_of_comp
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.mixedTorus_incompressible_of_product
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.puncturedSurface
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.exists_embedded_disk_radius
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.punctureRim
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.punctureRim_isClosedEmbedding
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.punctureRim_frontier
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.punctureRim_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.puncturedTorusProduct_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.integerLattice
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.integerLattice_discrete
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.integerLatticeBasis
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.horizontalTranslations
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.horizontalTranslations_discrete
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.standardHorosphere
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.standardHorosphere_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.gaussianLattice
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.gaussianLattice_discrete
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.gaussianTorusHomeomorph
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.quarterDisk_embedded
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.squareRim_is_boundary
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.squareTorusProduct_injective
#print axioms RicciFlow.Geometrization.MixedPrimeTorus.squareMixedTorus_incompressible
