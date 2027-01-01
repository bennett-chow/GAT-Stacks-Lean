/- Signed degree and singular-chain gluing on a boundary torus.
Ricci Flow Stacks Project contributors. Real singular homology, the actual lifted torus and its marked square.
The argument covers every continuous torus map and every homeomorphism, with no rank assumption.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/
import DifferentialGeometry.Topology.Homology.FieldCycles
import DifferentialGeometry.Topology.Homology.Subdivision.AffineSimplex
import DifferentialGeometry.Topology.Covering.AddCircleLift
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import DifferentialGeometry.Topology.Homology.Relative.Map

section
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/- The cycle of an actual unit square in the torus, its doubled rectangle,
and the effect of doubling the circle fiber on real singular homology. -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology DifferentialGeometry.Homology
open Opposite Simplicial
open scoped Topology

namespace RicciFlow.Geometrization.TorusSquare

abbrev Angle := AddCircle (1 : ℝ)
abbrev Plane := ℝ × ℝ
abbrev Torus := Angle × Angle
abbrev K := fieldSingularChains (k := ℝ) (X := Torus)
abbrev coeff := ModuleCat.of ℝ ℝ

def project : C(Plane,Torus) :=
  ⟨fun p => (p.1,p.2),
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd)⟩

def doubleFiber : C(Torus,Torus) :=
  ⟨fun p => (p.1,p.2+p.2),continuous_fst.prodMk (continuous_snd.add continuous_snd)⟩

def linearDouble : Plane →ₗ[ℝ] Plane :=
  (LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

def doubleChain : K ⟶ K :=
  ((singularChainComplexFunctor (ModuleCat ℝ)).obj coeff).map (TopCat.ofHom doubleFiber)

def simplex {n : ℕ} (v : Fin (n+1) → Plane) : integralSingularSimplex n Torus :=
  (TopCat.toSSet.map (TopCat.ofHom project)).app (op ⦋n⦌) (affineSingularSimplex v)

def polygon {n : ℕ} (v : Fin (n+1) → Plane) : K.X n :=
  fieldSimplexChain n (simplex v)

private theorem face {n : ℕ} (v : Fin (n+2) → Plane) (i : Fin (n+2)) :
    (TopCat.toSSet.obj (TopCat.of Torus)).δ i (simplex v) = simplex (v ∘ i.succAbove) := by
  apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change project (affineSimplex v (Convexity.StdSimplex.map i.succAbove p)) =
    project (affineSimplex (v ∘ i.succAbove) p)
  exact congrArg project (DFunLike.congr_fun (affineSimplex_comp_map v i.succAbove) p)

private theorem translate {n : ℕ} (v : Fin (n+1) → Plane) (a : Plane)
    (vanishes : project a = 0) :
    polygon (fun i => v i + a) = polygon v := by
  apply congrArg (fieldSimplexChain n)
  apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change project (∑ i, p.weights i • (v i + a)) = project (∑ i, p.weights i • v i)
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_smul,p.total_of_fintype,one_smul]
  change project _ + project a = _
  rw [vanishes,add_zero]

private theorem mapped {n : ℕ} (v : Fin (n+1) → Plane) :
    doubleChain.f n (polygon v) = polygon (linearDouble ∘ v) := by
  have h := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f
    (TopCat.toSSet.obj (TopCat.of Torus)) (TopCat.toSSet.obj (TopCat.of Torus))
    (TopCat.toSSet.map (TopCat.ofHom doubleFiber)) coeff (simplex v)) (1:ℝ)
  refine h.trans (congrArg (fieldSimplexChain n) ?_)
  apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change project (linearDouble (∑ i, p.weights i • v i)) =
    project (∑ i, p.weights i • linearDouble (v i))
  rw [map_sum]
  simp only [map_smul]

def segment (a b : Plane) := polygon ![a,b]
def triangle (a b c : Plane) := polygon ![a,b,c]
def tetrahedron (a b c d : Plane) := polygon ![a,b,c,d]

private theorem d_tri (a b c : Plane) :
    K.d 2 1 (triangle a b c) = segment b c - segment a c + segment a b := by
  rw [triangle,polygon,fieldSimplexChain_boundary_two]
  simp only [face]
  rfl

private theorem d_tet (a b c d : Plane) :
    K.d 3 2 (tetrahedron a b c d) =
      triangle b c d - triangle a c d + triangle a b d - triangle a b c := by
  rw [tetrahedron,polygon,fieldSimplexChain_boundary]
  simp only [face]
  change (∑ i : Fin 4, (-1:ℝ)^i.val • polygon (![a,b,c,d] ∘ i.succAbove)) = _
  rw [Fin.sum_univ_four]
  change (-(1:ℝ))^0 • triangle b c d + (-1:ℝ)^1 • triangle a c d +
    (-1:ℝ)^2 • triangle a b d + (-1:ℝ)^3 • triangle a b c = _
  norm_num
  abel

private abbrev o : Plane := (0,0)
private abbrev a : Plane := (1,0)
private abbrev b : Plane := (0,1)
private abbrev c : Plane := (1,1)
private abbrev d : Plane := (0,2)
private abbrev e : Plane := (1,2)

private theorem x_period : project a = 0 := Prod.ext (AddCircle.coe_period _) (by rfl)
private theorem y_period : project b = 0 := Prod.ext (by rfl) (AddCircle.coe_period _)

private theorem seg_move (v w h : Plane) (hh : project h = 0) :
    segment (v+h) (w+h) = segment v w := by
  have hfun : (![v+h,w+h] : Fin 2 → Plane) = fun i => ![v,w] i + h := by
    funext i; fin_cases i <;> rfl
  exact (congrArg polygon hfun).trans (translate _ _ hh)

private theorem tri_move (v w x h : Plane) (hh : project h = 0) :
    triangle (v+h) (w+h) (x+h) = triangle v w x := by
  have hfun : (![v+h,w+h,x+h] : Fin 3 → Plane) = fun i => ![v,w,x] i + h := by
    funext i; fin_cases i <;> rfl
  exact (congrArg polygon hfun).trans (translate _ _ hh)

/-- Two positively oriented halves of the quotient unit square. -/
def squareChain : K.X 2 := triangle o a c - triangle o b c

private theorem square_closed : K.d 2 1 squareChain = 0 := by
  have right : segment a c = segment o b := by
    convert seg_move o b a x_period using 2 <;> norm_num
  have top : segment b c = segment o a := by
    convert seg_move o a b y_period using 2 <;> norm_num
  simp only [squareChain,map_sub,d_tri,right,top]
  abel

/-- The chain whose faces match the two subdivisions of the double-height rectangle. -/
def rectangleFilling : K.X 3 :=
  tetrahedron o o a e - tetrahedron o o d e - tetrahedron o o a c +
  tetrahedron o o b c - tetrahedron o b c e + tetrahedron o b d e +
  tetrahedron o a c e - tetrahedron o o b d

private theorem double_polygon :
    doubleChain.f 2 squareChain = triangle o a e - triangle o d e := by
  simp only [squareChain,map_sub,triangle,mapped]
  congr 1 <;> apply congrArg polygon <;> funext i <;> fin_cases i <;>
    apply Prod.ext <;> norm_num [linearDouble]

theorem doubled_rectangle_boundary :
    K.d 3 2 rectangleFilling = doubleChain.f 2 squareChain - (2:ℝ) • squareChain := by
  have hi : triangle b c e = triangle o a c := by
    convert tri_move o a c b y_period using 2 <;> norm_num
  have hj : triangle b d e = triangle o b c := by
    convert tri_move o b c b y_period using 2 <;> norm_num
  have sides : triangle a c e = triangle o b d := by
    convert tri_move o b d a x_period using 2 <;> norm_num
  rw [double_polygon]
  simp only [rectangleFilling,map_add,map_sub,d_tet,squareChain,two_smul,
    hi,hj,sides]
  abel

private def squareCycle : K.cycles 2 :=
  (K.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv
    ((K.sc' 3 2 1).moduleCatCyclesIso.inv ⟨squareChain,square_closed⟩)

private theorem square_cycle_chain : K.iCycles 2 squareCycle = squareChain := by
  let z : fieldSingularCycles (k:=ℝ) (X:=Torus) 1 := ⟨squareChain,square_closed⟩
  have h₁ := ConcreteCategory.congr_hom (K.cyclesIsoSc'_inv_iCycles 3 2 1
    (by simp) (by simp)) ((K.sc' 3 2 1).moduleCatCyclesIso.inv z)
  have h₂ := ConcreteCategory.congr_hom ((K.sc' 3 2 1).moduleCatCyclesIso_inv_iCycles) z
  exact h₁.trans h₂

/-- The actual real singular homology class of the two triangles of the quotient square. -/
def squareClass : K.homology 2 := K.homologyπ 2 squareCycle

/-- The circle-doubling map takes the class of the quotient square to twice
itself in actual real singular homology. -/
theorem doubleFiber_square :
    HomologicalComplex.homologyMap doubleChain 2 squareClass = (2:ℝ) • squareClass := by
  have cyc : HomologicalComplex.cyclesMap doubleChain 2 squareCycle - (2:ℝ) • squareCycle =
      K.toCycles 3 2 rectangleFilling := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 2)).mp inferInstance
    simp only [map_sub,map_smul,square_cycle_chain]
    have natural := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i doubleChain 2) squareCycle
    have fill := ConcreteCategory.congr_hom (K.toCycles_i 3 2) rectangleFilling
    exact (congrArg (fun v => v - (2:ℝ) • squareChain) (natural.trans
      (congrArg (doubleChain.f 2) square_cycle_chain))).trans
        (doubled_rectangle_boundary.symm.trans fill.symm)
  have zero := ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 3 2) rectangleFilling
  have equality := (congrArg (K.homologyπ 2) cyc).trans zero
  change K.homologyπ 2 (_ - _) = 0 at equality
  rw [map_sub,map_smul,sub_eq_zero] at equality
  have natural := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality doubleChain 2) squareCycle
  exact natural.trans equality

private abbrev Δ (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))
private abbrev V {n : ℕ} (i : Fin (n+1)) : Δ n := Convexity.StdSimplex.single i

private theorem coordinate_lift {n : ℕ} (f : C(Δ n,Angle)) :
    ∃ g : C(Δ n,ℝ), ∀ x, (g x : Angle) = f x := by
  let s := Set.range (fun x : Δ n => (x.weights : Fin (n+1) → ℝ))
  have mem {u : Fin (n+1) → ℝ} : u ∈ s ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 := by
    simp [s,Convexity.StdSimplex.range_toFun_comp_weights]
  have convex : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx₁,hx₂⟩ := mem.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem.mp hy
    apply mem.mpr
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx₁ i)) (mul_nonneg hb (hy₁ i)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      hx₂,hy₂,mul_one,hab]
  let e : Δ n ≃ₜ s := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph
  let : LocallyPathConnectedSpace s := convex.locallyPathConnectedSpace
  let : ContractibleSpace s := convex.contractibleSpace ⟨_,⟨V (0:Fin (n+1)),rfl⟩⟩
  let : LocallyPathConnectedSpace (Δ n) := e.symm.isQuotientMap.locallyPathConnectedSpace
  let : ContractibleSpace (Δ n) := e.contractibleSpace
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (f (V 0))
  obtain ⟨g,⟨_,hg⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    f (V 0) v hv
  exact ⟨g,congrFun hg⟩

private def liftCoordinate {n : ℕ} (f : C(Δ n,Angle)) : C(Δ n,ℝ) := (coordinate_lift f).choose

private theorem increment {n : ℕ} (f : C(Δ n,Angle)) (g : C(Δ n,ℝ))
    (hg : ∀ x, (g x : Angle) = f x) (x y : Δ n) :
    liftCoordinate f y - liftCoordinate f x = g y - g x := by
  let a := liftCoordinate f
  have ha := (coordinate_lift f).choose_spec
  have diff (z : Δ n) : a z - g z ∈ AddSubgroup.zmultiples (1:ℝ) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    exact (ha z).trans (hg z).symm
  let d : Δ n → AddSubgroup.zmultiples (1:ℝ) := fun z => ⟨a z - g z,diff z⟩
  have cont : Continuous d := (a.continuous.sub g.continuous).subtype_mk _
  have same := congrArg Subtype.val
    (IsPreconnected.constant isPreconnected_univ cont.continuousOn (Set.mem_univ x) (Set.mem_univ y))
  change a x - g x = a y - g y at same
  change a y - a x = g y - g x
  linarith

private def firstCoord {n : ℕ} (σ : integralSingularSimplex n Torus) : C(Δ n,Angle) :=
  ContinuousMap.fst.comp ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌) σ)

private def secondCoord {n : ℕ} (σ : integralSingularSimplex n Torus) : C(Δ n,Angle) :=
  ContinuousMap.snd.comp ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌) σ)

private def simplexArea (σ : integralSingularSimplex 2 Torus) : ℝ :=
  (liftCoordinate (firstCoord σ) (V 1) - liftCoordinate (firstCoord σ) (V 0)) *
  (liftCoordinate (secondCoord σ) (V 2) - liftCoordinate (secondCoord σ) (V 1))

/-- Cup-product cochain built from the two lifted coordinate increments. -/
def areaCochain : K.X 2 →ₗ[ℝ] ℝ :=
  (fieldSingularChainBasis (k:=ℝ) (X:=Torus) 2).constr ℕ simplexArea

private theorem area_simplex (σ : integralSingularSimplex 2 Torus) :
    areaCochain (fieldSimplexChain 2 σ) = simplexArea σ := by
  rw [← fieldSingularChainBasis_apply]
  exact (fieldSingularChainBasis (k:=ℝ) (X:=Torus) 2).constr_basis ℕ _ σ

private theorem area_face (σ : integralSingularSimplex 3 Torus) (i : Fin 4) :
    simplexArea ((TopCat.toSSet.obj (TopCat.of Torus)).δ i σ) =
      (liftCoordinate (firstCoord σ) (V (i.succAbove 1)) -
        liftCoordinate (firstCoord σ) (V (i.succAbove 0))) *
      (liftCoordinate (secondCoord σ) (V (i.succAbove 2)) -
        liftCoordinate (secondCoord σ) (V (i.succAbove 1))) := by
  let faceMap : C(Δ 2,Δ 3) := ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩
  have fac (j : Fin 3) : faceMap (V j) = V (i.succAbove j) :=
    Convexity.StdSimplex.map_single j i.succAbove
  let τ := (TopCat.toSSet.obj (TopCat.of Torus)).δ i σ
  have hx := increment (firstCoord τ) ((liftCoordinate (firstCoord σ)).comp faceMap)
    (fun p => (coordinate_lift (firstCoord σ)).choose_spec (faceMap p)) (V 0) (V 1)
  have hy := increment (secondCoord τ) ((liftCoordinate (secondCoord σ)).comp faceMap)
    (fun p => (coordinate_lift (secondCoord σ)).choose_spec (faceMap p)) (V 1) (V 2)
  simp only [ContinuousMap.comp_apply,fac] at hx hy
  exact congrArg₂ (· * ·) hx hy

private theorem area_boundary : areaCochain.comp (K.d 3 2).hom = 0 := by
  apply (fieldSingularChainBasis (k:=ℝ) (X:=Torus) 3).ext
  intro σ
  rw [fieldSingularChainBasis_apply]
  change areaCochain (K.d 3 2 (fieldSimplexChain 3 σ)) = 0
  rw [fieldSimplexChain_boundary,map_sum]
  simp only [map_smul,area_simplex,area_face]
  let x : Fin 4 → ℝ := fun j => liftCoordinate (firstCoord σ) (V j)
  let y : Fin 4 → ℝ := fun j => liftCoordinate (secondCoord σ) (V j)
  change (∑ i : Fin 4, (-1:ℝ)^i.val •
    ((x (i.succAbove 1) - x (i.succAbove 0)) * (y (i.succAbove 2) - y (i.succAbove 1)))) = _
  rw [Fin.sum_univ_four]
  change (-1:ℝ)^0 * ((x 2 - x 1)*(y 3-y 2)) + (-1:ℝ)^1 * ((x 2-x 0)*(y 3-y 2)) +
    (-1:ℝ)^2 * ((x 1-x 0)*(y 3-y 1)) + (-1:ℝ)^3 * ((x 1-x 0)*(y 2-y 1)) = 0
  ring

private theorem area_triangle (u v w : Plane) :
    areaCochain (triangle u v w) = (v.1-u.1)*(w.2-v.2) := by
  rw [triangle,polygon,area_simplex]
  let vertices : Fin 3 → Plane := ![u,v,w]
  let σ := simplex vertices
  have hx := increment (firstCoord σ) (ContinuousMap.fst.comp (affineSimplex vertices))
    (fun _ => rfl) (V 0) (V 1)
  have hy := increment (secondCoord σ) (ContinuousMap.snd.comp (affineSimplex vertices))
    (fun _ => rfl) (V 1) (V 2)
  simp only [ContinuousMap.comp_apply,V,affineSimplex_vertex,ContinuousMap.fst_apply,
    ContinuousMap.snd_apply] at hx hy
  exact congrArg₂ (· * ·) hx hy

theorem square_area : areaCochain squareChain = 1 := by
  rw [squareChain,map_sub,area_triangle,area_triangle]
  norm_num

/-- The cup-product cochain detects the square but is unbounded on individual
singular triangles. This explains how a nonzero torus class can have zero
simplicial seminorm. -/
theorem unbounded_triangle_values (B : ℝ) :
    ∃ σ : integralSingularSimplex 2 Torus, B < areaCochain (fieldSimplexChain 2 σ) := by
  refine ⟨simplex ![o,a,(1,B+1)],?_⟩
  change B < areaCochain (triangle o a (1,B+1))
  rw [area_triangle]
  change B < (1-0)*(B+1-0)
  linarith

/-- A genuine two-dimensional cohomology evaluation reads one on the unit
square; in particular the marked singular homology class is nonzero. -/
theorem squareClass_detected :
    ∃ evaluation : K.homology 2 →ₗ[ℝ] ℝ, evaluation squareClass = 1 := by
  let f : K.cycles 2 ⟶ coeff := K.iCycles 2 ≫ ModuleCat.ofHom areaCochain
  have kills : K.toCycles 3 2 ≫ f = 0 := by
    apply ModuleCat.hom_ext
    ext v
    change areaCochain (K.iCycles 2 (K.toCycles 3 2 v)) = 0
    have h := ConcreteCategory.congr_hom (K.toCycles_i 3 2) v
    exact (congrArg areaCochain h).trans (LinearMap.congr_fun area_boundary v)
  obtain ⟨g,hg⟩ := CategoryTheory.Limits.CokernelCofork.IsColimit.desc'
    (K.homologyIsCokernel 3 2 (by simp)) f kills
  refine ⟨g.hom,?_⟩
  have h := ConcreteCategory.congr_hom hg squareCycle
  exact h.trans ((congrArg areaCochain square_cycle_chain).trans square_area)

theorem squareClass_ne_zero : squareClass ≠ 0 := by
  obtain ⟨v,hv⟩ := squareClass_detected
  intro hz
  rw [hz,map_zero] at hv
  exact zero_ne_one hv


end RicciFlow.Geometrization.TorusSquare

namespace RicciFlow.Geometrization.TorusSquare
/-- A deck translation leaves a projected singular triangle unchanged. -/
theorem translated_triangle (u v w a : Plane) (ha : project a = 0) :
    triangle (u+a) (v+a) (w+a) = triangle u v w := tri_move u v w a ha
/-- Signed boundary of an affine tetrahedron projected to the torus. -/
theorem boundary_tetrahedron (a b c d : Plane) : K.d 3 2 (tetrahedron a b c d) =
    triangle b c d - triangle a c d + triangle a b d - triangle a b c := d_tet a b c d
/-- The positive oriented square class has the indicated two-triangle chain representative. -/
theorem squareClass_representative : ∃ z : K.cycles 2, K.iCycles 2 z = squareChain ∧
    K.homologyπ 2 z = squareClass := ⟨squareCycle,square_cycle_chain,rfl⟩
end RicciFlow.Geometrization.TorusSquare

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare
open Opposite Simplicial
open scoped Topology
namespace RicciFlow.Geometrization.TorusMatrix

abbrev Lattice := ℤ × ℤ
def lift (p : Lattice) : Plane := (p.1,p.2)
private def horizontal : Lattice := (1,0)
private def vertical : Lattice := (0,1)

private theorem lift_add (u v : Lattice) : lift (u+v) = lift u + lift v := by
  exact Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)

private theorem integral_zero (n : ℤ) : ((n:ℝ):Angle) = 0 := by
  have h := @AddCircle.coe_zsmul ℝ _ (1:ℝ) n (1:ℝ)
  simpa only [zsmul_eq_mul,mul_one,AddCircle.coe_period,smul_zero] using h

private theorem integral_period (u : Lattice) : project (lift u) = 0 :=
  Prod.ext (integral_zero _) (integral_zero _)

private abbrev quotient := K.X 2 ⧸ LinearMap.range (K.d 3 2).hom
private abbrev modB (u : K.X 2) : quotient := Submodule.Quotient.mk u
private def ribbon (a b h : Plane) : K.X 2 :=
  triangle a b (b+h) - triangle a (a+h) (b+h)

/-- The diagonal divides a lattice parallelogram into two oriented singular triangles. -/
def parallelogram (u v : Lattice) : K.X 2 := ribbon 0 (lift u) (lift v)

private theorem split (a b c h : Plane) (hh : project h = 0) :
    modB (ribbon a c h) = modB (ribbon a b h) + modB (ribbon b c h) := by
  change modB _ = modB (ribbon a b h + ribbon b c h)
  apply (Submodule.Quotient.eq _).mpr
  let prism := tetrahedron 0 a c (c+h) - tetrahedron 0 a (a+h) (c+h) -
    tetrahedron 0 a b (b+h) + tetrahedron 0 a (a+h) (b+h) -
    tetrahedron 0 b c (c+h) + tetrahedron 0 b (b+h) (c+h) +
    tetrahedron 0 a b c - tetrahedron 0 (a+h) (b+h) (c+h)
  refine ⟨prism,?_⟩
  simp only [prism,map_add,map_sub,boundary_tetrahedron,translated_triangle a b c h hh,ribbon]
  abel

private theorem shift (a b h v : Plane) (hv : project v = 0) :
    ribbon (a+v) (b+v) h = ribbon a b h := by
  unfold ribbon
  have sa : a+v+h=a+h+v := by abel
  have sb : b+v+h=b+h+v := by abel
  rw [sa,sb,translated_triangle _ _ _ _ hv,translated_triangle _ _ _ _ hv]

private def area (u v : Lattice) := modB (parallelogram u v)

private theorem area_add (u w v : Lattice) : area (u+w) v = area u v + area w v := by
  unfold area parallelogram
  rw [lift_add,split 0 (lift u) (lift u+lift w) (lift v) (integral_period v)]
  congr 1
  apply congrArg modB
  simpa only [zero_add,add_comm (lift w) (lift u)] using
    shift 0 (lift w) (lift v) (lift u) (integral_period u)

private theorem flip (u v : Lattice) : area u v = -area v u := by
  change modB (ribbon 0 (lift u) (lift v)) = modB (-(ribbon 0 (lift v) (lift u)))
  apply congrArg modB
  simp only [ribbon,zero_add,add_comm (lift v) (lift u),neg_sub]

private theorem area_zero (v : Lattice) : area 0 v = 0 := by
  have h := area_add 0 0 v
  rw [add_zero] at h
  exact add_left_cancel (a:=area 0 v) (by simpa using h.symm)

private def column (v : Lattice) : Lattice →+ quotient where
  toFun u := area u v
  map_zero' := area_zero v
  map_add' u w := area_add u w v

private theorem decompose (u : Lattice) : u = u.1 • horizontal + u.2 • vertical := by
  apply Prod.ext <;> simp [horizontal,vertical]

private theorem expand_left (u v : Lattice) :
    area u v = u.1 • area horizontal v + u.2 • area vertical v := by
  change column v u = _
  conv_lhs => rw [decompose u]
  exact ((column v).map_add _ _).trans (congrArg₂ (·+·) ((column v).map_zsmul _ _)
    ((column v).map_zsmul _ _))

private theorem area_self (u : Lattice) : area u u = 0 := by
  change modB (ribbon 0 (lift u) (lift u)) = 0
  simp [ribbon]

private theorem unit_area : area horizontal vertical = modB squareChain := by
  unfold area parallelogram ribbon lift horizontal vertical squareChain
  apply congrArg modB
  norm_num
  rfl

/-- The parallelogram of two integral columns is congruent, modulo genuine three-boundaries,
to the signed determinant times the positive unit square. -/
theorem parallelogram_mod_boundaries (u v : Lattice) :
    modB (parallelogram u v) = ((u.1*v.2-u.2*v.1 : ℤ):ℝ) • modB squareChain := by
  change area u v = _
  have h : area horizontal v = v.2 • area horizontal vertical := by
    rw [flip horizontal v,expand_left v horizontal,area_self,flip vertical horizontal]
    simp
  have k : area vertical v = -(v.1 • area horizontal vertical) := by
    rw [flip vertical v,expand_left v vertical,area_self]
    simp
  rw [expand_left u v,h,k,unit_area]
  simp only [smul_neg,smul_smul,Int.cast_sub,Int.cast_mul]
  change _ = (((u.1:ℝ)*(v.2:ℝ)-(u.2:ℝ)*(v.1:ℝ)) • modB squareChain)
  simp only [← Int.cast_mul,← Int.cast_sub,Int.cast_smul_eq_zsmul,sub_smul]
  abel

/-- Send the coordinate loops of the torus to the two indicated integral columns. -/
def torusMap (u v : Lattice) : C(Torus,Torus) :=
  ⟨fun p => (u.1 • p.1 + v.1 • p.2, u.2 • p.1 + v.2 • p.2),by fun_prop⟩

/-- Its honest real linear lift, with the two columns acting in the same order. -/
def linearMap (u v : Lattice) : Plane →ₗ[ℝ] Plane :=
  ((u.1:ℝ) • (LinearMap.fst ℝ ℝ ℝ) + (v.1:ℝ) • (LinearMap.snd ℝ ℝ ℝ)).prod
    ((u.2:ℝ) • (LinearMap.fst ℝ ℝ ℝ) + (v.2:ℝ) • (LinearMap.snd ℝ ℝ ℝ))

theorem map_quotient (u v : Lattice) (p : Plane) :
    torusMap u v (project p) = project (linearMap u v p) := by
  have coord (a b : ℤ) : a • (p.1:Angle) + b • (p.2:Angle) = (((a:ℝ)*p.1 + (b:ℝ)*p.2 : ℝ):Angle) := by
    rw [← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,← AddCircle.coe_add]
    simp only [zsmul_eq_mul]
  exact Prod.ext (coord _ _) (coord _ _)

private abbrev chainsMap (u v : Lattice) := ((singularChainComplexFunctor (ModuleCat ℝ)).obj coeff).map
  (TopCat.ofHom (torusMap u v))

private theorem image_polygon (u v : Lattice) {n : ℕ} (vs : Fin (n+1) → Plane) :
    (chainsMap u v).f n (polygon vs) = polygon (linearMap u v ∘ vs) := by
  have h := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f
    (TopCat.toSSet.obj (TopCat.of Torus)) (TopCat.toSSet.obj (TopCat.of Torus))
    (TopCat.toSSet.map (TopCat.ofHom (torusMap u v))) coeff (simplex vs)) (1:ℝ)
  refine h.trans (congrArg (fieldSimplexChain n) ?_)
  apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change torusMap u v (project (∑ i, p.weights i • vs i)) =
    project (∑ i, p.weights i • linearMap u v (vs i))
  rw [map_quotient,map_sum]
  simp only [map_smul]

theorem image_square (u v : Lattice) :
    (chainsMap u v).f 2 squareChain = parallelogram u v := by
  simp only [squareChain,parallelogram,ribbon,zero_add,map_sub,triangle,image_polygon]
  congr 1 <;> apply congrArg polygon <;> funext i <;> fin_cases i <;>
    apply Prod.ext <;> simp [linearMap,lift]

/-- A two-by-two integral matrix acts on the actual positive square class
by its signed determinant, without a rank or orientation-class hypothesis. -/
theorem degree_of_columns (u v : Lattice) :
    ((singularHomologyFunctor (ModuleCat ℝ) 2).obj coeff).map (TopCat.ofHom (torusMap u v))
      squareClass = ((u.1*v.2-u.2*v.1:ℤ):ℝ) • squareClass := by
  let d : ℝ := ((u.1*v.2-u.2*v.1:ℤ):ℝ)
  obtain ⟨z,hz,hclass⟩ := squareClass_representative
  have hm : modB ((chainsMap u v).f 2 squareChain) = modB (d • squareChain) := by
    rw [image_square]
    exact parallelogram_mod_boundaries u v
  obtain ⟨q,hq⟩ := (Submodule.Quotient.eq _).mp hm
  have cyc : HomologicalComplex.cyclesMap (chainsMap u v) 2 z - d • z = K.toCycles 3 2 q := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 2)).mp inferInstance
    rw [map_sub,map_smul,hz]
    have na := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (chainsMap u v) 2) z
    exact (congrArg (fun x => x-d • squareChain) (na.trans (congrArg ((chainsMap u v).f 2) hz))).trans
      (hq.symm.trans (ConcreteCategory.congr_hom (K.toCycles_i 3 2) q).symm)
  have h0 := (congrArg (K.homologyπ 2) cyc).trans
    (ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 3 2) q)
  change K.homologyπ 2 (_-_) = 0 at h0
  rw [map_sub,map_smul,sub_eq_zero,hclass] at h0
  have na := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (chainsMap u v) 2) z
  rw [← hclass]
  exact na.trans (h0.trans (congrArg (d • ·) hclass.symm))

end RicciFlow.Geometrization.TorusMatrix

end

section

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology DifferentialGeometry.Homology
open RicciFlow.Geometrization TorusSquare TorusMatrix
open scoped Topology unitInterval

namespace RicciFlow.Geometrization.TorusGluing

private theorem period (n : ℤ) : ((n:ℝ):Angle) = 0 := by
  simpa only [zsmul_eq_mul,mul_one,AddCircle.coe_period,smul_zero] using
    (@AddCircle.coe_zsmul ℝ _ (1:ℝ) n (1:ℝ))

private theorem shifted (p : Plane) (v : Lattice) : project (p+lift v) = project p := by
  change (((p.1+(v.1:ℝ):ℝ):Angle),((p.2+(v.2:ℝ):ℝ):Angle))  = ((p.1:Angle),(p.2:Angle))
  rw [AddCircle.coe_add,AddCircle.coe_add,period,period,add_zero,add_zero]

private theorem project_open : IsOpenQuotientMap project :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk

private theorem same_lift (p q : Plane) (hpq : project p = project q) :
    ∃ v : Lattice, p = q+lift v := by
  have coord (a b : ℝ) (h : (a:Angle) = (b:Angle)) : ∃ k : ℤ, a = b+k := by
    obtain ⟨k,hk⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    change k • (1:ℝ) = a-b at hk
    rw [zsmul_eq_mul,mul_one] at hk
    exact ⟨k,by linarith⟩
  obtain ⟨k,hk⟩ := coord p.1 q.1 (congrArg Prod.fst hpq)
  obtain ⟨l,hl⟩ := coord p.2 q.2 (congrArg Prod.snd hpq)
  exact ⟨(k,l),Prod.ext hk hl⟩

private structure LiftOf (f : C(Torus,Angle)) where
  value : C(Plane,ℝ)
  proj : ∀ p, (value p : Angle) = f (project p)

private theorem lift_exists (f : C(Torus,Angle)) : Nonempty (LiftOf f) := by
  let g := f.comp project
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨k,⟨_,hk⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    g (0:Plane) v hv
  exact ⟨⟨k,congrFun hk⟩⟩

private theorem offset {f : C(Torus,Angle)} (g : LiftOf f) (v : Lattice) :
    ∃ k : ℤ, ∀ p : Plane, g.value (p+lift v) = g.value p+k := by
  have integral (p : Plane) : g.value (p+lift v)-g.value p ∈ AddSubgroup.zmultiples (1:ℝ) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    exact (g.proj _).trans ((congrArg f (shifted p v)).trans (g.proj p).symm)
  let d : Plane → AddSubgroup.zmultiples (1:ℝ) := fun p => ⟨g.value (p+lift v)-g.value p,integral p⟩
  have cont : Continuous d := ((g.value.continuous.comp (continuous_id.add continuous_const)).sub
    g.value.continuous).subtype_mk _
  obtain ⟨k,hk⟩ := integral 0
  change k • (1:ℝ) = g.value (0+lift v)-g.value 0 at hk
  rw [zsmul_eq_mul,mul_one] at hk
  refine ⟨k,?_⟩
  intro p
  have const := congrArg Subtype.val (IsPreconnected.constant isPreconnected_univ cont.continuousOn
    (Set.mem_univ p) (Set.mem_univ (0:Plane)))
  change g.value (p+lift v)-g.value p = g.value (0+lift v)-g.value 0 at const
  linarith

private def jump {f : C(Torus,Angle)} (g : LiftOf f) (v : Lattice) : ℤ := (offset g v).choose

private theorem jump_law {f : C(Torus,Angle)} (g : LiftOf f) (v : Lattice) (p : Plane) :
    g.value (p+lift v) = g.value p+(jump g v:ℝ) := (offset g v).choose_spec p

private def winding {f : C(Torus,Angle)} (g : LiftOf f) : Lattice →+ ℤ where
  toFun v := jump g v
  map_zero' := by
    have h := jump_law g 0 (0:Plane)
    have hz : lift 0 = 0 := by ext <;> simp [lift]
    rw [hz,add_zero] at h
    exact_mod_cast (show ((jump g 0 : ℤ):ℝ) = 0 by linarith)
  map_add' u v := by
    have hab := jump_law g (u+v) (0:Plane)
    have ha := jump_law g u (0:Plane)
    have hb := jump_law g v (lift u)
    have eq : lift (u+v)=lift u+lift v := Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)
    rw [zero_add,eq] at hab
    rw [zero_add] at ha
    exact_mod_cast (show ((jump g (u+v):ℤ):ℝ) =
      ((jump g u:ℤ):ℝ) + ((jump g v:ℤ):ℝ) by linarith)

private theorem winding_values {f : C(Torus,Angle)} (g : LiftOf f) (v : Lattice) :
    winding g v = v.1 * winding g (1,0) + v.2 * winding g (0,1) := by
  have h : v = v.1 • ((1,0):Lattice) + v.2 • ((0,1):Lattice) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [h]
  rw [map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  rfl

private def representative (x : Torus) : Plane :=
  ((QuotientAddGroup.mk_surjective x.1).choose,(QuotientAddGroup.mk_surjective x.2).choose)

private theorem representative_proj (x : Torus) : project (representative x) = x :=
  Prod.ext (QuotientAddGroup.mk_surjective x.1).choose_spec (QuotientAddGroup.mk_surjective x.2).choose_spec

/-- A circle coordinate of any continuous torus map is its two integer windings
plus a globally defined continuous real-valued error modulo one. -/
theorem linear_coordinate (f : C(Torus,Angle)) :
    ∃ a b : ℤ, ∃ e : C(Torus,ℝ), ∀ x : Torus,
      f x = a • x.1 + b • x.2 + (e x : Angle) := by
  obtain ⟨g⟩ := lift_exists f
  let a := winding g (1,0)
  let b := winding g (0,1)
  let residual (p : Plane) := g.value p-(a:ℝ)*p.1-(b:ℝ)*p.2
  have periodic (p : Plane) (v : Lattice) : residual (p+lift v) = residual p := by
    have inc : g.value (p+lift v) = g.value p+(winding g v:ℝ) := (offset g v).choose_spec p
    have hv : (winding g v:ℝ) = (v.1:ℝ)*a+(v.2:ℝ)*b := by
      exact_mod_cast winding_values g v
    change g.value (p+lift v) -(a:ℝ)*(p.1+(v.1:ℝ))-(b:ℝ)*(p.2+(v.2:ℝ)) = _
    rw [inc,hv]
    dsimp only [residual]
    ring
  have desc (p : Plane) : residual (representative (project p)) = residual p := by
    obtain ⟨v,hv⟩ := same_lift (representative (project p)) p (representative_proj (project p))
    rw [hv,periodic]
  let e : C(Torus,ℝ) := ⟨fun p => residual (representative p),by
    apply project_open.isQuotientMap.continuous_iff.mpr
    have cont : Continuous residual := (g.value.continuous.sub (continuous_const.mul continuous_fst)).sub
      (continuous_const.mul continuous_snd)
    exact cont.congr (fun p => (desc p).symm)⟩
  refine ⟨a,b,e,?_⟩
  intro x
  let p := representative x
  have hp : project p = x := representative_proj x
  have rel : g.value p = (a:ℝ)*p.1+(b:ℝ)*p.2+e x := by change g.value p = _ + (g.value p-_-_);ring
  calc
    f x = (g.value p : Angle) := (congrArg f hp).symm.trans (g.proj p).symm
    _ = a • x.1+b • x.2+(e x:Angle) := by
      rw [rel,← hp]
      change (((a:ℝ)*p.1+(b:ℝ)*p.2+e (project p):ℝ):Angle) =
        a • (p.1:Angle) + b • (p.2:Angle) + (e (project p):Angle)
      rw [AddCircle.coe_add,AddCircle.coe_add,← AddCircle.coe_zsmul,← AddCircle.coe_zsmul]
      simp only [zsmul_eq_mul]

private abbrev H := (singularHomologyFunctor (ModuleCat ℝ) 2).obj coeff

/-- Shrink the periodic real-valued error. This homotopy takes an actual continuous torus map
to the linear map with the same lifted displacements around the two coordinate loops. -/
theorem linearization (f : C(Torus,Torus)) :
    ∃ u v : Lattice, Nonempty (ContinuousMap.Homotopy f (torusMap u v)) := by
  obtain ⟨a,c,e₁,he₁⟩ := linear_coordinate (ContinuousMap.fst.comp f)
  obtain ⟨b,d,e₂,he₂⟩ := linear_coordinate (ContinuousMap.snd.comp f)
  let u : Lattice := (a,b)
  let v : Lattice := (c,d)
  let lin := torusMap u v
  refine ⟨u,v,⟨{
    toFun := fun p => lin p.2 + project (((1-(p.1:ℝ)) • e₁ p.2),((1-(p.1:ℝ)) • e₂ p.2))
    continuous_toFun := (lin.continuous.comp continuous_snd).add (project.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (e₁.continuous.comp continuous_snd)).prodMk
       ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (e₂.continuous.comp continuous_snd))))
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    apply Prod.ext
    · change a • x.1+c • x.2 + (((1-(0:ℝ)) • e₁ x:ℝ):Angle) = (f x).1
      rw [sub_zero,one_smul]
      exact (he₁ x).symm
    · change b • x.1+d • x.2 + (((1-(0:ℝ)) • e₂ x:ℝ):Angle) = (f x).2
      rw [sub_zero,one_smul]
      exact (he₂ x).symm
  · intro x
    apply Prod.ext <;> change _ + (((1-(1:ℝ)) • _:ℝ):Angle) = _ <;>
      rw [sub_self,zero_smul,AddCircle.coe_zero,add_zero]

/-- The same integer columns give both the actual map up to homotopy and its exact
action on the positive square class. Arbitrary continuous parametrizations are allowed. -/
theorem continuous_map_degree (f : C(Torus,Torus)) :
    ∃ u v : Lattice, Nonempty (ContinuousMap.Homotopy f (torusMap u v)) ∧
      H.map (TopCat.ofHom f) squareClass = ((u.1*v.2-u.2*v.1:ℤ):ℝ) • squareClass := by
  obtain ⟨u,v,⟨h⟩⟩ := linearization f
  have h' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom (torusMap u v)) := h
  exact ⟨u,v,⟨h⟩,(ConcreteCategory.congr_hom
    (h'.congr_homologyMap_singularChainComplexFunctor coeff 2) squareClass).trans
      (degree_of_columns u v)⟩

abbrev homeoMap (h : Torus ≃ₜ Torus) : C(Torus,Torus) := ⟨h,h.continuous⟩

/-- A genuine torus gluing homeomorphism has determinant +1 or −1 in its
winding coordinates. Its induced map carries the whole oriented class with that sign. -/
theorem homeomorphism_square_orientation (h : Torus ≃ₜ Torus) :
    ∃ u v : Lattice, Nonempty (ContinuousMap.Homotopy (homeoMap h) (torusMap u v)) ∧
      (u.1*v.2-u.2*v.1=1 ∨ u.1*v.2-u.2*v.1= -1) ∧
      H.map (TopCat.ofHom (homeoMap h)) squareClass =
        ((u.1*v.2-u.2*v.1:ℤ):ℝ) • squareClass := by
  obtain ⟨u,v,hom,deg⟩ := continuous_map_degree (homeoMap h)
  obtain ⟨s,t,_,invdeg⟩ := continuous_map_degree (homeoMap h.symm)
  let d := u.1*v.2-u.2*v.1
  let d' := s.1*t.2-s.2*t.1
  let iso := TopCat.isoOfHomeo (X:=TopCat.of Torus) (Y:=TopCat.of Torus) h
  have hround := ConcreteCategory.congr_hom ((H.mapIso iso).hom_inv_id) squareClass
  change H.map (TopCat.ofHom (homeoMap h.symm)) (H.map (TopCat.ofHom (homeoMap h))
    squareClass) = squareClass at hround
  let inv : K.homology 2 →ₗ[ℝ] K.homology 2 := (H.map (TopCat.ofHom (homeoMap h.symm))).hom
  let forward : K.homology 2 →ₗ[ℝ] K.homology 2 := (H.map (TopCat.ofHom (homeoMap h))).hom
  have rd : forward squareClass = (d:ℝ) • squareClass := deg
  have ri : inv squareClass = (d':ℝ) • squareClass := invdeg
  have hmul : ((d:ℝ)*(d':ℝ)) • squareClass = squareClass := by
    change inv (forward squareClass) = squareClass at hround
    rw [rd,inv.map_smul,ri,smul_smul] at hround
    exact hround
  have hreal : (d:ℝ)*(d':ℝ)=1 := smul_left_injective ℝ squareClass_ne_zero
    (hmul.trans (one_smul ℝ squareClass).symm)
  have hint : d*d'=1 := by exact_mod_cast hreal
  exact ⟨u,v,hom,Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨d',hint⟩),deg⟩

/-- Three actual torus maps illustrate orientation preservation, reversal, and a rank-one collapse. -/
theorem sample_gluings :
    H.map (TopCat.ofHom (torusMap (2,1) (1,1))) squareClass = squareClass ∧
    H.map (TopCat.ofHom (torusMap (2,1) (1,0))) squareClass = -squareClass ∧
    H.map (TopCat.ofHom (torusMap (1,2) (2,4))) squareClass = 0 := by
  refine ⟨?_,?_,?_⟩ <;> rw [degree_of_columns] <;> norm_num <;> rfl

end RicciFlow.Geometrization.TorusGluing

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusGluing
open scoped Topology
namespace RicciFlow.Geometrization.TorusSeam
abbrev CS := (singularChainComplexFunctor (ModuleCat ℝ)).obj coeff
abbrev H₂ := (singularHomologyFunctor (ModuleCat ℝ) 2).obj coeff
abbrev Tor := TopCat.of Torus

/-- Equal represented two-classes differ by the boundary of one genuine finite singular chain. -/
theorem correcting_chain (J : ChainComplex (ModuleCat ℝ) ℕ) (x y : J.cycles 2)
    (same : J.homologyπ 2 x = J.homologyπ 2 y) :
    ∃ q : J.X 3, J.d 3 2 q = J.iCycles 2 x-J.iCycles 2 y := by
  let S := CategoryTheory.ShortComplex.mk (J.toCycles 3 2) (J.homologyπ 2)
    (J.toCycles_comp_homologyπ 3 2)
  have ex : S.Exact := S.exact_of_g_is_cokernel (J.homologyIsCokernel 3 2 (by simp))
  have zero : J.homologyπ 2 (x-y) = 0 := ((J.homologyπ 2).hom.map_sub x y).trans (sub_eq_zero.mpr same)
  obtain ⟨q,hq⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff S).mp ex (x-y) zero
  have h := ConcreteCategory.congr_hom (J.toCycles_i 3 2) q
  exact ⟨q,h.symm.trans ((congrArg (J.iCycles 2) hq).trans ((J.iCycles 2).hom.map_sub x y))⟩

/-- A torus gluing takes the chosen square chain to its signed value plus
an actual boundary. The correcting chain need not be supported on a triangulation. -/
theorem homeomorphism_square_chain (h : Torus ≃ₜ Torus) :
    ∃ d : ℤ, ∃ q : K.X 3, (d=1 ∨ d= -1) ∧
      K.d 3 2 q = (CS.map (TopCat.ofHom (homeoMap h))).f 2 squareChain -
        (d:ℝ) • squareChain := by
  obtain ⟨u,v,_,sign,deg⟩ := homeomorphism_square_orientation h
  let d := u.1*v.2-u.2*v.1
  let m := CS.map (TopCat.ofHom (homeoMap h))
  obtain ⟨z,hz,hrep⟩ := squareClass_representative
  have same : K.homologyπ 2 (HomologicalComplex.cyclesMap m 2 z) = K.homologyπ 2 ((d:ℝ) • z) := by
    have na := (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m 2) z).symm
    change K.homologyπ 2 (HomologicalComplex.cyclesMap m 2 z) =
      HomologicalComplex.homologyMap m 2 (K.homologyπ 2 z) at na
    exact na.trans (((congrArg (HomologicalComplex.homologyMap m 2) hrep).trans deg).trans
      ((congrArg ((d:ℝ) • ·) hrep.symm).trans ((K.homologyπ 2).hom.map_smul _ _).symm))
  obtain ⟨q,hq⟩ := correcting_chain K _ _ same
  refine ⟨d,q,sign,?_⟩
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i m 2) z
  change K.iCycles 2 (HomologicalComplex.cyclesMap m 2 z) = m.f 2 (K.iCycles 2 z) at h
  rw [hq,h,map_smul,hz]

variable {P Q M : TopCat.{0}}

/-- Sew two given singular three-chains across an arbitrary torus gluing. Their boundary
charts may have different parametrizations. The correction is pushed from the torus itself. -/
theorem sew_along_homeomorphism (p : Tor ⟶ P) (q : Tor ⟶ Q) (a : P ⟶ M) (b : Q ⟶ M)
    (h : Torus ≃ₜ Torus) (glued : p ≫ a = TopCat.ofHom (homeoMap h) ≫ q ≫ b)
    (z : (CS.obj P).X 3) (w : (CS.obj Q).X 3)
    (dz : (CS.obj P).d 3 2 z = -(CS.map p).f 2 squareChain)
    (dw : (CS.obj Q).d 3 2 w = (CS.map q).f 2 squareChain) :
    ∃ d : ℤ, ∃ e : K.X 3, (d=1 ∨ d= -1) ∧
      K.d 3 2 e = (CS.map (TopCat.ofHom (homeoMap h))).f 2 squareChain - (d:ℝ) • squareChain ∧
      (CS.obj M).d 3 2 ((CS.map a).f 3 z + (d:ℝ) • (CS.map b).f 3 w +
        (CS.map (q ≫ b)).f 3 e) = 0 := by
  obtain ⟨d,e,sign,he⟩ := homeomorphism_square_chain h
  let F := TopCat.ofHom (homeoMap h)
  let j := q ≫ b
  have oncomp {X Y Z : TopCat.{0}} (r : X ⟶ Y) (s : Y ⟶ Z) (i : ℕ) (c : (CS.obj X).X i) :
      (CS.map (r ≫ s)).f i c = (CS.map s).f i ((CS.map r).f i c) :=
    ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k i) (CS.map_comp r s)) c
  have commute {X Y : TopCat.{0}} (r : X ⟶ Y) (c : (CS.obj X).X 3) :
      (CS.obj Y).d 3 2 ((CS.map r).f 3 c) = (CS.map r).f 2 ((CS.obj X).d 3 2 c) :=
    ConcreteCategory.congr_hom ((CS.map r).comm 3 2) c
  have joined : (CS.map a).f 2 ((CS.map p).f 2 squareChain) =
      (CS.map j).f 2 ((CS.map F).f 2 squareChain) := by
    rw [← oncomp,glued]
    exact oncomp F j 2 squareChain
  refine ⟨d,e,sign,he,?_⟩
  change (CS.obj M).d 3 2 ((CS.map a).f 3 z + (d:ℝ) • (CS.map b).f 3 w + (CS.map j).f 3 e)=0
  rw [map_add,map_add,map_smul,commute,commute,commute,dz,dw,he,map_neg,joined,
    map_sub,map_smul,← oncomp q b]
  abel

end RicciFlow.Geometrization.TorusSeam

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam
namespace RicciFlow.Geometrization.PrescribedRim

private def span {V : ModuleCat ℝ} (v : V) : coeff ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ V v)

private theorem from_one {V : ModuleCat ℝ} (v : V) : (span v) (1:ℝ) = v :=
  LinearMap.toSpanSingleton_apply_one ℝ V v

variable (X : TopCat.{0}) (s : Set X)
private abbrev A := TopCat.of s
private abbrev C := CS.obj X
private abbrev B := CS.obj (A X s)
private abbrev J := relativeChainComplex X s coeff
private abbrev inc := relativeInclusion X s coeff
private abbrev proj := relativeProjection X s coeff

/-- Choose an absolute representative for a relative three-class with exactly
a prescribed boundary cycle in the subspace, not just the same boundary class. -/
theorem prescribe_boundary (u : relativeHomology X s coeff 3) (t : (B X s).cycles 2)
    (bu : relativeConnecting X s coeff 2 u = (B X s).homologyπ 2 t) :
    ∃ w : (C X).X 3, ∃ z : (J X s).cycles 3,
      (J X s).homologyπ 3 z = u ∧ (proj X s).f 3 w = (J X s).iCycles 3 z ∧
      (C X).d 3 2 w = (inc X s).f 2 ((B X s).iCycles 2 t) := by
  let I := inc X s
  let π := proj X s
  let R := J X s
  let B₀ := B X s
  obtain ⟨z,zu⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ 3)).mp inferInstance u
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective (π.f 3)).mp
    (inferInstanceAs (Epi ((CategoryTheory.Limits.cokernel.π (inc X s)).f 3))) (R.iCycles 3 z)
  have dc : R.d 3 2 (π.f 3 w) = 0 :=
    (congrArg (R.d 3 2) hw).trans (ConcreteCategory.congr_hom (R.iCycles_d 3 2) z)
  have pc : π.f 2 ((C X).d 3 2 w) = 0 :=
    (ConcreteCategory.congr_hom (π.comm 3 2) w).symm.trans dc
  have image : (C X).d 3 2 w ∈ LinearMap.range (I.f 2).hom := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have h := (ConcreteCategory.congr_hom (relativeProjection_quotientIso X s coeff 2)
      ((C X).d 3 2 w)).symm
    exact h.trans ((congrArg (relativeChainQuotientIso X s coeff 2).hom pc).trans
      (relativeChainQuotientIso X s coeff 2).hom.hom.map_zero)
  obtain ⟨b,hb⟩ := image
  let W := span w
  let β := span b
  have cz : (W ≫ π.f 3) ≫ R.d 3 2 = 0 := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro r
    change R.d 3 2 (π.f 3 (r • w)) = 0
    rw [map_smul,map_smul,dc,smul_zero]
  have cb : β ≫ I.f 2 = W ≫ (C X).d 3 2 := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro r
    change I.f 2 (r • b) = (C X).d 3 2 (r • w)
    rw [map_smul,map_smul]
    exact congrArg (r • ·) hb
  have cb₀ : β ≫ B₀.d 2 1 = 0 := by
    rw [← CategoryTheory.cancel_mono (I.f 1),Category.assoc,← I.comm,reassoc_of% cb,
      HomologicalComplex.d_comp_d,CategoryTheory.Limits.comp_zero,CategoryTheory.Limits.zero_comp]
  let bcy := B₀.liftCycles β 1 (by simp) cb₀ (1:ℝ)
  have ib : B₀.iCycles 2 bcy = b :=
    (ConcreteCategory.congr_hom (B₀.liftCycles_i β 1 (by simp) cb₀) (1:ℝ)).trans (from_one b)
  have zlift : R.liftCycles (W ≫ π.f 3) 2 (by simp) cz (1:ℝ) = z := by
    apply (ModuleCat.mono_iff_injective (R.iCycles 3)).mp inferInstance
    exact (ConcreteCategory.congr_hom (R.liftCycles_i (W ≫ π.f 3) 2 (by simp) cz) (1:ℝ)).trans
      ((congrArg (π.f 3) (from_one w)).trans hw)
  have de := (relativeShortExact X s coeff).δ_eq 3 2 (by simp) (W ≫ π.f 3) cz W rfl β cb 1 (by simp)
  have actual : relativeConnecting X s coeff 2 (R.homologyπ 3 (R.liftCycles (W ≫ π.f 3) 2
      (by simp) cz (1:ℝ))) = B₀.homologyπ 2 bcy := ConcreteCategory.congr_hom de (1:ℝ)
  have matchClass : B₀.homologyπ 2 bcy = B₀.homologyπ 2 t := by
    rw [zlift,zu] at actual
    exact actual.symm.trans bu
  obtain ⟨e,he⟩ := correcting_chain B₀ bcy t matchClass
  rw [ib] at he
  have kill : π.f 3 (I.f 3 e) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m 3)
      (relativeInclusion_projection X s coeff)) e
  refine ⟨w-I.f 3 e,z,zu,by rw [map_sub,kill,sub_zero,hw],?_⟩
  rw [map_sub]
  have com : (C X).d 3 2 (I.f 3 e) = I.f 2 (B₀.d 3 2 e) :=
    ConcreteCategory.congr_hom (I.comm 3 2) e
  rw [com,he,map_sub,← hb]
  abel

end RicciFlow.Geometrization.PrescribedRim

end

#print axioms RicciFlow.Geometrization.TorusMatrix.degree_of_columns
#print axioms RicciFlow.Geometrization.TorusGluing.linear_coordinate
#print axioms RicciFlow.Geometrization.TorusGluing.linearization
#print axioms RicciFlow.Geometrization.TorusGluing.continuous_map_degree
#print axioms RicciFlow.Geometrization.TorusGluing.homeomorphism_square_orientation
#print axioms RicciFlow.Geometrization.TorusGluing.sample_gluings
#print axioms RicciFlow.Geometrization.TorusSeam.homeomorphism_square_chain
#print axioms RicciFlow.Geometrization.TorusSeam.sew_along_homeomorphism
#print axioms RicciFlow.Geometrization.PrescribedRim.prescribe_boundary
