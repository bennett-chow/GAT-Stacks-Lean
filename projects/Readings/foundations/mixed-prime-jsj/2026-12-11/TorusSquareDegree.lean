/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/- The cycle of an actual unit square in the torus, its doubled rectangle,
and the effect of doubling the circle fiber on real singular homology. -/
import DifferentialGeometry.Topology.Homology.FieldCycles
import DifferentialGeometry.Topology.Homology.Subdivision.AffineSimplex
import DifferentialGeometry.Topology.Covering.AddCircleLift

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

#print axioms unbounded_triangle_values
#print axioms squareClass_detected
#print axioms squareClass_ne_zero

#print axioms doubled_rectangle_boundary
#print axioms doubleFiber_square
end RicciFlow.Geometrization.TorusSquare
