/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Topology.Homotopy.SquareFilling
import DifferentialGeometry.Topology.FundamentalGroup.CircleLoopGenerator
import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree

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

#print axioms doubleFirst_winding
#print axioms doubleFirst_piOne_and_points
#print axioms realize_torus_homomorphism
#print axioms realize_injective_torus_map

end RicciFlow.Geometrization.TorusMapRealization
