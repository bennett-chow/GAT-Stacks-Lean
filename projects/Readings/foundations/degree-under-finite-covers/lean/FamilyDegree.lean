/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SphereSmash
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.EssentialClass

/-!
# The integer labeling a free sphere of loops

Here the integer is defined by Qin's Hurewicz and loop adjunction conventions.
We compare this integer with the homology image of a specific cycle on
the product of the parameter sphere and the time circle. The identification
of this cycle with the product orientation is in the written proof.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.PDE.RicciFlow.Surgery
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

noncomputable section

namespace RicciFlow.Poincare.FamilyDegree

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]

def family (o : TangentOrientationSection M) (q : M) (n : ℤ) : FreeSphereClass M :=
  forgetBasedSphere (constantLoops q)
    (freeLoopAdjunction q (positiveHomotopyClass o q ^ n))

-- BEGIN READER sphere_powers
theorem sphere_powers (o : TangentOrientationSection M) (q : M) :
    Function.Bijective (fun n : ℤ => positiveHomotopyClass o q ^ n) := by
  refine ⟨positiveHomotopyClass_infiniteOrder o q, ?_⟩
  intro a
  obtain ⟨n, hn⟩ := (fundamentalClass_generator o).surjective (hurewiczThree q a)
  refine ⟨n, (rfs_homotopy_groups q).2.injective ?_⟩
  rw [hurewiczThree_zpow, positiveHomotopyClass_hurewicz]
  exact hn
-- END READER sphere_powers

-- BEGIN READER classify
theorem classify (o : TangentOrientationSection M) (q : M) :
    Function.Bijective (family o q) := by
  obtain ⟨_, _, ha, hf⟩ := rfs_free_loop_class q
  exact hf.comp (ha.comp (sphere_powers o q))
-- END READER classify

-- BEGIN READER change_point
theorem change_point (o : TangentOrientationSection M) (x y : M) (n : ℤ) :
    family o x n = family o y n := by
  let p : Path x y := PathConnectedSpace.somePath x y
  let γ := p.map constantLoops.continuous
  let T := DifferentialGeometry.Topology.homotopyGroupBasepointMulEquiv 1 γ
  have forget (a : HomotopyGroup (Fin 2) (ContinuousFreeLoop M) (constantLoops x)) :
      forgetBasedSphere (constantLoops y) (T a) = forgetBasedSphere (constantLoops x) a :=
    forgetBasedSphere_homotopyGroupTransport γ a
  have h : T (positiveBasedLoopClass o x) = positiveBasedLoopClass o y := by
    apply (rfs_free_loop_class y).2.2.2.injective
    rw [forget, ← positiveFreeLoopClass_eq o x, ← positiveFreeLoopClass_eq o y]
  have powers (q : M) : family o q n =
      forgetBasedSphere (constantLoops q) (positiveBasedLoopClass o q ^ n) :=
    congrArg (forgetBasedSphere (constantLoops q)) (map_zpow (freeLoopAdjunctionHom q) _ n)
  rw [powers, powers, ← forget, map_zpow, h]
-- END READER change_point

-- BEGIN READER zero_and_one
theorem zero_and_one (o : TangentOrientationSection M) (x : M) :
    family o x 0 = FreeHomotopyClass.mk (ContinuousMap.const (Sphere 2) (constantLoops x)) ∧
    family o x 1 = positiveFreeLoopClass o := by
  unfold family
  have h1 : freeLoopAdjunction x 1 = 1 := map_one (freeLoopAdjunctionHom x)
  rw [zpow_zero, h1, forgetBasedSphere_one, zpow_one]
  exact ⟨rfl, (positiveFreeLoopClass_eq o x).symm⟩
-- END READER zero_and_one

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [SimplyConnectedSpace N]

-- BEGIN READER multiply
omit [ConnectedSpace M] in
theorem multiply (o : TangentOrientationSection M) (o' : TangentOrientationSection N)
    (x : M) (y : N) (f : C(M, N)) (n : ℤ) :
    FreeHomotopyClass.map (loopPostcompose f) (family o x n) =
      family o' y (orientedDegree o o' f * n) := by
  rw [← change_point o' (f x) y]
  have hmap : basedHomotopyMap f x (positiveHomotopyClass o x ^ n) =
      positiveHomotopyClass o' (f x) ^ (orientedDegree o o' f * n) := by
    change basedHomotopyHom f x (positiveHomotopyClass o x ^ n) = _
    rw [map_zpow, zpow_mul, ← rfs_degree_class_transport o o' f x]
    rfl
  have hstep : basedHomotopyMap (loopPostcompose f) (constantLoops x)
      (freeLoopAdjunction x (positiveHomotopyClass o x ^ n)) =
      freeLoopAdjunction (f x) (positiveHomotopyClass o' (f x) ^ (orientedDegree o o' f * n)) := by
    rw [freeLoopAdjunction_natural f, hmap]
  unfold family
  rw [forgetBasedSphere_natural f (constantLoops x), hstep]
  simp only [loopPostcompose_constantLoops]
-- END READER multiply

/-!
## Evaluating on the parameter product

The face and chain calculations adapt Ziyang Qin's HurewiczCube.lean.
Here a pair of opposite faces agrees after passage to the product. Individual
outer faces need not be constant. All singular homology in this section uses
spaces in Type, as does the parameter product.
-/

section Product
open CategoryTheory AlgebraicTopology
open scoped Simplicial Topology unitInterval

local notation "T" => DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Circle
local notation "P" => Sphere 2 × T
local notation "Perm" => Equiv.Perm (Fin 3)

private def face (k : Fin 4) :
    C(Convexity.StdSimplex ℝ (Fin 3), Convexity.StdSimplex ℝ (Fin 4)) :=
  ⟨Convexity.StdSimplex.map (SimplexCategory.δ k).toOrderHom,
    Convexity.StdSimplex.continuous_map ℝ (SimplexCategory.δ k).toOrderHom⟩

private theorem coord (e : Perm) (k : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3))
    (i : Fin 3) :
    staircaseCoordinate e (face k q) i =
      ∑ j : Fin 3, if (e.symm i).val < (k.succAbove j).val then q.weights j else 0 := by
  have hz : (face k q).weights k = 0 :=
    Finsupp.mapDomain_of_notMem_range (f := k.succAbove) q.weights k
      (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k j hj)
  have hw (j : Fin 3) : (face k q).weights (k.succAbove j) = q.weights j :=
    Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := k)) q.weights j
  unfold staircaseCoordinate
  rw [Fin.sum_univ_succAbove _ k]
  simp only [hz, ite_self, hw, zero_add]

def rotate : Perm := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

private theorem sides (a b : I^(Fin 3)) (i : Fin 3) (ha : a i = 1) (hb : b i = 0)
    (h : ∀ j, j ≠ i → a j = b j) :
    cubeSphereCircleParameter a = cubeSphereCircleParameter b := by
  have north (p q : I^(Fin 2)) (hp : p ∈ Cube.boundary (Fin 2))
      (hq : q ∈ Cube.boundary (Fin 2)) : sphereCubeParameter p = sphereCubeParameter q := by
    apply Subtype.ext
    change sphereCubeVector p = sphereCubeVector q
    simp only [sphereCubeVector, ite_eq_left hp, ite_eq_left hq]
  apply Prod.ext
  · change sphereCubeParameter ![a 0, a 1] = sphereCubeParameter ![b 0, b 1]
    fin_cases i
    · exact north _ _ ⟨0, Or.inr ha⟩ ⟨0, Or.inl hb⟩
    · exact north _ _ ⟨1, Or.inr ha⟩ ⟨1, Or.inl hb⟩
    · rw [h 0 (by decide), h 1 (by decide)]
  · change ((a 2 : ℝ) : T) = ((b 2 : ℝ) : T)
    by_cases hi : 2 = i
    · subst i
      rw [ha, hb]
      exact (AddCircle.coe_period (1 : ℝ)).trans (AddCircle.coe_zero (1 : ℝ)).symm
    · rw [h 2 hi]

def triangle (k : Fin 4) (e : Perm) :=
  cubeSphereCircleParameter.comp ((staircaseSimplex e).comp (face k))

-- BEGIN READER opposite
theorem opposite (e : Perm) : triangle 0 e = triangle 3 (rotate.trans e) := by
  apply ContinuousMap.ext
  intro q
  apply sides _ _ (e 0)
  · apply Subtype.ext
    change staircaseCoordinate e (face 0 q) (e 0) = 1
    rw [coord]
    simp [Fin.succAbove]
  · apply Subtype.ext
    change staircaseCoordinate (rotate.trans e) (face 3 q) (e 0) = 0
    rw [coord]
    simp [rotate, Equiv.swap_apply_def, Fin.sum_univ_succ, Fin.succAbove]
  · intro j hj
    obtain ⟨r, rfl⟩ := e.surjective j
    have hr : r ≠ 0 := fun hh => hj (congrArg e hh)
    apply Subtype.ext
    change staircaseCoordinate e (face 0 q) (e r) =
      staircaseCoordinate (rotate.trans e) (face 3 q) (e r)
    rw [coord, coord]
    fin_cases r <;> simp_all [rotate, Equiv.swap_apply_def, Fin.sum_univ_succ, Fin.succAbove]
-- END READER opposite

private theorem inner (e : Perm) (i j : Fin 3) (k : Fin 4)
    (h : (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 2 ∧ k = 2)) :
    triangle k e = triangle k ((Equiv.swap i j).trans e) := by
  apply congrArg (fun s => cubeSphereCircleParameter.comp s)
  ext q r
  obtain ⟨l, rfl⟩ := e.surjective r
  change staircaseCoordinate e (face k q) (e l) =
    staircaseCoordinate ((Equiv.swap i j).trans e) (face k q) (e l)
  rw [coord, coord]
  rcases h with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
    fin_cases l <;> simp [Fin.sum_univ_succ, Equiv.swap_apply_def, Fin.succAbove]

private def weighted (k : Fin 4) (e : Perm) :=
  ((e.sign : ℤˣ) : ℤ) • singularSimplexChain (triangle k e)

private theorem internal (i j : Fin 3) (k : Fin 4)
    (h : (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 2 ∧ k = 2)) :
    ∑ e : Perm, weighted k e = 0 := by
  have hij : i ≠ j := by rcases h with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide
  apply Finset.sum_ninvolution (fun e => (Equiv.swap i j).trans e)
  · intro e
    simp only [weighted, ← inner e i j k h]
    simp [Equiv.Perm.sign_trans, Equiv.Perm.sign_swap hij]
  · intro e _ he
    have hji : j = i := e.injective (by simpa using congrArg (fun a : Perm => a i) he)
    exact hij hji.symm
  · intro e
    exact Finset.mem_univ _
  · intro e
    exact Equiv.ext fun l => congrArg e (Equiv.swap_apply_self i j l)

def productChain : integralCoefficients ⟶ (IntegralChains (P)).X 3 :=
  ∑ e : Perm, ((e.sign : ℤˣ) : ℤ) •
    singularSimplexChain (cubeSphereCircleParameter.comp (staircaseSimplex e))

-- BEGIN READER closed
theorem closed : productChain ≫ (IntegralChains (P)).d 3 2 = 0 := by
  have outer : ∑ e : Perm, weighted 0 e = ∑ e : Perm, weighted 3 e := by
    let perm : Perm ≃ Perm :=
      ⟨fun e => rotate.trans e, fun e => rotate.symm.trans e,
        fun e => Equiv.ext fun i => congrArg e (rotate.apply_symm_apply i),
        fun e => Equiv.ext fun i => congrArg e (rotate.symm_apply_apply i)⟩
    rw [← Equiv.sum_comp perm (weighted 3)]
    apply Finset.sum_congr rfl
    intro e _
    change weighted 0 e = weighted 3 (rotate.trans e)
    unfold weighted
    rw [opposite]
    simp [rotate, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide),
      Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide)]
  have faces (e : Perm) :
      ((e.sign : ℤˣ) : ℤ) •
        (singularSimplexChain (cubeSphereCircleParameter.comp (staircaseSimplex e)) ≫
          (IntegralChains (P)).d 3 2) =
        weighted 0 e + (-weighted 1 e + (weighted 2 e + -weighted 3 e)) := by
    let s := cubeSphereCircleParameter.comp (staircaseSimplex e)
    have d : singularSimplexChain s ≫ (IntegralChains (P)).d 3 2 =
        ∑ k : Fin 4, (-1 : ℤ) ^ k.val • singularSimplexChain (s.comp (face k)) :=
      (TopCat.toSSet.obj (TopCat.of (P))).ιChainComplex_d (R := integralCoefficients)
        ((TopCat.toSSetObjEquiv (TopCat.of (P)) (.op ⦋3⦌)).symm s)
    rw [d]
    norm_num [Fin.sum_univ_succ, weighted, triangle, s, ContinuousMap.comp_assoc, smul_add]
  simp only [productChain, Preadditive.sum_comp, Linear.smul_comp, faces, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, outer, internal 0 1 1 (Or.inl ⟨rfl, rfl, rfl⟩),
    internal 1 2 2 (Or.inr ⟨rfl, rfl, rfl⟩), neg_zero, zero_add, add_neg_cancel]
-- END READER closed

def productClass : IntegralHomology (P) 3 :=
  ((IntegralChains (P)).liftCycles productChain 2
    ((ComplexShape.down ℕ).next_eq' (by rfl)) closed ≫
    (IntegralChains (P)).homologyπ 3) (ULift.up 1)

variable {X : Type} [TopologicalSpace X] {x : X}

def evaluation (F : C(Sphere 2, ContinuousFreeLoop X)) : C(P, X) :=
  F.uncurry

def reading (F : C(Sphere 2, ContinuousFreeLoop X)) : IntegralHomology X 3 :=
  integralHomologyMap 3 (evaluation F) productClass

def loops (c : GenLoop (Fin 3) X x) : C(Sphere 2, ContinuousFreeLoop X) :=
  sphereFactor (genLoopPostcompose (basedLoopInclusion x) (cubeAdjunct c))

-- BEGIN READER recover
theorem recover (c : GenLoop (Fin 3) X x) :
    (evaluation (loops c)).comp cubeSphereCircleParameter = c.val := by
  apply ContinuousMap.ext
  intro z
  let p : I^(Fin 2) := ![z 0, z 1]
  let a := genLoopPostcompose (basedLoopInclusion x) (cubeAdjunct c)
  have h : loops c (sphereCubeParameter p) = a.val p :=
    DFunLike.congr_fun (sphereFactor_eq a) p
  change loops c (sphereCubeParameter p) ((z 2 : ℝ) : T) = c z
  rw [h]
  have eta : ![p 0, p 1, z 2] = z := by funext i; fin_cases i <;> rfl
  exact (cubeAdjunct_apply c p (z 2)).trans (congrArg c eta)
-- END READER recover

private theorem image (c : GenLoop (Fin 3) X x) :
    productChain ≫ (integralChainsFunctor.map (TopCat.ofHom (evaluation (loops c)))).f 3 =
      hurewiczCubeChain c := by
  have step (s : C(Convexity.StdSimplex ℝ (Fin 4), P)) :
      singularSimplexChain s ≫
        (integralChainsFunctor.map (TopCat.ofHom (evaluation (loops c)))).f 3 =
          singularSimplexChain ((evaluation (loops c)).comp s) :=
    SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of (P)))
      (TopCat.toSSet.obj (TopCat.of X))
      (TopCat.toSSet.map (TopCat.ofHom (evaluation (loops c)))) integralCoefficients
      ((TopCat.toSSetObjEquiv (TopCat.of (P)) (.op ⦋3⦌)).symm s)
  simp only [productChain, Preadditive.sum_comp, Linear.smul_comp, step, hurewiczCubeChain,
    ← ContinuousMap.comp_assoc, recover]

-- BEGIN READER read_cube
theorem read_cube (c : GenLoop (Fin 3) X x) :
    reading (loops c) = hurewiczThree x (Quotient.mk _ c) := by
  let A := integralChainsFunctor.map (TopCat.ofHom (evaluation (loops c)))
  have h : (IntegralChains (P)).liftCycles productChain 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) closed ≫ (IntegralChains (P)).homologyπ 3 ≫
        HomologicalComplex.homologyMap A 3 =
      (IntegralChains X).liftCycles (hurewiczCubeChain c) 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) (hurewiczCubeChain_boundary c) ≫
        (IntegralChains X).homologyπ 3 := by
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
    congr 1
    apply (cancel_mono ((IntegralChains X).iCycles 3)).1
    simp only [HomologicalComplex.liftCycles_i]
    exact image c
  exact congrArg (fun f : integralCoefficients ⟶ IntegralHomology X 3 => f (ULift.up 1)) h
-- END READER read_cube

-- BEGIN READER invariant
theorem invariant {F G : C(Sphere 2, ContinuousFreeLoop X)} (h : F.Homotopic G) :
    reading F = reading G := by
  obtain ⟨H⟩ := h
  let v : C(ContinuousFreeLoop X × T, X) := ⟨fun p => p.1 p.2, continuous_eval⟩
  let K : TopCat.Homotopy (TopCat.ofHom (evaluation F)) (TopCat.ofHom (evaluation G)) :=
    (ContinuousMap.Homotopy.refl v).comp
      (H.prodMap (ContinuousMap.Homotopy.refl (ContinuousMap.id T)))
  have same : integralHomologyMap 3 (evaluation F) = integralHomologyMap 3 (evaluation G) :=
    K.congr_homologyMap_singularChainComplexFunctor integralCoefficients 3
  unfold reading
  rw [same]
-- END READER invariant

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]
    [IsManifold ThreeModel ∞ Q] [T2Space Q] [CompactSpace Q]
    [ConnectedSpace Q] [SimplyConnectedSpace Q]

-- BEGIN READER value
omit [ConnectedSpace Q] in
theorem value (o : TangentOrientationSection Q) (q : Q) (n : ℤ)
    (F : C(Sphere 2, ContinuousFreeLoop Q)) (h : FreeHomotopyClass.mk F = family o q n) :
    reading F = n • fundamentalClass o := by
  obtain ⟨c, hc⟩ := Quotient.exists_rep (positiveHomotopyClass o q ^ n)
  unfold family at h
  rw [← hc] at h
  have he : FreeHomotopyClass.mk F = FreeHomotopyClass.mk (loops c) := h
  rw [invariant ((FreeHomotopyClass.mk_eq_mk_iff F (loops c)).mp he), read_cube, hc,
    hurewiczThree_zpow, positiveHomotopyClass_hurewicz]
-- END READER value

-- BEGIN READER homotopic
theorem homotopic (o : TangentOrientationSection Q) (q : Q)
    (F G : C(Sphere 2, ContinuousFreeLoop Q)) :
    F.Homotopic G ↔ reading F = reading G := by
  refine ⟨invariant, fun h => ?_⟩
  obtain ⟨m, hm⟩ := (classify o q).surjective (FreeHomotopyClass.mk F)
  obtain ⟨n, hn⟩ := (classify o q).surjective (FreeHomotopyClass.mk G)
  rw [value o q m F hm.symm, value o q n G hn.symm] at h
  have he : m = n := (fundamentalClass_generator o).injective h
  apply (FreeHomotopyClass.mk_eq_mk_iff F G).mp
  rw [← hm, ← hn, he]
-- END READER homotopic

open DifferentialGeometry.Topology (integralSphereHomology_subsingleton
  integralSingularHomologyMap integralSingularHomologyMap_comp)

-- BEGIN READER collapse
theorem collapse (o : TangentOrientationSection Q) (q : Q)
    (F : C(Sphere 2, ContinuousFreeLoop Q)) :
    reading F = 0 ↔ ∃ a : C(Sphere 2, Q), F.Homotopic (constantLoops.comp a) := by
  constructor
  · intro hz
    refine ⟨ContinuousMap.const (Sphere 2) q, (homotopic o q _ _).mpr ?_⟩
    change reading F = reading (ContinuousMap.const (Sphere 2) (constantLoops q))
    rw [hz, value o q 0 _ (zero_and_one o q).1.symm, zero_smul]
  · rintro ⟨a, h⟩
    rw [invariant h]
    let z : DifferentialGeometry.Topology.integralSingularHomology 3 (P) := productClass
    change integralSingularHomologyMap 3
      (a.comp (ContinuousMap.fst : C(P, Sphere 2))) z = 0
    have := integralSphereHomology_subsingleton 2 3 (EuclideanSpace ℝ (Fin 3))
      (by simp) (by decide) (by decide)
    rw [integralSingularHomologyMap_comp, LinearMap.comp_apply,
      Subsingleton.elim (integralSingularHomologyMap 3 ContinuousMap.fst z) 0,
      map_zero]
-- END READER collapse

end Product



section Width

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

private theorem include_injective {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] :
    Function.Injective (FreeHomotopyClass.map (X := Sphere 2)
      (contractibleLoopInclusion (X := A))) := by
  have back (ξ : FreeContractibleSphereClass A) :
      FreeHomotopyClass.map toContractibleLoops
        (FreeHomotopyClass.map contractibleLoopInclusion ξ) = ξ := by
    rw [← FreeHomotopyClass.map_comp]
    exact FreeHomotopyClass.map_id ξ
  exact Function.LeftInverse.injective (g := FreeHomotopyClass.map toContractibleLoops) back

-- BEGIN READER same_degree
theorem same_degree (o : TangentOrientationSection M) (o' : TangentOrientationSection N)
    (x : M) (y : N) (f g : C(M, N)) (h : orientedDegree o o' f = orientedDegree o o' g)
    (ξ : FreeContractibleSphereClass M) :
    FreeHomotopyClass.map (contractibleLoopPostcompose f) ξ =
      FreeHomotopyClass.map (contractibleLoopPostcompose g) ξ := by
  apply include_injective
  have post (k : C(M, N)) :
      FreeHomotopyClass.map contractibleLoopInclusion
        (FreeHomotopyClass.map (contractibleLoopPostcompose k) ξ) =
      FreeHomotopyClass.map (loopPostcompose k)
        (FreeHomotopyClass.map contractibleLoopInclusion ξ) := by
    rw [← FreeHomotopyClass.map_comp, ← FreeHomotopyClass.map_comp]
    rfl
  obtain ⟨n, hn⟩ := (classify o x).surjective (FreeHomotopyClass.map contractibleLoopInclusion ξ)
  rw [post, post, ← hn, multiply o o' x y f, multiply o o' x y g, h]
-- END READER same_degree

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]
    [IsManifold ThreeModel ∞ Q] [T2Space Q] [CompactSpace Q]
    [ConnectedSpace Q] [SimplyConnectedSpace Q]

-- BEGIN READER positive
theorem positive (o : TangentOrientationSection Q) (q : Q)
    (F : C(Sphere 2, ContractibleContinuousLoop Q)) :
    FreeHomotopyClass.mk F = positiveFreeContractibleClass o ↔
      reading (contractibleLoopInclusion.comp F) = fundamentalClass o := by
  let G := contractibleLoopInclusion.comp F
  obtain ⟨n, hn⟩ := (classify o q).surjective (FreeHomotopyClass.mk G)
  have hread : reading G = n • fundamentalClass o := value o q n G hn.symm
  rw [← include_injective.eq_iff, positiveFreeContractibleClass_inclusion,
    FreeHomotopyClass.map_mk]
  change FreeHomotopyClass.mk G = positiveFreeLoopClass o ↔ reading G = _
  rw [← hn, ← (zero_and_one o q).2, (classify o q).injective.eq_iff, hread]
  constructor
  · rintro rfl
    exact one_smul ℤ _
  · intro h
    exact (fundamentalClass_generator o).injective (h.trans (one_smul ℤ _).symm)
-- END READER positive

-- BEGIN READER essential
theorem essential (o : TangentOrientationSection Q) (q : Q)
    (F : C(Sphere 2, ContractibleContinuousLoop Q)) :
    IsEssentialFamilyClass (FreeHomotopyClass.mk F) ↔
      reading (contractibleLoopInclusion.comp F) ≠ 0 := by
  rw [Ne, collapse o q]
  constructor
  · rintro h ⟨a, ha⟩
    apply h a
    apply include_injective
    rw [FreeHomotopyClass.map_mk, FreeHomotopyClass.map_mk]
    exact ((FreeHomotopyClass.mk_eq_mk_iff _ _).mpr ha).symm
  · intro h a he
    have he' := congrArg (FreeHomotopyClass.map contractibleLoopInclusion) he
    rw [FreeHomotopyClass.map_mk, FreeHomotopyClass.map_mk] at he'
    exact h ⟨a, (FreeHomotopyClass.mk_eq_mk_iff _ _).mp he'.symm⟩
-- END READER essential

end Width


end RicciFlow.Poincare.FamilyDegree
