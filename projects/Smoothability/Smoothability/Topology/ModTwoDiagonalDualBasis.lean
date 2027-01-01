/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoDiagonalMiddle
public import Smoothability.Topology.DiagonalExpansionTopPairing
public import Smoothability.Topology.ModTwoCohomologyBasis

/-! # The original mod-two diagonal class in genuine cup-dual bases

The canonical original diagonal class equals the sum of the actual endpoint external products
and the actual external products of a genuine middle basis with its cup-dual basis. This is the
closed simply connected four-dimensional mod-two case of Milnor--Stasheff, *Characteristic
Classes*, Section 11, Theorem 11.11 (pp. 128--129). The cup-dual basis uses the independently
proved perfect original mod-two intersection pairing. Its identification with the computed
slant coefficients follows from the equal original projection cup actions and slant
normalization. No Steenrod identity or tangent Spin comparison is asserted here.
-/

public section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The actual middle diagonal coefficients coincide with the genuine cup-dual basis. -/
theorem modTwoDiagonalMiddleCoefficient_eq_dualBasis (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)) (i : ι) :
    modTwoDiagonalMiddleCoefficient I X hE b i =
      (modTwoIntersection u).dualBasis (modTwoIntersection_isPerfPair u hu).nondegenerate b i := by
  have he := (LinearMap.BilinForm.dualBasis_eq_iff
    (modTwoIntersection_isPerfPair u hu).nondegenerate b
    (modTwoDiagonalMiddleCoefficient I X hE b)).mpr (by
      intro j k
      rw [(modTwoIntersection_isSymm u hu).eq]
      exact modTwoDiagonalMiddleCoefficient_pairing I X hE u hu b j k)
  exact (congrFun he i).symm

/-- The last coefficient of the actual diagonal expansion is the actual constant-one class. -/
theorem modTwoDiagonalClass_leftSlant_fundamentalClass (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    singularModuleLeftSlant (ZMod 2) 4 0 4 rfl (integralHomologyModTwoMap X 4 u)
      (hE ▸ modTwoDiagonalClass I X) = singularModuleOne (ZMod 2) X := by
  let := modTwoCohomology_finite u hu
  let b := Module.finBasis (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)
  let d : singularModuleCohomology (ZMod 2) 4 (X × X) := hE ▸ modTwoDiagonalClass I X
  let T := modTwoTopClass X u hu
  let z := integralHomologyModTwoMap X 4 u
  let c := modTwoDiagonalMiddleCoefficient I X hE b
  let v := singularModuleLeftSlant (ZMod 2) 4 0 4 rfl z d
  let x : X := Classical.arbitrary X
  have hd : d = singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X) T +
      (∑ i, singularModuleCross (ZMod 2) 2 2 4 rfl (b i) (c i)) +
      singularModuleCross (ZMod 2) 4 0 4 rfl T v :=
    modTwoDiagonalClass_decomposition I X hE u hu x b
  have hT : singularModuleEvaluation (ZMod 2) 4 T z = 1 := by
    rw [← modTwoTopEvaluationEquiv_singularEvaluation X u hu]
    exact (modTwoTopEvaluationEquiv X u hu).apply_symm_apply 1
  have hs := congrArg (fun w : singularModuleCohomology (ZMod 2) 8 (X × X) ↦
    singularModuleSlant (ZMod 2) 4 4 8 rfl w z)
      (modTwoDiagonalClass_projection_action_four I X hE 4 8 rfl T)
  have he : T = singularModuleEvaluation (ZMod 2) 4
      (singularModuleCup (ZMod 2) 4 0 4 rfl T v) z • T :=
    (singularModuleSlant_fst_top_cup_expansion_four T z hT b c v d hd T).symm.trans
      (hs.trans (singularModuleSlant_snd_top_cup_expansion_four T z b c v d hd T))
  let r := singularModuleZeroEvaluationEquiv (ZMod 2) x v
  have hv : v = r • singularModuleOne (ZMod 2) X := by
    apply (singularModuleZeroEvaluationEquiv (ZMod 2) x).injective
    rw [map_smul, singularModuleZeroEvaluationEquiv_one, smul_eq_mul, mul_one]
  have hr := congrArg (fun w ↦ singularModuleEvaluation (ZMod 2) 4 w z) he
  rw [hv, map_smul, map_smul, singularModuleCup_one_right, LinearMap.smul_apply,
    hT, smul_eq_mul, mul_one, map_smul, LinearMap.smul_apply, hT, smul_eq_mul,
    mul_one] at hr
  change v = singularModuleOne (ZMod 2) X
  rw [hv, ← hr, one_smul]

/-- The actual original diagonal class is the sum of the two endpoint terms and genuine
middle cup-dual external products, the mod-two four-dimensional diagonal dual-basis formula. -/
theorem modTwoDiagonalClass_dualBasis_formula (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)) :
    (hE ▸ modTwoDiagonalClass I X) =
      singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X)
        (modTwoTopClass X u hu) +
      (∑ i, singularModuleCross (ZMod 2) 2 2 4 rfl (b i)
        ((modTwoIntersection u).dualBasis
          (modTwoIntersection_isPerfPair u hu).nondegenerate b i)) +
      singularModuleCross (ZMod 2) 4 0 4 rfl (modTwoTopClass X u hu)
        (singularModuleOne (ZMod 2) X) := by
  have hd := modTwoDiagonalClass_decomposition I X hE u hu (Classical.arbitrary X) b
  have hc (i : ι) : singularModuleLeftSlant (ZMod 2) 2 2 4 rfl
      (singularHomologyDualBasis (ZMod 2) 2 b i) (hE ▸ modTwoDiagonalClass I X) =
      (modTwoIntersection u).dualBasis
        (modTwoIntersection_isPerfPair u hu).nondegenerate b i :=
    modTwoDiagonalMiddleCoefficient_eq_dualBasis I X hE u hu b i
  simpa only [hc, modTwoDiagonalClass_leftSlant_fundamentalClass I X hE u hu] using hd

end Smoothability
