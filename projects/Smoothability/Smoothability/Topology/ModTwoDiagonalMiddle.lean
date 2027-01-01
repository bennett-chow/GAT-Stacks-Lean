/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoDiagonalDecomposition
public import Smoothability.Topology.DiagonalExpansionPairing

/-! # The actual middle coefficients of the original diagonal class are cup-dual -/

public section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- In real dimension four, the actual diagonal class has equal left projection cup actions. -/
theorem modTwoDiagonalClass_projection_action_four (hE : Module.finrank ℝ E = 4)
    (q n : ℕ) (h : 4 + q = n) (a : singularModuleCohomology (ZMod 2) q X) :
    singularModuleCup (ZMod 2) q 4 n (by omega)
        (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.fst : C(X × X, X)) a)
        (hE ▸ modTwoDiagonalClass I X) =
      singularModuleCup (ZMod 2) q 4 n (by omega)
        (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.snd : C(X × X, X)) a)
        (hE ▸ modTwoDiagonalClass I X) := by
  have step (r : ℕ) (hr : r = 4) (w : singularModuleCohomology (ZMod 2) r (X × X))
      (hw : singularModuleCup (ZMod 2) r q n (by omega) w
          (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.fst : C(X × X, X)) a) =
        singularModuleCup (ZMod 2) r q n (by omega) w
          (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.snd : C(X × X, X)) a)) :
      singularModuleCup (ZMod 2) 4 q n h (hr ▸ w)
          (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.fst : C(X × X, X)) a) =
        singularModuleCup (ZMod 2) 4 q n h (hr ▸ w)
          (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.snd : C(X × X, X)) a) := by
    subst r
    exact hw
  have hf := singularModuleCup_comm_modTwo (X := X × X) h (hE ▸ modTwoDiagonalClass I X)
    (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.fst : C(X × X, X)) a)
  have hs := singularModuleCup_comm_modTwo (X := X × X) h (hE ▸ modTwoDiagonalClass I X)
    (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.snd : C(X × X, X)) a)
  exact hf.trans ((step _ hE (modTwoDiagonalClass I X)
    (modTwoDiagonalClass_cup_fst_eq_snd I X q n (by omega) a)).trans hs.symm)

/-- The original middle coefficient is actual left slant by the genuine dual homology cycle. -/
@[expose] def modTwoDiagonalMiddleCoefficient (hE : Module.finrank ℝ E = 4)
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)) (i : ι) :
    singularModuleCohomology (ZMod 2) 2 X :=
  singularModuleLeftSlant (ZMod 2) 2 2 4 rfl (singularHomologyDualBasis (ZMod 2) 2 b i)
    (hE ▸ modTwoDiagonalClass I X)

variable [ChartedSpace Model4 X] [SimplyConnectedSpace X]

/-- Every actual middle class is reconstructed by cup evaluation
against the diagonal coefficients. -/
theorem modTwoDiagonalMiddleCoefficient_reconstruction (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X))
    (a : singularModuleCohomology (ZMod 2) 2 X) :
    a = ∑ i, singularModuleEvaluation (ZMod 2) 4
      (singularModuleCup (ZMod 2) 2 2 4 rfl a (modTwoDiagonalMiddleCoefficient I X hE b i))
        (integralHomologyModTwoMap X 4 u) • b i := by
  let d : singularModuleCohomology (ZMod 2) 4 (X × X) := hE ▸ modTwoDiagonalClass I X
  let T := modTwoTopClass X u hu
  let z := integralHomologyModTwoMap X 4 u
  let c := modTwoDiagonalMiddleCoefficient I X hE b
  let v := singularModuleLeftSlant (ZMod 2) 4 0 4 rfl z d
  have hd : d = singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X) T +
      (∑ i, singularModuleCross (ZMod 2) 2 2 4 rfl (b i) (c i)) +
      singularModuleCross (ZMod 2) 4 0 4 rfl T v :=
    modTwoDiagonalClass_decomposition I X hE u hu (Classical.arbitrary X) b
  have hT : singularModuleEvaluation (ZMod 2) 4 T z = 1 := by
    rw [← modTwoTopEvaluationEquiv_singularEvaluation X u hu]
    exact (modTwoTopEvaluationEquiv X u hu).apply_symm_apply 1
  have hp' := modTwoDiagonalClass_projection_action_four I X hE 2 6 rfl a
  have hs := congrArg (fun w : singularModuleCohomology (ZMod 2) 6 (X × X) ↦
    singularModuleSlant (ZMod 2) 2 4 6 rfl w z) hp'
  exact (singularModuleSlant_fst_cup_expansion_four T z hT b c v d hd a).symm.trans
    (hs.trans (singularModuleSlant_snd_cup_expansion_four T z b c v d hd a))

/-- The middle coefficient classes of the actual diagonal class are cup-dual to the chosen basis. -/
theorem modTwoDiagonalMiddleCoefficient_pairing (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)) (i j : ι) :
    singularModuleEvaluation (ZMod 2) 4
      (singularModuleCup (ZMod 2) 2 2 4 rfl (b j) (modTwoDiagonalMiddleCoefficient I X hE b i))
        (integralHomologyModTwoMap X 4 u) = if j = i then 1 else 0 := by
  have he := congrArg (fun a ↦ b.repr a i)
    (modTwoDiagonalMiddleCoefficient_reconstruction I X hE u hu b (b j))
  simpa [Finsupp.single_apply] using he.symm

end Smoothability
