/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartFormalCoefficients
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The exact original Dirac scalar-coordinate test identity -/
public section
noncomputable section
open Bundle TauCeti Module Set
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- Testing the ORIGINAL Dirac operator against a real scalar times one
original coordinate isolates the corresponding vector weak-equation component.
No derivative or regularity of the second spinor input is used. -/
theorem spinorDiracChartOperator_scalarTest_pairing (a b : M)
    (β : Basis (Fin 4) ℝ F) (η : F → ℝ) (y : F) (hη : DifferentiableAt ℝ η y)
    (δ : ℝ) (q : S) (i : Fin 4) :
    (δ : ℂ) * spinorHermitian
      (s.spinorDiracChartOperator a b (fun x => η x • (Pi.single i 1 : S)) y) q =
      (-(∑ j : Fin 4, fderiv ℝ η y (β j) •
        s.spinorDiracChartPrincipalCoefficient a b β j y (δ • q)) +
        η y • spinorHermitianAdjointRealCLM (s.spinorDiracChartZeroCoefficient a b y)
          (δ • q)) i := by
  let e : S := Pi.single i 1
  have hsingle (v : S) : spinorHermitian e v = v i := by
    change star (Pi.single i (1 : ℂ)) ⬝ᵥ v = v i
    simp only [Pi.star_single, star_one, single_dotProduct, one_mul]
  have hscaled (r : ℝ) (v : S) : spinorHermitian (r • e) v = r • v i := by
    calc
      spinorHermitian (r • e) v = r • spinorHermitian e v := by
        change spinorHermitianRealCLM (r • e) v = r • spinorHermitianRealCLM e v
        exact congrArg (fun f : S →L[ℝ] ℂ => f v) (map_smul spinorHermitianRealCLM r e)
      _ = _ := by rw [hsingle]
  have hmove (A : S →L[ℂ] S) (r : ℝ) (v : S) :
      spinorHermitian (A (r • e)) v = r • (spinorHermitianAdjointRealCLM A v) i := by
    rw [spinorHermitian_apply_adjoint]
    exact hscaled r _
  have hd : fderiv ℝ (fun x => η x • e) y = (fderiv ℝ η y).smulRight e :=
    fderiv_smul_const hη e
  calc
    (δ : ℂ) * spinorHermitian
        (s.spinorDiracChartOperator a b (fun x => η x • e) y) q =
        spinorHermitian (s.spinorDiracChartOperator a b (fun x => η x • e) y)
          (δ • q) := by
      change (δ : ℂ) * spinorHermitianRealCLM _ q = spinorHermitianRealCLM _ (δ • q)
      rw [map_smul]
      exact Complex.real_smul.symm
    _ = _ := by
      rw [s.spinorDiracChartOperator_eq_fixedDirections a b β]
      simp only [hd, ContinuousLinearMap.smulRight_apply, map_add, LinearMap.add_apply,
        map_sum, LinearMap.sum_apply, hmove,
        s.spinorHermitianAdjoint_spinorDiracChartPrincipalCoefficient,
        _root_.neg_apply, Pi.neg_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_neg, Finset.sum_neg_distrib]

end Smoothability.TangentSpinLift
