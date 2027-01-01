/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvaturePowerScaleModels

/-! Native model identities used by the complete genuine curvature consumers. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold ContinuousAlternatingMap
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry HermitianCurvatureModels
namespace HermitianCurvatureCandidates
universe uE uM

/-- A real linear potential has vanishing actual second exterior derivative. -/
theorem ddC_real_linear {n : ℕ} (l : Model n →L[ℝ] ℝ) (z : Model n) :
    ddC l z = 0 := by
  have hzero : alternatizeUncurryFin (0 : Model n →L[ℝ] RealForm n 1) = 0 :=
    (alternatizeUncurryFinCLM ℝ (Model n) ℝ).map_zero
  have hd : fderiv ℝ (l : Model n → ℝ) = fun _ => l := by
    funext y
    exact l.fderiv
  simpa [ddC, hd] using hzero

/-- The genuine quotient weight includes a nonconstant pluriharmonic frame factor. -/
theorem factorWeight_ddC (m : ℕ) (z : Z) :
    ddC (factorWeight m) z = ((3 : ℝ) * m - 2) • ddC q z := by
  let l : Z →L[ℝ] ℝ := (2 : ℝ) •
    (Complex.reCLM ∘L (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ)
  have hl : (fun y : Z => 2 * (y 0).re) = l := by rfl
  have he := FCapacityReferenceVolumeRicciProof.ddC_sub_fun isOpen_univ
    (((contDiff_const.mul q_smooth.contDiff).add contDiff_const).contDiffOn :
      ContDiffOn ℝ ∞ (fun y : Z => ((3 : ℝ)*m-2) * q y + ((m : ℝ)-1)) univ)
    (l.contDiff.contDiffOn) (mem_univ z)
  change ddC (fun y => ((3 : ℝ)*m-2) * q y + ((m : ℝ)-1) - l y) z = _
  rw [he, ddC_affine_gaussian, ddC_real_linear, sub_zero]

/-- The actual exp(z) factor gives the stated quotient curvature and positive gap. -/
theorem factor_model : HermitianLineCurvatureOriginal.FactorModel := by
  refine ⟨factor_map_smooth, ?_⟩
  intro m hm
  obtain ⟨RA, hRA, hAe⟩ := expMetric_curvature (factorWeight m) (factorWeight_smooth m)
  obtain ⟨RF, hRF, _⟩ := canonical_contract_restricted (E := Z) (F := ℂ) (V := L)
    (by simp) (weightMetric 2 1) (expWeightedLineMetric_hermitian _ _)
  obtain ⟨RH, hRH, _⟩ := canonical_contract_restricted (E := Z) (F := ℂ) (V := L)
    (by simp) (weightMetric 3 1) (expWeightedLineMetric_hermitian _ _)
  have hA (z : Z) : RA z = ((3 : ℝ)*m-2) • ddC q z := (hAe z).trans (factorWeight_ddC m z)
  have hF (z : Z) : RF z = (2 : ℝ) • ddC q z := weightMetric_curvature_value 2 1 RF hRF.1 z
  have hH (z : Z) : RH z = (3 : ℝ) • ddC q z := weightMetric_curvature_value 3 1 RH hRH.1 z
  refine ⟨RA, RF, RH, hRA, hRF, hRH, ?_, hA, ?_, ?_⟩
  · apply ContMDiffSection.ext
    intro z
    have hs : (((3 : ℝ)*m-2) • ddC q z) + ((2 : ℝ) • ddC q z) =
        (m : ℝ) • ((3 : ℝ) • ddC q z) := by
      rw [← add_smul, smul_smul]
      congr 1
      ring
    exact ((congrArg₂ (fun S T : RealForm 1 2 => S + T) (hA z) (hF z)).trans hs).trans
      (congrArg (fun T : RealForm 1 2 => (m : ℝ) • T) (hH z)).symm
  · intro z v v' w w'
    have hexp : star (Complex.exp (z 0)) * Complex.exp (z 0) =
        (Real.exp (2 * (z 0).re) : ℂ) := by
      change (starRingEnd ℂ) (Complex.exp (z 0)) * Complex.exp (z 0) = _
      rw [← Complex.normSq_eq_conj_mul_self, model_exp_normSq]
    have he : Real.exp (-(m : ℝ)*(3*q z+1)) * Real.exp (2*(z 0).re) =
        Real.exp (-factorWeight m z) * Real.exp (-(2*q z+1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold factorWeight
      ring
    have hc : (Real.exp (-(m : ℝ)*(3*q z+1)) : ℂ) *
        (Real.exp (2*(z 0).re) : ℂ) =
        (Real.exp (-factorWeight m z) : ℂ) * (Real.exp (-(2*q z+1)) : ℂ) := by
      exact_mod_cast he
    change _ = (complexPair ((expWeightedLineMetric (factorWeight m) _).inner z) v v' *
      complexPair ((expWeightedLineMetric (fun y => 2*q y+1) _).inner z) w w').re
    rw [expMetric_pair, expMetric_pair]
    simp only [factorMap, LinearEquiv.trans_apply, powerCoordinate,
      LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, smul_eq_mul,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.smulLeft_apply_apply,
      Units.smul_def,
      Units.val_mk0]
    have hcomplex :
        (Real.exp (-(m : ℝ)*(3*q z+1)) : ℂ) *
          (star (Complex.exp (z 0) * (v*w)) * (Complex.exp (z 0) * (v'*w'))) =
        ((Real.exp (-factorWeight m z) : ℂ) * (star v * v')) *
          ((Real.exp (-(2*q z+1)) : ℂ) * (star w * w')) := by
      simp only [star_mul]
      calc
        _ = ((Real.exp (-(m : ℝ)*(3*q z+1)) : ℂ) *
            (star (Complex.exp (z 0)) * Complex.exp (z 0))) *
            (star v * v' * (star w * w')) := by ring
        _ = _ := by rw [hexp, hc]; ring
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re hcomplex
  · intro z v hv
    have hval : RA z ![v, complexJ 1 v] = ((3 : ℝ)*m-2) * (2 * ‖v‖^2) := by
      calc
        _ = (((3 : ℝ)*m-2) • ddC q z) ![v, complexJ 1 v] :=
          congrArg (fun T : RealForm 1 2 => T ![v, complexJ 1 v]) (hA z)
        _ = _ := congrArg (fun a : ℝ => ((3 : ℝ)*m-2) * a) (ddC_norm_sq z v)
    rw [hval]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 < (3 : ℝ)*m-2 := by linarith
    positivity
end HermitianCurvatureCandidates
