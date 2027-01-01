/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureModelBase
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureFactorModelGeometry

/-! Native model identities used by the complete genuine curvature consumers. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry HermitianCurvatureModels
namespace HermitianCurvatureCandidates
universe uE uM

/-- The actual affine Gaussian tensor powers carry every degree on one geometry. -/
theorem power_model : HermitianLineCurvatureOriginal.PowerModel := by
  obtain ⟨Rh, hRh, _⟩ := canonical_contract_restricted (E := Z) (F := ℂ) (V := L)
    (by simp) (weightMetric 1 0) (expWeightedLineMetric_hermitian _ _)
  have hr (z : Z) : Rh z = ddC q z := by
    simpa only [one_smul] using weightMetric_curvature_value 1 0 Rh hRh.1 z
  refine ⟨fun m => (m : ℝ) • Rh, ?_, ?_, ?_, ?_⟩
  · intro m
    exact canonicalPowerMetric_curvature m (weightMetric 1 0)
      (expWeightedLineMetric_hermitian _ _) Rh hRh
  · intro m z
    change (m : ℝ) • Rh z = _
    exact congrArg (fun T : RealForm 1 2 => (m : ℝ) • T) (hr z)
  · simp
  · intro m z v
    have hval : Rh z ![v, complexJ 1 v] = 2 * ‖v‖^2 :=
      (congrArg (fun T : RealForm 1 2 => T ![v, complexJ 1 v]) (hr z)).trans
        (ddC_norm_sq z v)
    change (m : ℝ) * (Rh z ![v, complexJ 1 v]) = _
    rw [hval]
    ring

/-- The genuine scalar norm of the exponential controls the nonconstant factor. -/
theorem model_exp_normSq (z : ℂ) : Complex.normSq (Complex.exp z) = Real.exp (2 * z.re) := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
  norm_num

/-- All positive prescribed degrees use the true exponential root. -/
theorem model_exp_root (m : ℕ) (hm : 0 < m) (a : ℝ) :
    Real.exp (a / (m : ℝ)) ^ m = Real.exp a := by
  rw [← Real.exp_nat_mul]
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp

/-- Nonconstant scaling and all positive roots retain the same Gaussian geometry. -/
theorem scale_root_model : HermitianLineCurvatureOriginal.ScaleRootModel := by
  constructor
  · obtain ⟨R, hR, _⟩ := canonical_contract_restricted (E := Z) (F := ℂ) (V := L)
      (by simp) (weightMetric 1 0) (expWeightedLineMetric_hermitian _ _)
    obtain ⟨S, hS, _⟩ := canonical_contract_restricted (E := Z) (F := ℂ) (V := L)
      (by simp) (weightMetric (-1) 0) (expWeightedLineMetric_hermitian _ _)
    have hr (z : Z) : R z = ddC q z := by
      simpa only [one_smul] using weightMetric_curvature_value 1 0 R hR.1 z
    have hs (z : Z) : S z = -ddC q z := by
      simpa only [neg_one_smul] using weightMetric_curvature_value (-1) 0 S hS.1 z
    refine ⟨R, S, hR, hS, ?_, hs, ?_⟩
    · intro z v w
      simp only [weightMetric, expWeightedLineMetric_inner, one_mul, neg_one_mul, add_zero, neg_neg]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · apply ContMDiffSection.ext
      intro z
      exact (show @Eq (RealForm 1 2) (S z) (-ddC q z) from hs z).trans
        ((neg_one_smul ℝ (ddC q z)).symm.trans
          (congrArg (fun T : RealForm 1 2 => (-1 : ℝ) • T) (hr z).symm))
  · intro m hm
    obtain ⟨R, hR, _⟩ := canonical_contract_restricted (E := Z) (F := ℂ) (V := L)
      (by simp) (weightMetric (1/(m : ℝ)) (1/(m : ℝ)))
      (expWeightedLineMetric_hermitian _ _)
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    refine ⟨R, hR, ?_, ?_⟩
    · intro z v w
      simp only [weightMetric, expMetric_pair, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, star_prod]
      have he : Real.exp (-(1 / (m : ℝ) * q z + 1 / (m : ℝ))) ^ m =
          Real.exp (-(1 * q z + 1)) := by
        have ha : -(1 / (m : ℝ) * q z + 1 / (m : ℝ)) =
            -(q z + 1) / (m : ℝ) := by ring
        rw [ha]
        simpa only [one_mul] using model_exp_root m hm (-(q z + 1))
      rw [← Complex.ofReal_pow, he]
    · intro z
      have hscalar : (m : ℝ) • ((1 / (m : ℝ)) • ddC q z) = ddC q z := by
        simp [smul_smul, hm0]
      exact (congrArg (fun T : RealForm 1 2 => (m : ℝ) • T)
        (weightMetric_curvature_value _ _ R hR.1 z)).trans hscalar
end HermitianCurvatureCandidates
