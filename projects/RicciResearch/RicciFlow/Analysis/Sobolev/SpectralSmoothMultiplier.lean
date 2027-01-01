/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ScalarSmulJet
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion

/-! Smooth scalar multiplication on each canonical integer Sobolev space.
These are laws for the existing bounded operator `appHs`, including its
compatibility with Sobolev inclusion and its inverse for reciprocal weights. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Multiplication by a product is composition of the two smooth multipliers. -/
theorem appHs_scalarCc_mul (g : SmoothRiemannianMetric I M) (n : ℕ)
    (a b : C^∞⟮I, M; ℝ⟯) :
    appHs g 0 0 n (scalarCc g (a * b)) =
      (appHs g 0 0 n (scalarCc g a)).comp (appHs g 0 0 n (scalarCc g b)) := by
  ext u : 1
  refine (ccToHsLin_dense g 0 (by positivity : (0 : ℝ) ≤ (n : ℝ))).induction_on u ?_ ?_
  · exact isClosed_eq (appHs g 0 0 n (scalarCc g (a * b))).continuous
      ((appHs g 0 0 n (scalarCc g a)).continuous.comp
        (appHs g 0 0 n (scalarCc g b)).continuous)
  intro S
  simp only [ccToHsLin_apply, ContinuousLinearMap.comp_apply,
    appHs_apply_ccTensorToHs, app_scalarCc]
  congr 1
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  change (a x * b x) • S.toSection x = a x • b x • S.toSection x
  exact mul_smul _ _ _

/-- The constant unit function induces the identity operator. -/
theorem appHs_scalarCc_one (g : SmoothRiemannianMetric I M) (n : ℕ) :
    appHs g 0 0 n (scalarCc g (1 : C^∞⟮I, M; ℝ⟯)) = ContinuousLinearMap.id ℝ _ := by
  ext u : 1
  refine (ccToHsLin_dense g 0 (by positivity : (0 : ℝ) ≤ (n : ℝ))).induction_on u ?_ ?_
  · exact isClosed_eq (appHs g 0 0 n (scalarCc g (1 : C^∞⟮I, M; ℝ⟯))).continuous
      continuous_id
  intro S
  simp only [ccToHsLin_apply, appHs_apply_ccTensorToHs, app_scalarCc,
    ContinuousLinearMap.id_apply]
  congr 1
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  change (1 : ℝ) • S.toSection x = S.toSection x
  exact one_smul ℝ _

/-- Smooth multiplication commutes with the canonical inclusion between
integer Sobolev orders. -/
theorem tensorHsInclusion_appHs_scalarCc (g : SmoothRiemannianMetric I M)
    (a : C^∞⟮I, M; ℝ⟯) (m n : ℕ) (hmn : m ≤ n) :
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn)).comp (appHs g 0 0 n (scalarCc g a)) =
    (appHs g 0 0 m (scalarCc g a)).comp
      (tensorHsInclusion (show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn)) := by
  ext u : 1
  refine (ccToHsLin_dense g 0 (by positivity : (0 : ℝ) ≤ (n : ℝ))).induction_on u ?_ ?_
  · exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  intro S
  simp only [ccToHsLin_apply, ContinuousLinearMap.comp_apply,
    appHs_apply_ccTensorToHs, tensorHsInclusion_ccTensorToHs]

/-- Reciprocal smooth weights give mutually inverse bounded operators on
 every integer Sobolev space. -/
def scalarHsSmoothMulEquiv (g : SmoothRiemannianMetric I M) (n : ℕ)
    (a b : C^∞⟮I, M; ℝ⟯) (hab : ∀ x, a x * b x = 1) :
    TensorHs g 0 0 (n : ℝ) ≃L[ℝ] TensorHs g 0 0 (n : ℝ) where
  toFun := appHs g 0 0 n (scalarCc g a)
  invFun := appHs g 0 0 n (scalarCc g b)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv u := by
    have hba : b * a = 1 := by ext x; change b x * a x = 1; rw [mul_comm, hab]
    have h := congrArg (fun L : TensorHs g 0 0 (n : ℝ) →L[ℝ] _ => L u)
      (appHs_scalarCc_mul g n b a)
    simpa only [hba, appHs_scalarCc_one, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] using h.symm
  right_inv u := by
    have hab' : a * b = 1 := by ext x; exact hab x
    have h := congrArg (fun L : TensorHs g 0 0 (n : ℝ) →L[ℝ] _ => L u)
      (appHs_scalarCc_mul g n a b)
    simpa only [hab', appHs_scalarCc_one, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] using h.symm
  continuous_toFun := (appHs g 0 0 n (scalarCc g a)).continuous
  continuous_invFun := (appHs g 0 0 n (scalarCc g b)).continuous

/-- The forward equivalence is the original smooth multiplier. -/
theorem scalarHsSmoothMulEquiv_apply (g : SmoothRiemannianMetric I M) (n : ℕ)
    (a b : C^∞⟮I, M; ℝ⟯) (hab : ∀ x, a x * b x = 1) (u : TensorHs g 0 0 (n : ℝ)) :
    scalarHsSmoothMulEquiv g n a b hab u = appHs g 0 0 n (scalarCc g a) u := rfl

/-- Its inverse is multiplication by the specified reciprocal weight. -/
theorem scalarHsSmoothMulEquiv_symm_apply (g : SmoothRiemannianMetric I M) (n : ℕ)
    (a b : C^∞⟮I, M; ℝ⟯) (hab : ∀ x, a x * b x = 1) (u : TensorHs g 0 0 (n : ℝ)) :
    (scalarHsSmoothMulEquiv g n a b hab).symm u = appHs g 0 0 n (scalarCc g b) u := rfl

end RicciFlow.Analysis
