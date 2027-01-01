/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedSobolev
import RicciFlow.Analysis.InnerProductSpace.BilinearBound

/-! # Uniform-density bounds for the actual weighted Sobolev forms

Although the construction of the weighted Dirichlet form uses a derivative of
the density, its operator norm depends only on the density's supremum norm.
These estimates apply on the same fixed Sobolev completion for every weight.
-/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The norm of the actual weighted Dirichlet form on H1 is bounded by the
supremum norm of the weight; no derivative of the weight enters this bound. -/
theorem norm_weightedDirichletForm_le (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) : ‖weightedDirichletForm g ρ‖ ≤ ‖(ρ : C(M, ℝ))‖ := by
  apply ContinuousLinearMap.norm_le_of_symmetric_diagonal_bound _
    (weightedDirichletForm_symm g ρ) (norm_nonneg _)
  intro u
  refine UniformSpace.Completion.induction_on
    (p := fun u : H1Compl g => |weightedDirichletForm g ρ u u| ≤
      ‖(ρ : C(M, ℝ))‖ * ‖u‖ ^ 2) u ?_ ?_
  · exact isClosed_le
      (((weightedDirichletForm g ρ).continuous.clm_apply continuous_id).abs)
      (continuous_const.mul (continuous_norm.pow 2))
  · intro u
    change |weightedDirichletForm g ρ (smoothToH1Compl g u) (smoothToH1Compl g u)| ≤
      ‖(ρ : C(M, ℝ))‖ * ‖(u : H1Compl g)‖ ^ 2
    rw [weightedDirichletForm_smooth, UniformSpace.Completion.norm_coe,
      SmoothScalar.norm_sq_eq_inner_self]
    let e : M → ℝ := fun x => g.inner x (gradFun g u.toFun x) (gradFun g u.toFun x)
    have hi : Integrable (fun x => ρ x * e x) (riemannianVolumeMeasure I M g) :=
      (ρ.contMDiff.continuous.mul (u.continuous_inner_grad u)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he : ∀ x, 0 ≤ e x := fun x => metric_inner_self_nonneg g x _
    have hb : |∫ x, ρ x * e x ∂riemannianVolumeMeasure I M g| ≤
        ‖(ρ : C(M, ℝ))‖ * ∫ x, e x ∂riemannianVolumeMeasure I M g := by
      calc
        _ ≤ ∫ x, |ρ x * e x| ∂riemannianVolumeMeasure I M g := abs_integral_le_integral_abs
        _ ≤ ∫ x, ‖(ρ : C(M, ℝ))‖ * e x ∂riemannianVolumeMeasure I M g := by
          apply integral_mono hi.abs ((u.integrable_inner_grad u).const_mul _)
          intro x
          change |ρ x * e x| ≤ ‖(ρ : C(M, ℝ))‖ * e x
          rw [abs_mul, abs_of_nonneg (he x)]
          exact mul_le_mul_of_nonneg_right ((ρ : C(M, ℝ)).norm_coe_le_norm x) (he x)
        _ = _ := integral_const_mul _ _
    change |∫ x, ρ x * e x ∂riemannianVolumeMeasure I M g| ≤
      ‖(ρ : C(M, ℝ))‖ * ((∫ x, u.toFun x * u.toFun x ∂riemannianVolumeMeasure I M g) +
        ∫ x, e x ∂riemannianVolumeMeasure I M g)
    exact hb.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (integral_nonneg (fun x => mul_self_nonneg (u.toFun x))))
      (norm_nonneg _))

/-- The weighted L2 pairing, viewed on the fixed H1 space, has the same
supremum-weight bound. -/
theorem norm_weightedL2Form_le (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) : ‖weightedL2Form g ρ‖ ≤ ‖(ρ : C(M, ℝ))‖ := by
  apply ContinuousLinearMap.norm_le_of_symmetric_diagonal_bound _
    (weightedL2Form_symm g ρ) (norm_nonneg _)
  intro u
  refine UniformSpace.Completion.induction_on
    (p := fun u : H1Compl g => |weightedL2Form g ρ u u| ≤
      ‖(ρ : C(M, ℝ))‖ * ‖u‖ ^ 2) u ?_ ?_
  · exact isClosed_le (((weightedL2Form g ρ).continuous.clm_apply continuous_id).abs)
      (continuous_const.mul (continuous_norm.pow 2))
  · intro u
    change |weightedL2Form g ρ (smoothToH1Compl g u) (smoothToH1Compl g u)| ≤
      ‖(ρ : C(M, ℝ))‖ * ‖(u : H1Compl g)‖ ^ 2
    rw [weightedL2Form_smooth, UniformSpace.Completion.norm_coe,
      SmoothScalar.norm_sq_eq_inner_self]
    have hi : Integrable (fun x => ρ x * (u.toFun x * u.toFun x))
        (riemannianVolumeMeasure I M g) :=
      (ρ.contMDiff.continuous.mul (u.continuous_mul u)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hb : |∫ x, ρ x * (u.toFun x * u.toFun x) ∂riemannianVolumeMeasure I M g| ≤
        ‖(ρ : C(M, ℝ))‖ * ∫ x, u.toFun x * u.toFun x ∂riemannianVolumeMeasure I M g := by
      calc
        _ ≤ ∫ x, |ρ x * (u.toFun x * u.toFun x)| ∂riemannianVolumeMeasure I M g :=
          abs_integral_le_integral_abs
        _ ≤ ∫ x, ‖(ρ : C(M, ℝ))‖ * (u.toFun x * u.toFun x)
            ∂riemannianVolumeMeasure I M g := by
          apply integral_mono hi.abs ((u.integrable_mul u).const_mul _)
          intro x
          change |ρ x * (u.toFun x * u.toFun x)| ≤
            ‖(ρ : C(M, ℝ))‖ * (u.toFun x * u.toFun x)
          rw [abs_mul, abs_of_nonneg (mul_self_nonneg (u.toFun x))]
          exact mul_le_mul_of_nonneg_right ((ρ : C(M, ℝ)).norm_coe_le_norm x)
            (mul_self_nonneg _)
        _ = _ := integral_const_mul _ _
    change |∫ x, ρ x * (u.toFun x * u.toFun x) ∂riemannianVolumeMeasure I M g| ≤
      ‖(ρ : C(M, ℝ))‖ * ((∫ x, u.toFun x * u.toFun x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g u.toFun x) (gradFun g u.toFun x)
          ∂riemannianVolumeMeasure I M g)
    exact hb.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right u.integral_inner_grad_self_nonneg) (norm_nonneg _))

end RicciFlow.Analysis
