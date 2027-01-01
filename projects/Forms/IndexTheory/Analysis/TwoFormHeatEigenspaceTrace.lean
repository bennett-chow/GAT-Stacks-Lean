import IndexTheory.Analysis.HilbertBasisSubspaceTrace
import IndexTheory.Analysis.TwoFormResolventStarTrace
import IndexTheory.Analysis.TwoFormHeatSemigroup

/-! # Eigenspace sums of the actual star-inserted heat diagonal -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

/-- Summing over all multiplicity indices computes the finite trace of the
actual geometric star on the completed resolvent eigenspace. -/
theorem sum_twoFormStar_eigenbasis_eq_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap) :
    (∑ j : Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
      ⟪metricHodgeStarTwoFormL2 g o (twoFormCurvatureShiftedResolventEigenbasis g ⟨μ, j⟩),
        twoFormCurvatureShiftedResolventEigenbasis g ⟨μ, j⟩⟫_ℝ) =
    LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
      (metricHodgeStarResolventEigenspaceTwoForm g o
        (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g μ.property))).toLinearMap := by
  let : NormedAddCommGroup (DifferentialGeometry.Integral.L2.TensorL2 0 2 g) := inferInstance
  let : NormedSpace ℝ (DifferentialGeometry.Integral.L2.TensorL2 0 2 g) := inferInstance
  let : InnerProductSpace ℝ (DifferentialGeometry.Integral.L2.TensorL2 0 2 g) := inferInstance
  let : NormedAddCommGroup (tensorL2AlternatingProjection g 2).range := inferInstance
  let : InnerProductSpace ℝ (tensorL2AlternatingProjection g 2).range := inferInstance
  let : FiniteDimensional ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :=
    twoFormCurvatureShiftedResolvent_eigenspace_finiteDimensional g μ
  let S := eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap (μ : ℝ)
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let i : Fin (Module.finrank ℝ S) →
      (Σ ν : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap ν))) :=
    fun j => ⟨μ, j⟩
  have hi : Function.Injective i := by
    intro j k h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hm : ∀ j, b (i j) ∈ S := fun j =>
    mem_eigenspace_iff.mpr (twoFormCurvatureShiftedResolventEigenbasis_apply g ⟨μ, j⟩)
  have hc : Fintype.card (Fin (Module.finrank ℝ S)) = Module.finrank ℝ S :=
    Fintype.card_fin _
  have h := b.sum_inner_eq_trace_on_subspace S i hi hm hc
    (metricHodgeStarResolventEigenspaceTwoForm g o
      (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g μ.property))).toLinearMap
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  exact (real_inner_comm _ _).trans
    (congrArg (fun z : (tensorL2AlternatingProjection g 2).range => ⟪b (i j), z⟫_ℝ)
      (metricHodgeStarResolventEigenspaceTwoForm_coe g o
        (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g μ.property))
        ⟨b (i j), hm j⟩).symm)

/-- The actual heat diagonal restricted to one full eigenspace is its star
trace multiplied by the corresponding heat weight. -/
theorem sum_twoFormStarHeat_eigenbasis_eq_weight_mul_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t)
    (μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap) :
    (∑ j : Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
      ⟪metricHodgeStarTwoFormL2 g o
        (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g ⟨μ, j⟩)),
        twoFormCurvatureShiftedResolventEigenbasis g ⟨μ, j⟩⟫_ℝ) =
    Real.exp (-((μ : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
      LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
        (metricHodgeStarResolventEigenspaceTwoForm g o
          (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g μ.property))).toLinearMap := by
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let w := Real.exp (-((μ : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)
  calc
    _ = ∑ j : Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
        w * ⟪metricHodgeStarTwoFormL2 g o (b ⟨μ, j⟩), b ⟨μ, j⟩⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro j _
      have he := twoFormHeatSemigroup_apply_basis g o ht ⟨μ, j⟩
      calc
        _ = ⟪metricHodgeStarTwoFormL2 g o (w • b ⟨μ, j⟩), b ⟨μ, j⟩⟫_ℝ :=
          congrArg (fun z => ⟪metricHodgeStarTwoFormL2 g o z, b ⟨μ, j⟩⟫_ℝ) he
        _ = _ := by
          rw [map_smul]
          exact real_inner_smul_left (metricHodgeStarTwoFormL2 g o (b ⟨μ, j⟩)) (b ⟨μ, j⟩) w
    _ = w * (∑ j : Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
        ⟪metricHodgeStarTwoFormL2 g o (b ⟨μ, j⟩), b ⟨μ, j⟩⟫_ℝ) := (Finset.mul_sum ..).symm
    _ = _ := congrArg (w * ·) (sum_twoFormStar_eigenbasis_eq_trace g o μ)

end IndexTheory.Analysis
