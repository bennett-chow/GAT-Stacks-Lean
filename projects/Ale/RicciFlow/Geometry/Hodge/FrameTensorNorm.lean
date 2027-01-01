/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTensorProjection
import RicciFlow.Analysis.InnerProductSpace.OrderedBilinearNorm

/-! # Exact norm of a tensor synthesized from scalar two-forms

The tensor uses every ordered pair of input indices, whereas the scalar
two-form metric includes the factor 1/2. The resulting factor is explicit.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual synthesized tensor norm is the square root of twice the
sum of the actual normalized scalar two-form squared norms. -/
theorem orderedBilinearNorm_frameTensor_eq
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 2) (x : M) :
    orderedBilinearNorm (g.inner x) (fun i => X i x) (frameTensor X α x) =
      Real.sqrt (2 * ∑ a, (normalizedMetric g 2).inner x (α a x) (α a x)) := by
  have h (a : ι) : (∑ i, ∑ j, (α a x ![X i x, X j x]) ^ 2) =
      2 * (normalizedMetric g 2).inner x (α a x) (α a x) := by
    rw [normalizedMetric_inner_eq_coefficients g X hframe horth]
    norm_num [← mul_assoc]
    rw [Tensor0SBundle.sum_fin_two_fun]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [← pow_two]
    congr 2
    ext k
    fin_cases k <;> rfl
  simp only [orderedBilinearNorm, frameTensor_inner g X horth]
  congr 1
  calc
    _ = ∑ i, ∑ a, ∑ j, (α a x ![X i x, X j x]) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, (α a x ![X i x, X j x]) ^ 2 := Finset.sum_comm
    _ = _ := by simp_rw [h]; exact (Finset.mul_sum ..).symm

end DifferentialGeometry.Geometry.Hodge.Frame
