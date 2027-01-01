/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTensorNorm
import RicciFlow.Geometry.Hodge.FrameTensorProjectionAlgebra
import RicciFlow.Geometry.Hodge.FrameTorsionProjection
import RicciFlow.Geometry.Hodge.FrameOperatorNorm

/-! # Exact scalar and tensor torsion fluctuation normalization

The actual tensor complement is synthesized from the actual scalar form
complements. Its ordered norm has exactly twice their squared normalized form
norm. Thus the geometric tensor hypothesis supplies the analytic fluctuation
hypothesis with no additional choice, derivative or dimension loss.
-/
noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- The actual complementary tensor has the exact scalar two-form normalization. -/
theorem orderedBilinearNorm_frameTensorMeanComplement_eq
    (α : ι → DifferentialForm I M 2) (x : M) :
    orderedBilinearNorm (g.inner x) (fun i => X i x)
      (frameTensor X α x - frameTensorMeanProjection g X hframe horth α x) =
      Real.sqrt (2 * ∑ a, (normalizedMetric g 2).inner x
        (frameMeanComplement g X hframe horth 2 (α a) x)
        (frameMeanComplement g X hframe horth 2 (α a) x)) := by
  have h := orderedBilinearNorm_frameTensor_eq g X hframe horth
    (fun a => frameMeanComplement g X hframe horth 2 (α a)) x
  have he : frameTensor X (fun a => frameMeanComplement g X hframe horth 2 (α a)) =
      frameTensor X α - frameTensorMeanProjection g X hframe horth α := by
    change frameTensor X (α - fun a => frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (α a))) = _
    exact frameTensor_sub X α _
  rw [he] at h
  exact h

variable [I.Boundaryless]

/-- The genuine ordered tensor fluctuation bound implies the actual scalar
fluctuation bound with the sharp factor one half. -/
theorem sum_torsionFluctuation_sq_le_of_tensor_bound
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) (x : M) {u : ℝ}
    (hQ : orderedBilinearNorm (g.inner x) (fun i => X i x)
      (D.torsion x - frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x) ≤ u) :
    ∑ a, (normalizedMetric g 2).inner x
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x)
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x) ≤ u ^ 2 / 2 := by
  rw [← frameTensor_torsionForm g D X hframe horth hD,
    orderedBilinearNorm_frameTensorMeanComplement_eq g X hframe horth] at hQ
  have hn : 0 ≤ ∑ a, (normalizedMetric g 2).inner x
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x)
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x) :=
    Finset.sum_nonneg fun a _ => normalizedMetric_inner_self_nonneg g 2 x _
  have h := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hQ)).mpr hQ
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) hn)] at h
  linarith

end DifferentialGeometry.Geometry.Hodge.Frame
