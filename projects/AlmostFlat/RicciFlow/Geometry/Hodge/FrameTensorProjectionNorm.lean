/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTensorProjection
import RicciFlow.Analysis.InnerProductSpace.OrderedBilinearNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Sharp ordered tensor norm bound for the actual mean projection

All ordered coefficients form one Euclidean vector. Its genuine Riemannian
mean is the coefficient vector of the projected tensor. The integral norm
inequality gives contraction with constant one, without an output-dimension
factor or a change to an operator norm.
-/

noncomputable section
open Bundle MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

private def tensorCoefficientVector
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : ι → DifferentialForm I M 2) (x : M) : EuclideanSpace ℝ (ι × ι × ι) :=
  WithLp.toLp 2 (fun p => formCoefficient X (α p.2.2) ![p.1, p.2.1] x)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Fintype ι] [DecidableEq ι] in
private theorem pairCoefficient_apply
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialForm I M 2) (x : M) (i j : ι) :
    formCoefficient X α ![i, j] x = α x ![X i x, X j x] := by
  change α x (fun a => X (![i, j] a) x) = _
  congr 1
  ext a
  fin_cases a <;> rfl

omit [CompactSpace M] in
private theorem norm_tensorCoefficientVector
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 2) (x : M) :
    ‖tensorCoefficientVector X α x‖ =
      orderedBilinearNorm (g.inner x) (fun i => X i x) (frameTensor X α x) := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ p : ι × ι × ι,
    ‖formCoefficient X (α p.2.2) ![p.1, p.2.1] x‖ ^ 2) = _
  simp only [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs, pairCoefficient_apply,
    orderedBilinearNorm, frameTensor_inner g X horth]

/-- The actual scalar Hilbert projections contract the supremum bound of
the full ordered tangent-tensor coefficient norm, with constant one. -/
theorem orderedBilinearNorm_frameTensorMeanProjection_le
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 2) {t : ℝ}
    (hbound : ∀ x, orderedBilinearNorm (g.inner x) (fun i => X i x) (frameTensor X α x) ≤ t)
    (x : M) :
    orderedBilinearNorm (g.inner x) (fun i => X i x)
      (frameTensorMeanProjection g X hframe horth α x) ≤ t := by
  let μ := riemannianVolumeMeasure I M g
  let : Nonempty M := ⟨x⟩
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hv : μ.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  have hInt (p : ι × ι × ι) : Integrable (fun y => tensorCoefficientVector X α y p) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (formCoefficient X (α p.2.2) ![p.1, p.2.1]).contMDiff.continuous
      (HasCompactSupport.of_compactSpace _)
  let β := fun k => frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (α k))
  have heq : tensorCoefficientVector X β x =
      (μ.real Set.univ)⁻¹ • ∫ y, tensorCoefficientVector X α y ∂μ := by
    ext p
    rw [PiLp.smul_apply, eval_integral_piLp hInt]
    change formCoefficient X (frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (α p.2.2))) ![p.1, p.2.1] x = _
    exact formCoefficient_frameMeanProjection_smooth g X hframe horth (α p.2.2)
      ![p.1, p.2.1] x
  change orderedBilinearNorm (g.inner x) (fun i => X i x) (frameTensor X β x) ≤ t
  rw [← norm_tensorCoefficientVector g X horth, heq, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (measureReal_nonneg))]
  have hi : ‖∫ y, tensorCoefficientVector X α y ∂μ‖ ≤ t * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y => by
      rw [norm_tensorCoefficientVector g X horth]
      exact hbound y)
  calc
    _ ≤ (μ.real Set.univ)⁻¹ * (t * μ.real Set.univ) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr measureReal_nonneg)
    _ = t := by field_simp

/-- The actual complementary tensor has ordered norm at most twice the
input supremum bound. The factor two follows from the proved genuine
projection contraction, not from a supplied projection estimate. -/
theorem orderedBilinearNorm_frameTensorMeanComplement_le
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 2) {t : ℝ}
    (hbound : ∀ x, orderedBilinearNorm (g.inner x) (fun i => X i x) (frameTensor X α x) ≤ t)
    (x : M) :
    orderedBilinearNorm (g.inner x) (fun i => X i x)
      (frameTensor X α x - frameTensorMeanProjection g X hframe horth α x) ≤ 2 * t := by
  have hneg (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
      orderedBilinearNorm (g.inner x) (fun i => X i x) (-B) =
        orderedBilinearNorm (g.inner x) (fun i => X i x) B := by
    simp only [orderedBilinearNorm, _root_.neg_apply, map_neg, neg_sq]
  rw [sub_eq_add_neg]
  calc
    _ ≤ orderedBilinearNorm (g.inner x) (fun i => X i x) (frameTensor X α x) +
        orderedBilinearNorm (g.inner x) (fun i => X i x)
          (-frameTensorMeanProjection g X hframe horth α x) := orderedBilinearNorm_add_le ..
    _ ≤ t + t := by
      rw [hneg]
      exact add_le_add (hbound x)
        (orderedBilinearNorm_frameTensorMeanProjection_le g X hframe horth α hbound x)
    _ = 2 * t := by ring

end DifferentialGeometry.Geometry.Hodge.Frame
