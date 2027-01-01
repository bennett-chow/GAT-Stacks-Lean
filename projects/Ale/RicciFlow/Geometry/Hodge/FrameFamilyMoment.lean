/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameFamilyWeight
import RicciFlow.Geometry.Hodge.FrameCovariantPairing

/-! # Exact first moment of the regularized form-family norm

The first moment is the original total squared L2 norm plus epsilon times
actual volume. A common measure scaling multiplies this exact quantity.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The actual regularized family first moment is exactly its true squared L2 norm plus
regularization times the original volume. -/
theorem integral_regularizedFormFamilyPower_one
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : σ → DifferentialForm I M k) (ε : ℝ) (hε : 0 < ε) :
    (∫ x, regularizedFormFamilyPower X α ε hε 1 x ∂riemannianVolumeMeasure I M g) =
      ε * (riemannianVolumeMeasure I M g Set.univ).toReal + ∑ a, l2Pairing g k (α a) (α a) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  simp only [regularizedFormFamilyPower_apply g X hframe horth, Real.rpow_one]
  rw [integral_add (integrable_const ε)
    (integrable_finsetSum _ fun a _ => integrable_normalizedMetric_inner g (α a) (α a)),
    integral_finsetSum _ (fun a _ => integrable_normalizedMetric_inner g (α a) (α a)),
    integral_const]
  simp only [smul_eq_mul, mul_comm]
  rfl

/-- The first-moment identity retains an actual nonnegative scaling of metric volume. -/
theorem integral_regularizedFormFamilyPower_one_smul
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : σ → DifferentialForm I M k) (ε : ℝ) (hε : 0 < ε)
    (b : ℝ) (hb : 0 ≤ b) :
    (∫ x, regularizedFormFamilyPower X α ε hε 1 x
      ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) =
      b * (ε * (riemannianVolumeMeasure I M g Set.univ).toReal +
        ∑ a, l2Pairing g k (α a) (α a)) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul,
    integral_regularizedFormFamilyPower_one g X hframe horth]

end DifferentialGeometry.Geometry.Hodge.Frame
