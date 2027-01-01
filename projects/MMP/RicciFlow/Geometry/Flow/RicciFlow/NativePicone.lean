/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

/-! # A compact test against a positive supersolution -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The positive test L need not have compact support. The lower
Laplacian bound is needed only on the support of the compact trial. -/
def nativePiconeContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (L z : C^∞⟮I, M; ℝ⟯) (c D : ℝ),
    (∀ x, 0 < L x) → HasCompactSupport z → 0 ≤ D →
    (∀ x ∈ tsupport z, c * L x ≤ D * (-ΔG g L x)) →
    c * (∫ x, z x ^ 2 ∂μ) ≤ D * ∫ x, normGradSqFun g z x ∂μ

open DifferentialGeometry.Analysis
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma picone_point (g : SmoothRiemannianMetric I M) (L z f : C^∞⟮I, M; ℝ⟯)
    (he : ∀ y, z y = L y * f y) (x : M) :
    g.inner x (gradFun g L x) (gradFun g (z * f) x) ≤ normGradSqFun g z x := by
  have hd := L.contMDiff.mdifferentiable (by simp) x
  have hz := z.contMDiff.mdifferentiable (by simp) x
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hgz : gradFun g z x = L x • gradFun g f x + f x • gradFun g L x := by
    rw [funext he]
    exact Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hd hf
  change g.inner x _ (gradFun g (fun y => z y * f y) x) ≤ _
  rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hz hf, normGradSqFun_def, hgz, he x]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm x (gradFun g f x) (gradFun g L x)]
  have hp := mul_nonneg (sq_nonneg (L x)) (metric_inner_self_nonneg g x (gradFun g f x))
  linarith only [hp]

/-- Use the compact test z(z/L). The discarded term in the gradient
calculation is L² times the squared gradient of z/L. -/
theorem native_picone (g : SmoothRiemannianMetric I M) : nativePiconeContract g := by
  unfold nativePiconeContract
  intro μ L z c D hL hz hD h
  let f : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => z x / L x, z.contMDiff.div₀ L.contMDiff fun x => (hL x).ne'⟩
  have he (x) : z x = L x * f x := (mul_div_cancel₀ (z x) (hL x).ne').symm
  have hs : HasCompactSupport (z * f : C^∞⟮I, M; ℝ⟯) := hz.mul_right
  obtain ⟨hi, hj, hg⟩ := compact_scalar_green g (gradG g L) (z * f) hs
  have hez : Integrable (normGradSqFun g z) μ := (compact_scalar_green g (gradG g z) z hz).1
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsq : Integrable (fun x => z x ^ 2) μ :=
    (z.contMDiff.continuous.pow 2).integrable_of_hasCompactSupport (by
      simp only [sq]
      exact hz.mul_right)
  have hb : c * (∫ x, z x ^ 2 ∂μ) ≤
      D * (-(∫ x, (z * f) x * ΔG g L x ∂μ)) := by
    rw [← integral_const_mul, ← integral_neg, ← integral_const_mul]
    apply integral_mono (hsq.const_mul c) (hj.neg.const_mul D)
    intro x
    change c * z x ^ 2 ≤ D * (-(z x * f x * ΔG g L x))
    by_cases hx : x ∈ tsupport z
    · have hx' := mul_le_mul_of_nonneg_right (h x hx)
        (mul_nonneg (hL x).le (sq_nonneg (f x)))
      rw [he x]
      linarith only [hx']
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hD)
  exact hg.ge.trans (integral_mono hi hez (picone_point g L z f he))

end DifferentialGeometry.PDE.RicciFlow
end
