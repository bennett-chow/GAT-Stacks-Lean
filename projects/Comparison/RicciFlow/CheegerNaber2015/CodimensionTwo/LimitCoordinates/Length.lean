import DifferentialGeometry.Geometry.Metric.Distance.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Intrinsic length distance for limiting continuous metric coefficients. -/
noncomputable section
open Manifold MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Length distance defined by a field of squared tangent lengths. The infimum over
C¹ paths is the same one used by the native Riemannian distance. -/
def quadraticLengthEDist (Q : ∀ z : M, TangentSpace I z → ℝ) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : Path x y) (_ : CMDiff 1 γ), ∫⁻ t, ENNReal.ofReal
    (Real.sqrt (Q (γ t) (mfderiv% γ t 1)))

/-- For a smooth metric this recovers its intrinsic distance exactly. -/
theorem quadraticLengthEDist_inner [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) (x y : M) :
    quadraticLengthEDist I (fun z v => g.inner z v v) x y = riemannianEDistOf g x y :=
  (edistOf_iInf g x y).symm

/-- A pointwise comparison of squared lengths bounds the entire intrinsic distance,
including on a restricted coordinate domain where minimizing paths might fail to exist. -/
theorem quadraticLengthEDist_le_mul_of_le {P Q : ∀ z : M, TangentSpace I z → ℝ}
    {C : ℝ} (hC : 0 < C) (h : ∀ z v, P z v ≤ C ^ 2 * Q z v) (x y : M) :
    quadraticLengthEDist I P x y ≤ ENNReal.ofReal C * quadraticLengthEDist I Q x y := by
  let c := ENNReal.ofReal C
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hf : c ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold quadraticLengthEDist
  rw [ENNReal.mul_iInf_of_ne hc hf]
  apply iInf_mono
  intro γ
  rw [ENNReal.mul_iInf_of_ne hc hf]
  apply iInf_mono
  intro _
  rw [← lintegral_const_mul' c _ hf]
  apply lintegral_mono
  intro t
  apply (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (h (γ t) _))).trans_eq
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le, ENNReal.ofReal_mul hC.le]

end DifferentialGeometry
