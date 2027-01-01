/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceFatou

/-! # One-sided variance bound along a short intrinsic edge -/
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
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A reverse estimate for each of two moments controls the increment
by the variance at the first endpoint and a cubic remainder. -/
def nativeHeatEdgeContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ q B : ℝ, 0 < q → 0 ≤ B → ∀ u v w : M → ℝ,
    ContMDiff I 𝓘(ℝ, ℝ) 1 u → ContMDiff I 𝓘(ℝ, ℝ) 1 v →
    (∀ p, 2 * q * normGradSqFun g u p ≤ v p - u p ^ 2) →
    (∀ p, 2 * q * normGradSqFun g v p ≤ w p - v p ^ 2) →
    (∀ p, u p ^ 2 ≤ v p ∧ v p ≤ B ^ 2 ∧ w p ≤ (B ^ 2) ^ 2) →
    ∀ x y : M, ∀ d : ℝ, 0 ≤ d → riemannianEDistOf g x y ≤ ENNReal.ofReal d →
      (u y - u x) ^ 2 ≤ d ^ 2 *
        ((v x - u x ^ 2) / (2 * q) + 3 * B ^ 2 * d / (2 * q * Real.sqrt (2 * q)))

private lemma edge_variance {u v a b B r t : ℝ}
    (hu : |u| ≤ B) (ha : |a| ≤ B)
    (h1 : |u - a| ≤ B / t * r) (h2 : |v - b| ≤ B ^ 2 / t * r) :
    b - a ^ 2 ≤ v - u ^ 2 + 3 * B ^ 2 * r / t := by
  have hs : u ^ 2 - a ^ 2 ≤ B / t * r * (B + B) := by
    rw [sq_sub_sq, mul_comm (u + a)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h1 ((abs_add_le _ _).trans (add_le_add hu ha))
      (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hv := (abs_le.mp h2).1
  linarith only [hs, hv, show 3 * B ^ 2 * r / t =
    B / t * r * (B + B) + B ^ 2 / t * r by ring]

section
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private lemma edge_ball (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 1 u) (x y : M) {d ρ A : ℝ} (hd : 0 ≤ d) (hr : d < ρ)
    (hy : riemannianEDistOf g x y ≤ ENNReal.ofReal d) (ha : 0 ≤ A)
    (h : ∀ z, riemannianEDistOf g x z < ENNReal.ofReal ρ → normGradSqFun g u z ≤ A) :
    (u y - u x) ^ 2 ≤ d ^ 2 * A := by
  have hder (z) (hz : riemannianEDistOf g x z < ENNReal.ofReal ρ)
      (v : TangentSpace I z) :
      |(show ℝ from mfderiv I 𝓘(ℝ) u z v)| ≤ Real.sqrt A * Real.sqrt (g.inner z v v) := by
    rw [← inner_gradFun g u z v]
    exact (abs_inner_le_sqrt_mul_sqrt g z _ v).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h z hz)) (Real.sqrt_nonneg _))
  have hb := Geometry.abs_sub_le_mul_of_mfderiv_bound_on_ball g hu x
    (Real.sqrt_nonneg A) hder hd hr hy
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt ha, mul_comm] at hs

end

/-- Use the global bounds for the two moments only to control the
variance on a slightly larger ball. Then decrease its radius to d. -/
theorem native_heat_edge (g : SmoothRiemannianMetric I M) : nativeHeatEdgeContract g := by
  intro q B hq hb u v w hu hv hr hs hm x y d hd hy
  have hp := mul_pos two_pos hq
  have hB (z : M) : |u z| ≤ B :=
    abs_le.mpr (abs_le_of_sq_le_sq' ((hm z).1.trans (hm z).2.1) hb)
  let R := fun ρ => (v x - u x ^ 2) / (2 * q) +
    3 * B ^ 2 * ρ / (2 * q * Real.sqrt (2 * q))
  have ht : Tendsto (fun ρ => d ^ 2 * R ρ) (𝓝[>] d) (𝓝 (d ^ 2 * R d)) :=
    (show Continuous (fun ρ => d ^ 2 * R ρ) by unfold R; fun_prop).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hdρ : d < ρ := hρ
  have hρ' := hd.trans hdρ.le
  have hR : 0 ≤ R ρ := add_nonneg (div_nonneg (sub_nonneg.mpr (hm x).1) hp.le)
    (by positivity)
  apply edge_ball g hu x y hd hdρ hy hR
  intro z hz
  have h1 := native_intrinsic_heat g q B hq hb u v hu hr
    (fun p => (hm p).2.1) x z ρ hρ' hz.le
  have h2 := native_intrinsic_heat g q (B ^ 2) hq (sq_nonneg _) v w hv hs
    (fun p => (hm p).2.2) x z ρ hρ' hz.le
  have he := edge_variance (hB x) (hB z) h1 h2
  have hl := (le_div_iff₀' hp).mpr ((hr z).trans he)
  refine hl.trans_eq ?_
  unfold R
  rw [add_div, div_div, mul_comm (Real.sqrt _)]

end DifferentialGeometry.PDE.RicciFlow
end
