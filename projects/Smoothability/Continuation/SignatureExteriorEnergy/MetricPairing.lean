import Continuation.SignatureTensorMetrics.ExteriorComparison
import Continuation.SignatureSmoothHodge.OddForms
import Continuation.SignatureScalarProduct.Frame
import Continuation.SignatureCurvaturePotential.InnerRegularity

/-! The original musical exterior pairing and its exact ordered tensor normalization. -/
noncomputable section
open Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical exterior inner product on covariant alternating tensors,
transported through the musical equivalence for the actual metric. -/
def metricExteriorInnerAt {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : ℝ := by
  letI : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  letI : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  exact ⟪(exteriorPower.musicalEquiv k).symm α, (exteriorPower.musicalEquiv k).symm β⟫

theorem metricExteriorInnerAt_symm {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α β = metricExteriorInnerAt g x β α := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  exact real_inner_comm _ _

@[simp] theorem metricExteriorInnerAt_neg_neg {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (-α) (-β) = metricExteriorInnerAt g x α β := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]

theorem metricExteriorInnerAt_add_left {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β γ : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (α + β) γ =
      metricExteriorInnerAt g x α γ + metricExteriorInnerAt g x β γ := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simp only [map_add, inner_add_left]

theorem metricExteriorInnerAt_smul_left {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (c • α) β = c * metricExteriorInnerAt g x α β := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simp only [map_smul, real_inner_smul_left]

@[simp] theorem metricExteriorInnerAt_zero_left {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x 0 α = 0 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simp only [_root_.map_zero, inner_zero_left]

theorem metricExteriorInnerAt_self_nonneg {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    0 ≤ metricExteriorInnerAt g x α α := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  exact real_inner_self_nonneg

@[simp] theorem metricExteriorInnerAt_self_eq_zero {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α α = 0 ↔ α = 0 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  rw [inner_self_eq_zero]
  exact (exteriorPower.musicalEquiv k).symm.map_eq_zero_iff

/-- The exterior inner product is the ordered-tuple contraction divided by `k!`. -/
theorem factorial_mul_metricExteriorInnerAt {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (k.factorial : ℝ) * metricExteriorInnerAt g x α β =
      ∑ j : Fin k → ι, α (fun i => b (j i)) * β (fun i => b (j i)) := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let e := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  simpa only [metricExteriorInnerAt, e, Module.Basis.coe_toOrthonormalBasis] using
    (exteriorPower.sum_mul_eq_factorial_mul_inner k e α β).symm


private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- All ordered tensor slots count each increasing tuple exactly a degree factorial times. -/
theorem inner0S_eq_factorial_mul_metricExteriorInnerAt {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M) (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    inner0S g x k α.toContinuousMultilinearMap β.toContinuousMultilinearMap =
      (k.factorial : ℝ) * metricExteriorInnerAt g x α β := by
  classical
  let b := Geometry.Connection.smoothOrthoFrameBasis g x
  have hb (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [b, Geometry.Connection.smoothOrthoFrameBasis_apply] using
      Geometry.Connection.smoothOrthoFrame_orthonormal_at_center g x i j
  exact (inner0S_eq_sum_orthonormalBasis g x k b hb
    α.toContinuousMultilinearMap β.toContinuousMultilinearMap).trans
    (factorial_mul_metricExteriorInnerAt g x b hb α β).symm

/-- The smoothness of the original musical pairing follows from the smooth ordered metric
and the proved factorial comparison, including in degree zero. -/
theorem contMDiff_metricExteriorInnerAt {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M k) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => metricExteriorInnerAt g x (α x) (β x)) := by
  let A : Tensor0SField ∞ k (I := I) (M := M) := AlternatingSection.toMultilinearSection α
  let B : Tensor0SField ∞ k (I := I) (M := M) := AlternatingSection.toMultilinearSection β
  have h : (fun x => metricExteriorInnerAt g x (α x) (β x)) =
      fun x => (k.factorial : ℝ)⁻¹ * inner0S g x k (A x) (B x) := by
    funext x
    change _ = (k.factorial : ℝ)⁻¹ *
      inner0S g x k (α x).toContinuousMultilinearMap (β x).toContinuousMultilinearMap
    rw [inner0S_eq_factorial_mul_metricExteriorInnerAt, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_mul]
  rw [h]
  exact contMDiff_const.mul (contMDiff_inner0S g _ _ A.contMDiff B.contMDiff)

end IndexTheory
