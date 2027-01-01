/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelFrame
import DifferentialGeometry.Geometry.Metric.Scaling
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Actual constant normalization of an orthonormal parallelism

Multiplying frame vectors by `B` and the metric by `B⁻²` preserves the
original connection. Thus its flatness and smoothness require no transfer
theorem, and the same constant deck matrices act on the normalized frame.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.SmoothOrthonormalParallelism
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [DecidableEq ι]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem normalized_isFrame (P : SmoothOrthonormalParallelism I M ι)
    {B : ℝ} (hB : 0 < B) :
    IsLocalFrameOn I E ∞ (fun i x => (B • P.frame i) x) univ := by
  constructor
  · intro x hx
    let b := (P.isFrame.toBasisAt hx).unitsSMul (fun _ => Units.mk0 B hB.ne')
    have hb : (b : ι → TangentSpace I x) = fun i => (B • P.frame i) x := by
      ext i
      simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
        IsLocalFrameOn.toBasisAt_coe]
      rfl
    rw [← hb]
    exact b.linearIndependent
  · intro x hx
    let b := (P.isFrame.toBasisAt hx).unitsSMul (fun _ => Units.mk0 B hB.ne')
    have hb : (b : ι → TangentSpace I x) = fun i => (B • P.frame i) x := by
      ext i
      simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
        IsLocalFrameOn.toBasisAt_coe]
      rfl
    rw [← hb]
    exact b.span_eq.ge
  · intro i
    exact (B • P.frame i).contMDiff.contMDiffOn

/-- Actual diameter normalization of a parallelism: metric `B⁻²g`, frame
`B X`, and exactly the original connection. -/
def normalize (P : SmoothOrthonormalParallelism I M ι) (B : ℝ) (hB : 0 < B) :
    SmoothOrthonormalParallelism I M ι where
  metric := scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) P.metric
  connection := P.connection
  frame i := B • P.frame i
  isFrame := normalized_isFrame P hB
  orthonormal x i j := by
    change (B⁻¹ ^ 2) * P.metric.inner x (B • P.frame i x) (B • P.frame j x) = _
    simp only [map_smul, smul_apply, smul_eq_mul, P.orthonormal]
    field_simp
  parallel i x := by
    change P.connection (B • (P.frame i : ∀ x, TangentSpace I x)) x = 0
    rw [P.connection.isCovariantDerivativeOnUniv.smul_const B
      ((P.frame i).contMDiff.mdifferentiable (by simp) x), P.parallel, smul_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp]
theorem normalize_metric (P : SmoothOrthonormalParallelism I M ι) (B : ℝ) (hB : 0 < B) :
    (P.normalize B hB).metric =
      scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) P.metric := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp]
theorem normalize_connection (P : SmoothOrthonormalParallelism I M ι) (B : ℝ) (hB : 0 < B) :
    (P.normalize B hB).connection = P.connection := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp]
theorem normalize_frame (P : SmoothOrthonormalParallelism I M ι) (B : ℝ) (hB : 0 < B)
    (i : ι) (x : M) : (P.normalize B hB).frame i x = B • P.frame i x := rfl

omit [T2Space M] in
/-- The full ordered Hilbert--Schmidt torsion norm scales by `B` in the
actual normalized metric and frame. -/
theorem normalize_torsion_norm [Fintype ι]
    (P : SmoothOrthonormalParallelism I M ι) (B : ℝ) (hB : 0 < B) (x : M) :
    Real.sqrt (∑ i, ∑ j, (P.normalize B hB).metric.inner x
      ((P.normalize B hB).connection.torsion x
        ((P.normalize B hB).frame i x) ((P.normalize B hB).frame j x))
      ((P.normalize B hB).connection.torsion x
        ((P.normalize B hB).frame i x) ((P.normalize B hB).frame j x))) =
    B * Real.sqrt (∑ i, ∑ j, P.metric.inner x
      (P.connection.torsion x (P.frame i x) (P.frame j x))
      (P.connection.torsion x (P.frame i x) (P.frame j x))) := by
  have hs (i j : ι) : (P.normalize B hB).metric.inner x
      ((P.normalize B hB).connection.torsion x
        ((P.normalize B hB).frame i x) ((P.normalize B hB).frame j x))
      ((P.normalize B hB).connection.torsion x
        ((P.normalize B hB).frame i x) ((P.normalize B hB).frame j x)) =
      B ^ 2 * P.metric.inner x
        (P.connection.torsion x (P.frame i x) (P.frame j x))
        (P.connection.torsion x (P.frame i x) (P.frame j x)) := by
    simp only [normalize_metric, normalize_connection, normalize_frame,
      scaleMetric_inner, map_smul, smul_apply, smul_eq_mul]
    field_simp
  simp_rw [hs]
  simp_rw [← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Constant normalization preserves the exact original metric symmetry and
constant frame rows of any map. -/
theorem normalize_symmetry [Fintype ι]
    (P : SmoothOrthonormalParallelism I M ι) (B : ℝ) (hB : 0 < B)
    (τ : M → M) (A : ι → ι → ℝ)
    (hg : ∀ x v w, P.metric.inner (τ x) (mfderiv I I τ x v) (mfderiv I I τ x w) =
      P.metric.inner x v w)
    (hX : ∀ i x, mfderiv I I τ x (P.frame i x) =
      ∑ j, A i j • P.frame j (τ x)) :
    (∀ x v w, (P.normalize B hB).metric.inner (τ x)
      (mfderiv I I τ x v) (mfderiv I I τ x w) =
        (P.normalize B hB).metric.inner x v w) ∧
    ∀ i x, mfderiv I I τ x ((P.normalize B hB).frame i x) =
      ∑ j, A i j • (P.normalize B hB).frame j (τ x) := by
  constructor
  · intro x v w
    simp only [normalize_metric, scaleMetric_inner, hg]
  · intro i x
    simp only [normalize_frame, map_smul, hX, Finset.smul_sum, smul_comm B]

end DifferentialGeometry.SmoothOrthonormalParallelism
