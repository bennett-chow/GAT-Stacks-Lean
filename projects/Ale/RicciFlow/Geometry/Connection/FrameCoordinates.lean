/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTorsion
import DifferentialGeometry.Geometry.Metric.Evaluation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The actual Euclidean coframe of a smooth orthonormal frame

The coordinate map is constructed from actual metric pairings and its inverse
from the actual frame. It preserves the metric norm without changing the
ambient tangent-space topology. Smoothness is proved on arbitrary smooth
sections in both directions. No connection or torsion assumption is needed.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- Actual Euclidean coefficient coordinates of the metric orthonormal frame. -/
def metricFrameCoordinates (x : M) : TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun v := WithLp.toLp 2 (fun i => g.inner x v (X i x))
      invFun a := ∑ i, a i • X i x
      left_inv v := sum_inner_smul_eq g X hframe horth x v
      right_inv a := by
        ext i
        change g.inner x (∑ j, a j • X j x) (X i x) = a i
        simp only [map_sum, sum_apply, map_smul, _root_.smul_apply,
          horth, smul_eq_mul, mul_ite, mul_one, mul_zero]
        simp
      map_add' v w := by ext i; simp [map_add]
      map_smul' a v := by ext i; simp [map_smul] }

theorem metricFrameCoordinates_apply (x : M) (v : TangentSpace I x) (i : ι) :
    metricFrameCoordinates g X hframe horth x v i = g.inner x v (X i x) := rfl

theorem metricFrameCoordinates_symm_apply (x : M) (a : EuclideanSpace ℝ ι) :
    (metricFrameCoordinates g X hframe horth x).symm a = ∑ i, a i • X i x := rfl

/-- The constructed coefficient norm is exactly the actual metric fiber norm. -/
theorem norm_metricFrameCoordinates (x : M) (v : TangentSpace I x) :
    ‖metricFrameCoordinates g X hframe horth x v‖ = Real.sqrt (g.inner x v v) := by
  have he : g.inner x v v = ∑ i, (g.inner x v (X i x))^2 := by
    calc
      _ = g.inner x (∑ i, g.inner x v (X i x) • X i x) v := by
        rw [sum_inner_smul_eq g X hframe horth]
      _ = _ := by
        simp only [map_sum, sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [g.symm x (X i x) v, pow_two]
  have hn := EuclideanSpace.real_norm_sq_eq (metricFrameCoordinates g X hframe horth x v)
  simp only [metricFrameCoordinates_apply] at hn
  rw [he, ← hn]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- Applying the actual coframe to any smooth tangent field is smooth. -/
theorem contMDiff_metricFrameCoordinates_apply
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞
      (fun x => metricFrameCoordinates g X hframe horth x (Y x)) := by
  have hp : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (fun x i => g.inner x (Y x) (X i x)) :=
    contMDiff_pi_space.mpr (fun i => Geometry.Metric.contMDiff_metric_inner g Y (X i))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.contDiff.contMDiff.comp hp

/-- Smooth Euclidean coefficient functions reconstruct actual smooth tangent fields. -/
theorem contMDiff_metricFrameCoordinates_symm_apply
    {a : M → EuclideanSpace ℝ ι} (ha : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ a) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, (metricFrameCoordinates g X hframe horth x).symm (a x)⟩ :
        TangentBundle I M)) := by
  have hp : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (fun x i => a x i) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).contDiff.contMDiff.comp ha
  exact ContMDiff.sum_section (fun i (_ : i ∈ Finset.univ) =>
    (contMDiff_pi_space.mp hp i).smul_section (X i).contMDiff)

end DifferentialGeometry
