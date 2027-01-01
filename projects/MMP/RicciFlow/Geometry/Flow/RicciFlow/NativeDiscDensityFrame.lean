/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLiftSections

/-! # Density in a normalized reference frame -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Transfer a real determinant lower bound from any fixed
frame to one normalized for the reference metric. -/
def nativeDiscDensityFrameContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (a : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (g h : E →L[ℝ] E →L[ℝ] ℝ) (l : ℝ),
    (∀ v w, h v w = h w v) → (∀ v, v ≠ 0 → 0 < h v v) →
    l * (Matrix.of (fun i j => h (a i) (a j))).det ≤
      (Matrix.of (fun i j => g (a i) (a j))).det →
    ∃ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Matrix.of (fun i j => h (e i) (e j)) = 1 ∧
      l ≤ (Matrix.of (fun i j => g (e i) (e j))).det

/-- Use the identity differential to change only the basis.
The orientation disappears on squaring the real determinant. -/
theorem native_disc_density_frame : nativeDiscDensityFrameContract := by
  intro E _ _ _ a g h l hs hp hd
  obtain ⟨e, he⟩ := native_disc_normalize h hs hp
  refine ⟨e, he, ?_⟩
  let K := ContinuousLinearMap.id ℂ E
  let D := ‖K.det‖ ^ 4 * (a.toMatrix e).det ^ 2
  have hchange (G : E →L[ℝ] E →L[ℝ] ℝ) :
      (Matrix.of (fun i j => G (e i) (e j))).det =
        (Matrix.of (fun i j => G (a i) (a j))).det * D := by
    unfold D
    rw [← mul_assoc]
    exact (native_disc_jacobian_change a e K G).2
  have hh := hchange h
  rw [he, Matrix.det_one] at hh
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    l = l * 1 := (mul_one _).symm
    _ = l * (Matrix.of (fun i j => h (a i) (a j))).det * D := by rw [hh, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hd hD).trans_eq (hchange g).symm

end DifferentialGeometry.PDE.RicciFlow
end
