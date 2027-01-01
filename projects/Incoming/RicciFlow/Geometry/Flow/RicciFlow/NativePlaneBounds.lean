/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePlaneLift

/-! # A common bound for the three plane tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- The size controls both ordinary partial derivatives before drift subtraction. -/
def nativePlaneSize (f h : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ x y, |f x * h y| ≤ C ∧ |deriv f x * h y| ≤ C ∧ |f x * deriv h y| ≤ C

/-- All constants are fixed on the plane, before the geometric data. -/
def nativePlaneBoundsContract : Prop :=
  ∀ (f h : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    HasCompactSupport f → HasCompactSupport h →
    let D := nativePlaneDerivative
    ContDiff ℝ ∞ (D f) ∧ ContDiff ℝ ∞ (D h) ∧
    ∃ C : ℝ, 1 ≤ C ∧ nativePlaneSize f h C ∧
      nativePlaneSize (D f) h C ∧ nativePlaneSize f (D h) C

private lemma drift_test {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (nativePlaneDerivative f) ∧ HasCompactSupport (nativePlaneDerivative f) := by
  have hd : ContDiff ℝ ∞ (deriv f) :=
    ContDiff.deriv' (n := ∞) (by simpa using hf)
  exact ⟨hd.sub ((contDiff_id.div_const 2).mul hf),
    hc.deriv.sub (hc.mul_left (f := fun t : ℝ => t / 2))⟩

private lemma one_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C ∧ |deriv f x| ≤ C := by
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨b, hb⟩ := hc.deriv.exists_bound_of_continuous (hf.continuous_deriv (by simp))
  simp only [Real.norm_eq_abs] at ha hb
  exact ⟨max a b, fun x => ⟨(ha x).trans (le_max_left _ _), (hb x).trans (le_max_right _ _)⟩⟩

private lemma plane_size {f h : ℝ → ℝ} {a b C : ℝ}
    (ha : ∀ x, |f x| ≤ a ∧ |deriv f x| ≤ a)
    (hb : ∀ x, |h x| ≤ b ∧ |deriv h x| ≤ b) (hc : a * b ≤ C) :
    nativePlaneSize f h C := by
  intro x y
  have h0 := (abs_nonneg _).trans (ha x).1
  simp only [abs_mul]
  exact ⟨(mul_le_mul (ha x).1 (hb y).1 (abs_nonneg _) h0).trans hc,
    (mul_le_mul (ha x).2 (hb y).1 (abs_nonneg _) h0).trans hc,
    (mul_le_mul (ha x).1 (hb y).2 (abs_nonneg _) h0).trans hc⟩

/-- Derive compact support of the drift derivatives before choosing
a bound for the ordinary derivatives of all three products. -/
theorem native_plane_bounds : nativePlaneBoundsContract := by
  intro f h hf hh hfc hhc D
  obtain ⟨hf', hfc'⟩ := drift_test hf hfc
  obtain ⟨hh', hhc'⟩ := drift_test hh hhc
  obtain ⟨a, ha⟩ := one_bound hf hfc
  obtain ⟨b, hb⟩ := one_bound hh hhc
  obtain ⟨c, hc⟩ := one_bound hf' hfc'
  obtain ⟨d, hd⟩ := one_bound hh' hhc'
  refine ⟨hf', hh', max (max 1 (a * b)) (max (c * b) (a * d)), ?_,
    plane_size ha hb ?_, plane_size hc hb ?_, plane_size ha hd ?_⟩
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]

end DifferentialGeometry.PDE.RicciFlow
end
