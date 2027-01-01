/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSourceOffset
import RicciFlow.Analysis.ShiftedHeatComparison

/-! # Shifted row increments from the physical projected edge -/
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

/-- Orient the edge so its first pole is the later spatial parameter.
The proper lag is unchanged along this segment. -/
def nativeShiftedEdgeContract : Prop :=
  ∀ {U : Type*} [MeasurableSpace U] (μ : Measure U)
    {X Q : Type*} [MetricSpace Q] (p : X → Q) (q : ℝ) (k : X → Lp ℝ 2 μ)
    (z : ℝ → X) (j : ℝ), 0 < q → 0 ≤ j → nativeProjectedEdge μ p q k →
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      dist (p (z t)) (p (z s)) = j * (t - s) * Real.sqrt q) →
    let ν := fun t => nativeRowMeasure μ (k (z t))
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    ∀ (W : U → ℝ) (M : ℝ), Measurable W → 0 ≤ M → (∀ x, |W x| ≤ M) →
    ((∫ x, W x ∂ν t) - ∫ x, W x ∂ν s) ^ 2 ≤
      (j * (t - s)) ^ 2 * (((∫ x, W x ^ 2 ∂ν t) - (∫ x, W x ∂ν t) ^ 2) / 2 +
        2 * j * M ^ 2 * (t - s))

private lemma scaled_increment (q j h M v : ℝ) (hq : 0 < q) (hj : 0 ≤ j) (hh : 0 ≤ h) :
    (j * h * Real.sqrt q) ^ 2 * (v / (2 * q) +
      3 * M ^ 2 * (j * h * Real.sqrt q) / (2 * q * Real.sqrt (2 * q))) ≤
    (j * h) ^ 2 * (v / 2 + 2 * j * M ^ 2 * h) := by
  have hs : 0 < Real.sqrt (2 * q) := by positivity
  calc
    _ = (j * h) ^ 2 * (v / 2 +
        3 * M ^ 2 * (j * h * Real.sqrt q) / (2 * Real.sqrt (2 * q))) := by
      rw [mul_pow, Real.sq_sqrt hq.le]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply add_le_add le_rfl
      apply (div_le_iff₀ (by positivity)).mpr
      have hl : 3 * Real.sqrt q ≤ 4 * Real.sqrt (2 * q) := by
        linarith only [Real.sqrt_nonneg q, Real.sqrt_le_sqrt (show q ≤ 2 * q by linarith)]
      linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ M ^ 2 * j * h by positivity)]

/-- Reverse the two spatial endpoints before scaling the distance. -/
theorem native_shifted_edge : nativeShiftedEdgeContract := by
  intro U _ μ X Q _ p q k z j hq hj hedge hd ν s t hs hst ht W M hw hm hb
  have h := hedge M W hm hw.aestronglyMeasurable (Eventually.of_forall hb) (z t) (z s)
  dsimp only at h
  rw [hd s t hs hst ht, sub_sq_comm] at h
  exact h.trans (scaled_increment q j (t - s) M _ hq hj (sub_nonneg.mpr hst))

end DifferentialGeometry.PDE.RicciFlow
end
