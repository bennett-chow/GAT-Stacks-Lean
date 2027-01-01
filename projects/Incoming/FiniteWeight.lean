/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import RestrictedWeight
import OriginalDiscClockSpeedSources

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩

/-- An interior lower speed bound gives finiteness of the adapted
volume. No upper bound on the function W is needed. -/
theorem finite_weight (h g : SmoothRiemannianMetric II N) (W : N → ℝ)
    (hp : ∀ x, 0 < W x) {B : ℝ}
    (hv : ∀ x, -B ≤ 2 * Real.log (riemannianVolumeDensity h g x / W x))
    (hg : IsFiniteMeasure (riemannianVolumeMeasure II N g)) :
    IsFiniteMeasure (adaptedVolume h W) := by
  let a : ℝ := (Module.finrank ℂ E).factorial
  let c := ENNReal.ofReal (a * Real.exp (B / 2))
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : adaptedVolume h W ≤ c • riemannianVolumeMeasure II N g := by
    rw [riemannianVolumeMeasure_eq_withDensity h g, ← withDensity_smul' _ _ hc]
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    let d := riemannianVolumeDensity h g x
    have hd : 0 < d := riemannianVolumeDensity_pos h g x
    have hs : W x ≤ Real.exp (B / 2) * d := by
      have ht := hv x
      rw [Real.log_div hd.ne' (hp x).ne'] at ht
      apply (Real.log_le_log_iff (hp x) (mul_pos (Real.exp_pos _) hd)).mp
      rw [Real.log_mul (Real.exp_pos _).ne' hd.ne', Real.log_exp]
      linarith only [ht]
    change ENNReal.ofReal (a * W x) ≤ ENNReal.ofReal (a * Real.exp (B / 2)) * ENNReal.ofReal d
    rw [← ENNReal.ofReal_mul (mul_nonneg ha (Real.exp_pos _).le), mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs ha)
  constructor
  refine (hle univ).trans_lt ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top hc.lt_top hg.measure_univ_lt_top

/-- Restrict the reference metric and weight along the very same
open inclusion, preserving finiteness. -/
theorem finite_open_weight (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
    (h g : SmoothRiemannianMetric II N) (W : N → ℝ) (hp : ∀ x, 0 < W x)
    {B : ℝ} (hv : ∀ x, -B ≤ 2 * Real.log (riemannianVolumeDensity h g x / W x))
    (hg : IsFiniteMeasure (riemannianVolumeMeasure II N g)) :
    IsFiniteMeasure (adaptedVolume (h.restrictOpen D) (fun x : D => W x)) := by
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure II D (g.restrictOpen D)) := by
    have hm := map_riemannianVolumeMeasure_restrictOpen g D
    let : IsFiniteMeasure (Measure.map (Subtype.val : D → N)
        (riemannianVolumeMeasure II D (g.restrictOpen D))) := hm.symm ▸ inferInstance
    exact Measure.isFiniteMeasure_of_map continuous_subtype_val.measurable.aemeasurable
  refine finite_weight _ _ _ (fun x => hp x) (B := B) ?_ hfin
  intro x
  rw [open_density]
  exact hv x

end MMPCheck
end
