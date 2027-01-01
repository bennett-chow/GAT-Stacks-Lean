/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldSingularEntropyTest

/-! # A positive-length time band of strict entropy failure at singular isotropy -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold Bamler Real
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow.Entropy
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped Topology Manifold ENNReal NNReal
universe u v
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The same spatial ball violates the physical first-stage bound, with its actual
variance allowance `4 + 4τ`, throughout a nondegenerate compact interval of times. -/
theorem CylindricalModel.singular_window_time_band (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    {μ : Measure X} (hμ : g.HasVolume μ) (p : X) (hp : ¬ A.Regular p) (b : Iio (0 : ℝ)) :
    ∃ R > 0, ∃ c > 0, ∃ u v : ℝ, (b : ℝ) - 2 < u ∧ u < v ∧ v < b ∧
      ∀ (s : Iio (b : ℝ)), (s : ℝ) ∈ Icc u v →
      let τ := (b : ℝ) - s
      let ν := (backwardProbabilityIn e b p s : Measure X)
      let m := ν.real (ball p R)
      let h (y : X) := (dist y p)^2 / (4*τ)
      0 < m ∧ perelmanDensityPrefactor 4 τ * (∫ y in ball p R, exp (-h y) ∂μ) ≤ c ∧
        (∫ y in ball p R, h y ∂ν) / m + log (c/m) + sqrt ((1-m)/m*(4+4*τ)) <
          log 2 + log π / 2 - 3 / 2 + 2 := by
  obtain ⟨R,hR,c,hc,δ,hδ,h⟩ := H.exists_singular_entropy_test he hμ p hp (V := 8) (by norm_num)
  let r := min δ 1 / 2
  have hr : 0 < r := half_pos (lt_min hδ zero_lt_one)
  have hrδ : r < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have hr₁ : r < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _)
  let u := (b : ℝ) - r
  let v := (b : ℝ) - r / 2
  have huv : u < v := by dsimp [u,v]; linarith
  have hv : v < b := sub_lt_self _ (half_pos hr)
  refine ⟨R,hR,c,hc,u,v,by dsimp [u]; linarith,huv,hv,?_⟩
  intro s hs τ ν m hpot
  have hτ : τ ≤ r := by dsimp [τ]; linarith [show (b : ℝ) - r ≤ s from hs.1]
  obtain ⟨hm,hZ,hgap⟩ := h b s (hτ.trans_lt hrδ)
  have hm₁ : m ≤ 1 := by simp [m,ν]
  have hw : (1-m)/m*(4+4*τ) ≤ (1-m)/m*8 := mul_le_mul_of_nonneg_left
    (by linarith) (div_nonneg (sub_nonneg.mpr hm₁) hm.le)
  refine ⟨hm,hZ,?_⟩
  rw [add_comm _ 2]
  exact (add_le_add_right (sqrt_le_sqrt hw) _).trans_lt hgap

end BryantOrbifold
