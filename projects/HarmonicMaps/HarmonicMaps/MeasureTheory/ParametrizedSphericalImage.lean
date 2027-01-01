/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SphericalImage
import HarmonicMaps.MeasureTheory.SharpSphericalImage

/-! # Sharp mass relative to the old parametrized image

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace MeasureTheory.Measure

variable {X Y P : Type*}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

/-- Buffered ambient coordinates give a sharp comparison against the mass of
the old physical set, rather than only against its parameter mass. -/
theorem sphericalHausdorffMeasure_image_le_of_buffered_parametrization
    {R : P → X} {Q : X → Y} {pi : X → P} {U : Set P} {T S : Set X}
    {L C : ℝ≥0} (hC : 0 < C)
    (hQ : LipschitzOnWith L (Q ∘ R) U)
    (hpi : LipschitzOnWith C pi T)
    (hleft : ∀ u ∈ U, pi (R u) = u)
    (hS : S ⊆ R '' U) {r : ℝ} (hr : 0 < r)
    (hbuffer : ∀ x ∈ S, ball x r ⊆ T) :
    sphericalHausdorffMeasure (Module.finrank ℝ P) (Q '' S) ≤
      ((L * C : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        sphericalHausdorffMeasure (Module.finrank ℝ P) S := by
  have hpiU : pi '' S ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hS hx
    rwa [hleft u hu]
  have hreal (x : X) (hx : x ∈ S) : R (pi x) = x := by
    obtain ⟨u, hu, rfl⟩ := hS hx
    rw [hleft u hu]
  have himage : Q '' S = (Q ∘ R) '' (pi '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨pi x, ⟨x, hx, rfl⟩, ?_⟩
      simp only [Function.comp_apply, hreal x hx]
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp only [Function.comp_apply, hreal x hx]
  have hlower :
      sphericalHausdorffMeasure (Module.finrank ℝ P) (pi '' S) ≤
        (C : ℝ≥0∞) ^ Module.finrank ℝ P *
          sphericalHausdorffMeasure (Module.finrank ℝ P) S := by
    have h := hpi.measure_image_le_mul_sphericalHausdorffMeasure_of_ball_subset
      (S := S) hC (sphericalHausdorffMeasure (Module.finrank ℝ P) : Measure P)
      (Module.finrank ℝ P) (c := 1) (by norm_num) (by norm_num) hr hbuffer
      (fun y t ht _ht => by
        rw [sphericalHausdorffMeasure_ball y ht, one_mul])
    simpa only [one_mul] using h
  calc
    sphericalHausdorffMeasure (Module.finrank ℝ P) (Q '' S) =
        sphericalHausdorffMeasure (Module.finrank ℝ P) ((Q ∘ R) '' (pi '' S)) :=
      congrArg (sphericalHausdorffMeasure (Module.finrank ℝ P)) himage
    _ ≤ (L : ℝ≥0∞) ^ Module.finrank ℝ P *
        sphericalHausdorffMeasure (Module.finrank ℝ P) (pi '' S) :=
      (hQ.mono hpiU).sphericalHausdorffMeasure_image_le
    _ ≤ (L : ℝ≥0∞) ^ Module.finrank ℝ P *
        ((C : ℝ≥0∞) ^ Module.finrank ℝ P *
          sphericalHausdorffMeasure (Module.finrank ℝ P) S) :=
      mul_le_mul' le_rfl hlower
    _ = _ := by rw [ENNReal.coe_mul, mul_pow, mul_assoc]

end MeasureTheory.Measure

end
