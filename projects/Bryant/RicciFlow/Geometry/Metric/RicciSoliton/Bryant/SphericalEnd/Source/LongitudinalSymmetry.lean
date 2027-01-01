/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EuclideanLongitudinalCoordinates
import Mathlib.MeasureTheory.Group.Prod

/-! # Symmetric distance bounds from directed longitudinal increments -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- For a product Lebesgue sample of a base and two endpoints, reversing the
coordinate and interchanging the endpoints preserve its joint measure. -/
theorem ae_abs_longitudinal_of_oriented {Z : Type*} [NormedAddCommGroup Z]
    [MeasureSpace Z] [BorelSpace Z] [SFinite (volume : Measure Z)]
    [(volume : Measure Z).IsNegInvariant]
    (F : Z × ℝ → ℝ) (L : ℝ)
    (hplus : ∀ᵐ p : (Z × ℝ) × ℝ, p.1.2 < p.2 →
      F (p.1.1, p.2) - F p.1 ≤ L * (p.2 - p.1.2))
    (hminus : ∀ᵐ p : (Z × ℝ) × ℝ, p.1.2 < p.2 →
      F (-(p.1.1, p.2)) - F (-p.1) ≤ L * (p.2 - p.1.2)) :
    ∀ᵐ p : (Z × ℝ) × ℝ, |F (p.1.1, p.2) - F p.1| ≤ L * |p.2 - p.1.2| := by
  let E : (Z × ℝ) × ℝ ≃ᵐ Z × ℝ × ℝ := MeasurableEquiv.prodAssoc
  let S (p : (Z × ℝ) × ℝ) := ((p.1.1, p.2), p.1.2)
  have hS : MeasurePreserving S volume volume :=
    (MeasurePreserving.symm E volume_preserving_prodAssoc).comp
      (((MeasurePreserving.id (volume : Measure Z)).prod (Measure.measurePreserving_swap
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))).comp
          (show MeasurePreserving E volume volume from volume_preserving_prodAssoc))
  have hnR : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
  have hflip₀ : MeasurePreserving (fun p : (Z × ℝ) × ℝ => -p) volume volume :=
    ((Measure.measurePreserving_neg (volume : Measure Z)).prod hnR).prod hnR
  have hflip := hflip₀.quasiMeasurePreserving
  have hone : ∀ᵐ p : (Z × ℝ) × ℝ, F (p.1.1, p.2) - F p.1 ≤ L * |p.2 - p.1.2| := by
    filter_upwards [hplus, hflip.ae hminus] with p hp hn
    obtain ⟨⟨z, l⟩, r⟩ := p
    rcases lt_trichotomy l r with h|he|h
    · simpa only [abs_of_nonneg (sub_nonneg.mpr h.le)] using hp h
    · subst r
      simp
    · have hh := hn (show -l < -r from neg_lt_neg h)
      change F (-(-z), -(-r)) - F (-(-z), -(-l)) ≤ L * (-r - -l) at hh
      simpa only [neg_neg, neg_sub_neg, abs_of_nonpos (sub_nonpos.mpr h.le), neg_sub] using hh
  filter_upwards [hone, hS.quasiMeasurePreserving.ae hone] with p hp hq
  obtain ⟨⟨z, l⟩, r⟩ := p
  apply abs_le.mpr
  refine ⟨?_, hp⟩
  change F (z, l) - F (z, r) ≤ L * |l - r| at hq
  rw [abs_sub_comm l r] at hq
  linarith

end BryantBlueprint.SphericalEnd
