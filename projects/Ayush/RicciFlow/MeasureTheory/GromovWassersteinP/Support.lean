/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Support
import RicciFlow.MeasureTheory.GromovWassersteinP.Basic

/-!
# Support isometry and zero Gromov–`W_p`–Wasserstein distance

The second statement of journal Proposition 2.11 for every real exponent
`1 ≤ p`: the Gromov–`W_p`–Wasserstein distance vanishes exactly when the two
metric probability spaces have isometric support.

An isometric embedding carrying one probability to the other gives zero
distance through the identity coupling; with the triangle inequality this
shows that restricting to supports preserves the distance. Conversely the
Gromov–`W_1`–Wasserstein distance is at most the Gromov–`W_p`–Wasserstein
distance (Hölder's inequality, as in the journal proof of Lemma 2.13), so the
case `p = 1` produces the support isometry. No finite-moment assumption is
used.
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace
open scoped ENNReal

universe u

namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- An isometric embedding that carries one probability to another gives zero
Gromov–`W_p`–Wasserstein distance for every positive exponent, without a
full-support assumption. -/
theorem gromovWasserstein_eq_zero_of_isometry_map_eq {p : ℝ} (hp : 0 < p)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {f : X → Y}
    (hf : Isometry f) (hmap : μ.map f = ν) :
    gromovWasserstein p μ ν = 0 := by
  refine le_antisymm ?_ bot_le
  have h := gromovWasserstein_le_of_isometries p μ ν hf (isometry_id (α := Y))
  simpa only [hmap, ProbabilityMeasure.map_id, wassersteinPrimal_self hp] using h

/-- Restricting both probabilities to their supports preserves their
Gromov–`W_p`–Wasserstein distance, for every real `1 ≤ p`. -/
theorem gromovWasserstein_onSupport {p : ℝ} (hp : 1 ≤ p)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    gromovWasserstein p μ.onSupport ν.onSupport = gromovWasserstein p μ ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hμ : gromovWasserstein p μ.onSupport μ = 0 :=
    gromovWasserstein_eq_zero_of_isometry_map_eq hp0 _ _
      isometry_subtype_coe (onSupport_map_subtype μ)
  have hν : gromovWasserstein p ν.onSupport ν = 0 :=
    gromovWasserstein_eq_zero_of_isometry_map_eq hp0 _ _
      isometry_subtype_coe (onSupport_map_subtype ν)
  have hμ' : gromovWasserstein p μ μ.onSupport = 0 := by
    rw [gromovWasserstein_comm, hμ]
  have hν' : gromovWasserstein p ν ν.onSupport = 0 := by
    rw [gromovWasserstein_comm, hν]
  apply le_antisymm
  · calc
      _ ≤ gromovWasserstein p μ.onSupport μ + gromovWasserstein p μ ν.onSupport :=
        gromovWasserstein_triangle hp _ _ _
      _ ≤ gromovWasserstein p μ.onSupport μ +
          (gromovWasserstein p μ ν + gromovWasserstein p ν ν.onSupport) :=
        add_le_add le_rfl (gromovWasserstein_triangle hp _ _ _)
      _ = _ := by rw [hμ, hν']; simp
  · calc
      _ ≤ gromovWasserstein p μ μ.onSupport + gromovWasserstein p μ.onSupport ν :=
        gromovWasserstein_triangle hp _ _ _
      _ ≤ gromovWasserstein p μ μ.onSupport +
          (gromovWasserstein p μ.onSupport ν.onSupport +
            gromovWasserstein p ν.onSupport ν) :=
        add_le_add le_rfl (gromovWasserstein_triangle hp _ _ _)
      _ = _ := by rw [hμ', hν]; simp

/-- For full-support probabilities and every real `1 ≤ p`, zero
Gromov–`W_p`–Wasserstein distance is equivalent to a measure-preserving
isometry of the whole underlying spaces. -/
theorem gromovWasserstein_eq_zero_iff_isometryEquiv {p : ℝ} (hp : 1 ≤ p)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    [(μ : Measure X).IsOpenPosMeasure] [(ν : Measure Y).IsOpenPosMeasure] :
    gromovWasserstein p μ ν = 0 ↔ ∃ e : X ≃ᵢ Y, μ.map e = ν := by
  constructor
  · intro hzero
    apply (gromovWassersteinOne_eq_zero_iff_isometryEquiv μ ν).mp
    exact le_antisymm
      ((gromovWassersteinOne_le_gromovWasserstein hp μ ν).trans_eq hzero) bot_le
  · rintro ⟨e, he⟩
    exact gromovWasserstein_eq_zero_of_isometry_map_eq (zero_lt_one.trans_le hp) μ ν
      e.isometry he

/-- **Journal Proposition 2.11, zero distance.** For every real `1 ≤ p`, zero
Gromov–`W_p`–Wasserstein distance is exactly measure-preserving support
isometry. -/
theorem gromovWasserstein_eq_zero_iff_hasIsometricSupport {p : ℝ} (hp : 1 ≤ p)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    gromovWasserstein p μ ν = 0 ↔ HasIsometricSupport μ ν := by
  rw [← gromovWasserstein_onSupport hp]
  exact gromovWasserstein_eq_zero_iff_isometryEquiv hp μ.onSupport ν.onSupport

end MeasureTheory.ProbabilityMeasure
