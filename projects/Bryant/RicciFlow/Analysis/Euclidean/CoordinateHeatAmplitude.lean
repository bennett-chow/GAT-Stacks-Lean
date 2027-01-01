/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.CoordinateLines
import RicciFlow.Analysis.Euclidean.CappedAmplitude

/-! # Global Lipschitz square-root amplitudes for partially defined potentials -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal
namespace RicciFlow.Analysis.Euclidean
variable {n : ℕ}
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- For a potential which can be infinite, coordinate-line estimates for its countably
many integer caps imply a globally Lipschitz representative of the square-root amplitude. -/
theorem exists_lipschitz_heatAmplitude_of_coordinate_caps (v : E (n + 1) → Option ℝ) {K : ℝ≥0}
    (hv : ∀ x t, v x = some t → 0 ≤ t)
    (h : ∀ (i : Fin (n + 1)) (m : ℕ), 0 < m →
      ∀ᵐ p : (E n × ℝ) × ℝ ∂(volume.prod volume).prod volume,
        dist (potentialCap m (v (atCoordinate i p.1.1 p.1.2)))
          (potentialCap m (v (atCoordinate i p.1.1 p.2))) ≤ m * (K * dist p.1.2 p.2)) :
    ∃ g : E (n + 1) → ℝ, LipschitzWith ((n + 1 : ℕ) * (2*K)) g ∧
      g =ᵐ[volume] (heatAmplitude ∘ v) := by
  apply exists_lipschitz_of_coordinate_lines
  intro i
  have hi (m : ℕ) : ∀ᵐ p : (E n × ℝ) × ℝ ∂(volume.prod volume).prod volume, 0 < m →
      dist (potentialCap m (v (atCoordinate i p.1.1 p.1.2)))
        (potentialCap m (v (atCoordinate i p.1.1 p.2))) ≤ m * (K * dist p.1.2 p.2) := by
    by_cases hm : 0 < m
    · exact (h i m hm).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (hm h').elim
  filter_upwards [ae_all_iff.mpr hi] with p hp
  have hb := heatAmplitude_dist_of_cap_dist _ _ (hv _) (hv _)
    (mul_nonneg K.coe_nonneg (dist_nonneg (x := p.1.2) (y := p.2))) hp
  simpa only [Function.comp_apply,NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc] using hb

end RicciFlow.Analysis.Euclidean
