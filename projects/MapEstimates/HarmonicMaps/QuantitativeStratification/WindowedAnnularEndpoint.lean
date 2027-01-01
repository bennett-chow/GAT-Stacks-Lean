/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.WindowedAnnularStopping
import HarmonicMaps.QuantitativeStratification.SymmetryCenterChange

/-!
# Subcap nonsymmetry for the bounded stopping construction

The only Good query in the half-ball argument is
q/2, below half the stopping cap. All analytic comparison and radius-continuity
mechanisms are the existing checked ones. No all-source certificate is inferred.

The bounded-window results correspond to Chow--Jiang--Naber, working book v69,
Chapter9, `p:annular_decomp:interior_window_pinching` and
`l:annular_decomp:interior_window_endpoint`.
-/
open MeasureTheory Set Metric
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The bounded stopping construction excludes one extra symmetry direction
below its cap, including the stopping endpoint. The cap-to-window comparison
ensures the half-radius witness query lies inside the actual bounded window. -/
theorem IsDomainStationary.not_isQuantitativelySymmetric_of_windowed_stoppingRadius_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {k : ℕ} {δ ε M R S r : ℝ} {x : E}
    (hD : ∀ z ∈ D, ball z R ⊆ Ω) (hball : ball x R ⊆ Ω)
    (hε : 0 < ε) (hsmall : δ ≤ ε / 4) (hrR : r < R) (hRS : R ≤ 2 * S)
    (hcr : truncatedWitnessRadius (1 / 2) R
      (windowedAnnularGoodRadius hu D S k δ ((2 : ℝ) ^ (d + 1) * ε) M) x ≤ r) :
    ¬ IsQuantitativelySymmetric hu (k + 1) ε x r := by
  intro hsym
  obtain ⟨q, hq, hsymq⟩ := hsym.exists_larger_radius hrR hball
  obtain ⟨z, hzx, hg⟩ := exists_witness_of_truncatedWitnessRadius_lt
    (1 / 2) R
    (windowedAnnularGoodRadius hu D S k δ ((2 : ℝ) ^ (d + 1) * ε) M)
    (h.monotoneOn_windowedAnnularGoodRadius hΩ hΩb hD S k δ
      ((2 : ℝ) ^ (d + 1) * ε) M)
    (hcr.trans_lt hq.1) hq.2.le
  have hq0 : 0 < q := hsymq.1
  have hzx' : dist z x < q / 2 := by
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hzx
    linarith only [hzx]
  have hqS : q / 2 ≤ S := by linarith only [hq.2, hRS]
  have hzball : ball z (q / 2) ⊆ Ω :=
    (ball_subset_ball (show q / 2 ≤ R by linarith only [hq.2, hq0])).trans (hD z hg.1)
  have hcontain : ball z (q / 2) ⊆ ball x q := by
    intro y hy
    have hyz : dist y z < q / 2 := hy
    have hh := (dist_triangle y z x).trans_lt (add_lt_add hyz hzx')
    exact (show dist y x < q by linarith only [hh])
  exact not_isQuantitativelySymmetric_of_half_ball hε hcontain
    (hg.2.1 (q / 2) le_rfl hqS hzball).1
    (hg.2.1 (q / 2) le_rfl hqS hzball).2 hsmall hsymq

end DeGiorgi
end
