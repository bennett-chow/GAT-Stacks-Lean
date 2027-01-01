/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.AnisotropicCover
import CheegerColdingNaber.Topology.MetricSpace.L2Product

/-! Continuity covers in an actual cofinal Euclidean-product exhaustion.
The ordinary-product buffer is transported by the canonical homeomorphism; metrics are not
identified. -/

noncomputable section
open Set Metric Filter MeasureTheory WithLp
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- One cofinal L2-product ball contains a full continuity-box cover and all enlarged boxes. -/
theorem exists_finite_anisotropic_cover_in_cofinal_l2Ball
    (ν : Measure Y) [SFinite ν] [Measure.IsOpenPosMeasure ν] [IsFiniteMeasureOnCompacts ν]
    {K : Set (ℝ × Y)} (hK : IsCompact K) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {D : ℝ≥0}
    (hgrowth : ∀ y, ν (closedBall y (7 * r / 2)) ≤
      (D : ℝ≥0∞) * ν (closedBall y (r / 6)))
    (O : WithLp 2 (ℝ × Y)) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    ∃ (m : ℕ) (s : Finset (ℝ × Y)) (ρ : ℝ × Y → ℝ),
      (s : Set (ℝ × Y)) ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) ∧
      (∀ z ∈ s, ρ z ∈ Ioo (r / 2) r ∧ ν (ball z.2 (ρ z)) ≠ 0 ∧
        ν (ball z.2 (ρ z)) ≠ ⊤ ∧
        (volume.prod ν) (frontier (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (ρ z))) = 0) ∧
      K ⊆ ⋃ z ∈ s, Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (ρ z) ∧
      (∀ z ∈ s, Icc (z.1 - 3 * L) (z.1 + 3 * L) ×ˢ closedBall z.2 (3 * r) ⊆
        (toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹' ball O (R m)) ∧
      ∀ p : ℝ × Y,
        ((s.filter (fun z => |z.1 - p.1| ≤ 3 * L ∧ dist z.2 p.2 ≤ 3 * r)).card : ℝ≥0∞) ≤
          441 * (D : ℝ≥0∞) ^ 2 := by
  have hcompact : IsCompact (cthickening (4 * max L r) K) :=
    hK.cthickening
  have himage := hcompact.image (homeomorphProd (2 : ℝ≥0∞) ℝ Y).symm.continuous
  obtain ⟨B, hB⟩ := himage.isBounded.subset_ball O
  obtain ⟨m, hm⟩ := (hR.eventually (eventually_ge_atTop B)).exists
  have hbuffer : cthickening (4 * max L r) K ⊆
      (toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹' ball O (R m) := by
    intro x hx
    exact ball_subset_ball hm (hB ⟨x, hx, rfl⟩)
  obtain ⟨s, ρ, hsK, hρ, hcover, hinside, hover⟩ :=
    exists_finite_anisotropic_continuity_cover_subset ν hK hL hr hbuffer hgrowth
  exact ⟨m, s, ρ, hsK, hρ, hcover, hinside, hover⟩
end MeasureTheory
