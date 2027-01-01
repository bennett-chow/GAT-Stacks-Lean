/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.AmbientQuantitativeEnergyCover
import CheegerColdingNaber.MeasureTheory.ClippedSlopeCost

/-! Constructed ambient covers with actual intrinsic sampled-energy bounds. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators
universe u v
namespace MeasureTheory

/-- The positive radius ratio is fixed before sampling and energy tolerances.
Actual finite ambient covers have a cost bounded by the intrinsic squared-slope
integral. Neither ambient doubling nor a supplied finite cover is assumed. -/
theorem exists_ambient_sampled_energy_cover
    {X : Type u} {Z : Type v}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MetricSpace Z] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Z] [BorelSpace Z] {e : X → Z} (he : Isometry e)
    (μ : Measure X) [IsFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (F K : Z → ℝ) {A : ℝ≥0} (hF : LipschitzWith A (F ∘ e))
    (hKm : Measurable (K ∘ e)) {G : Set X} (hG : MeasurableSet G)
    (hGb : TotallyBounded G) (hK : ∀ x ∈ G, 0 ≤ K (e x))
    (hKI : Integrable (fun x => K (e x) ^ 2) μ)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧ ∀ y,
      dist x y < r → |F (e x) - F (e y)| ≤ K (e x) * dist x y)
    (d : ℕ) {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (hcomp : ∀ z ∈ G, ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      μ (closedBall z b) ≤ ENNReal.ofReal ((b / a) ^ d) * μ (closedBall z a)) :
    ∃ β : ℝ, 0 < β ∧
      ∀ ξ χ : ℝ≥0, 0 < ξ → 0 < χ → ∀ ψ Rmax : ℝ, 0 < ψ → 0 < Rmax →
      ∀ r : ℕ → ℝ≥0, (∀ m, 0 < r m) → Tendsto (fun m => (r m : ℝ)) atTop (𝓝 0) →
      ∃ m : ℕ, (r m : ℝ) < Rmax ∧
        ∃ (J : Type v) (_ : Fintype J) (z : J → Z) (s R : J → ℝ),
          (∀ j, z j ∈ e '' G) ∧
          (∀ j, β * r m / 2 < s j ∧ 0 < s j ∧ s j < R j ∧ R j ≤ r m ∧
            (μ.map e) (sphere (z j) (s j)) = 0) ∧
          (∀ j, ∀ x ∈ range e ∩ closedBall (z j) (R j),
            ∀ y ∈ range e ∩ closedBall (z j) (R j),
            (ξ : ℝ) * R j < dist x y →
              |F x - F y| ≤ min (A : ℝ) (K (z j) + χ) * dist x y) ∧
          (∀ j k, j ≠ k → ∀ x ∈ closedBall (z j) (s j),
            ∀ y ∈ closedBall (z k) (s k), min (s j) (s k) ≤ dist x y) ∧
          (μ.map e) (e '' G \ ⋃ j, ball (z j) (s j)) < ENNReal.ofReal ε ∧
          (∑ j, min (A : ℝ) (K (z j) + χ) ^ 2 * (μ.map e).real (ball (z j) (s j))) ≤
            (∫ x, K (e x) ^ 2 ∂μ) +
              (ψ * (6 / β) ^ d + (2 * A * χ + (χ : ℝ) ^ 2)) * μ.real univ := by
  classical
  obtain ⟨N, hN, δ, hδ, hδone, hcover⟩ :=
    exists_ambient_quantitative_slope_energy_cover he μ F K hF hKm hG hGb hK
      hKI.locallyIntegrable hlocal d hS hε hcomp
  let β : ℝ := ((δ / 4) ^ N : ℝ≥0)
  have hβ : 0 < β := by exact_mod_cast pow_pos (div_pos hδ (by norm_num)) N
  refine ⟨β, hβ, ?_⟩
  intro ξ χ hξ hχ ψ Rmax hψ hRmax r hr hrzero
  obtain ⟨m, hm, P, hP, s, hs, hc, hmean, hgap, hmass⟩ :=
    hcover ξ χ hξ hχ ψ (min Rmax (S / 4)) hψ
      (lt_min hRmax (div_pos hS (by norm_num))) r hr hrzero
  let J := Σ n : Fin N, P n
  let : ∀ n : Fin N, Fintype (P n) := fun n => (hP n).2.fintype
  let z (j : J) := j.2.val
  let R (j : J) : ℝ := (r m * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0)
  have hz (j : J) : z j ∈ e '' G := (hP j.1).1 j.2.property
  have hmax (j : J) : R j ≤ r m := by exact_mod_cast (hs j).2.2.2.1
  have hscale (j : J) : R j ≤ (2 / β) * s j := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hβ).mpr
    have hlower : β * (r m : ℝ) / 2 < s j := by
      simpa only [β, NNReal.coe_mul] using (hs j).1
    have hh := mul_le_mul_of_nonneg_right (hmax j) hβ.le
    nlinarith
  have hIK : Integrable (fun x => K x ^ 2) (μ.map e) :=
    he.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr hKI
  have hcost := sum_clipped_slope_ball_cost_le_integral (μ.map e) K d hIK z s R
    (A := A) (χ := χ) (ψ := ψ) (Λ := 2 / β) (S := S)
    A.coe_nonneg χ.coe_nonneg hψ.le (div_nonneg (by norm_num) hβ.le)
    (fun j => by obtain ⟨w, hw, hwe⟩ := hz j; rw [← hwe]; exact hK w hw)
    (fun j => (hs j).2.1) (fun j => (hs j).2.2.1.le) hscale
    (fun j => by have hh := lt_min_iff.mp hm; linarith [hmax j])
    (fun j a b ha hab hb => by
      obtain ⟨w, hw, hwe⟩ := hz j
      rw [← hwe, Measure.map_apply he.continuous.measurable measurableSet_closedBall,
        Measure.map_apply he.continuous.measurable measurableSet_closedBall,
        he.preimage_closedBall, he.preimage_closedBall]
      exact hcomp w hw a b ha hab hb) hgap (fun j => (hmean j).le)
  have hcoarse (j : J) (x : Z) (hx : x ∈ range e ∩ closedBall (z j) (R j))
      (y : Z) (hy : y ∈ range e ∩ closedBall (z j) (R j))
      (hxy : (ξ : ℝ) * R j < dist x y) :
      |F x - F y| ≤ min (A : ℝ) (K (z j) + χ) * dist x y := by
    rw [min_mul_of_nonneg (A : ℝ) (K (z j) + χ) (dist_nonneg : 0 ≤ dist x y)]
    apply le_min ?_ (hc j x hx y hy hxy)
    obtain ⟨a, rfl⟩ := hx.1
    obtain ⟨b, rfl⟩ := hy.1
    simpa only [Function.comp_apply, Real.dist_eq, he.dist_eq] using hF.dist_le_mul a b
  have hratio : 3 * (2 / β) = 6 / β := by ring
  rw [he.isClosedEmbedding.integral_map, hratio] at hcost
  have htotal : (μ.map e).real univ = μ.real univ := by
    rw [Measure.real, Measure.real, Measure.map_apply he.continuous.measurable
      MeasurableSet.univ, preimage_univ]
  rw [htotal] at hcost
  refine ⟨m, hm.trans_le (min_le_left _ _), J, inferInstance, z, s, R, hz, ?_,
    hcoarse, hgap, hmass, hcost⟩
  intro j
  refine ⟨?_, (hs j).2.1, (hs j).2.2.1, hmax j, (hs j).2.2.2.2⟩
  simpa only [β, NNReal.coe_mul] using (hs j).1
end MeasureTheory
