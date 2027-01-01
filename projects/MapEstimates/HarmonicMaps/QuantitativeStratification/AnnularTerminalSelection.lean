/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.HighEnergyBandCover
import HarmonicMaps.QuantitativeStratification.SmallEnergyCover

import HarmonicMaps.Topology.MetricSpace.AssignedBallCover

import HarmonicMaps.QuantitativeStratification.WindowedAnnularStopping

import HarmonicMaps.QuantitativeStratification.AnnularGramMass

import HarmonicMaps.Geometry.Reifenberg.LimitPacking

/-!
# Original-source local assignments on a positive bounded-envelope tube

The actual carrier is arbitrary: its only input is
its delivered local envelope cap. In the Gram application it is literally the
physical image of the SAME D. No replacement construction, local cover, packing,
or content summation is supplied as a hypothesis.

The content tolerance in this theorem is the original input eta for each local
high-band cover. A later packing/summation argument must allocate the tolerance
for a global exceptional-content bound; this theorem does not claim that bound.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

/-- A positive bounded-envelope tube admits pointwise original-source low/high
assignments and a countable finite-colored extraction at their exact half-radii.
The dimensional cover constants and the high-band anchor loss precede the map.
The baseline is the original radius-sixteen supremum throughout. -/
theorem exists_countable_original_source_tube_local_covers
    (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ α > (0 : ℝ), α ≤ 1 / 32 ∧ ∃ C > (0 : ℝ),
      ∃ N : ℕ, N ≤ 5 ^ d ∧
      ∀ {Λ g hcap : ℝ}, 0 ≤ Λ → 0 < g → 0 < hcap →
      ∃ κ > (0 : ℝ), κ ≤ hcap ∧ ∃ b > (0 : ℝ), b ≤ g / 2 ∧ ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
        IsDomainStationary hu →
        (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
        let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
        ∀ a ∈ ball o 1, M - κ ≤ regularizedDirichletEnergy hu a 1 →
        ∀ (k : ℕ) (ε : ℝ) (P₀ K : Set (EuclideanSpace ℝ (Fin d))),
        let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
        let τ := 1 / (10 : ℝ) ^ 16
        let c := fun x => 2 * witnessRadiusEnvelope (1 / 2) τ
          (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
            1 k g ε M) P₀ ((1 / 2 : ℝ) • (x - a))
        (∀ x ∈ K ∩ ball a 4, c x ≤ 2 * τ) →
        let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
          dist y x ≤ min (c x) (2 * τ) / 100}
        let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
        let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
        ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (s : EuclideanSpace ℝ (Fin d) → ℝ) (J : Fin N → Set (EuclideanSpace ℝ (Fin d))),
          (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧ c (w y) ≤ 2 * τ ∧
            dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
            ball y (4 * s y) ⊆ ball o 20 ∧
            ((s y = (c (w y) / 50) * ρlow ∧
              ball y (20 * s y) ⊆ ball o 20 ∧
              sSup ((fun z => regularizedDirichletEnergy hu z (16 * s y)) ''
                ball y (s y)) < M - b / 2) ∨
             (c (w y) ≤ 400 * s y ∧
              (IsQuantitativelySymmetric hu (k + 1) ε y (4 * s y) ∨
                ∃ E F : Finset (EuclideanSpace ℝ (Fin d)), Disjoint E F ∧
                  (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball y (s y) ∧
                  ball y (s y) ⊆ ⋃ z ∈ E ∪ F, ball z (s y * α) ∧
                  (∀ z ∈ E ∪ F, ball z (20 * (s y * α)) ⊆ ball o 20) ∧
                  (∀ z ∈ E, sSup ((fun v => regularizedDirichletEnergy hu v
                    (16 * (s y * α))) '' ball z (s y * α)) < M - ξ) ∧
                  (∑ _z ∈ E, (s y * α) ^ k) ≤ C * (s y) ^ k ∧
                  (∑ _z ∈ F, (s y * α) ^ k) < η * (s y) ^ k)))) ∧
          (∀ i, J i ⊆ T ∧ (J i).Countable ∧
            (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
          T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2) := by
  classical
  obtain ⟨α, hα, hα32, C, hC, hparameters⟩ :=
    exists_original_source_high_band_failed_query_cover d hd hη
  obtain ⟨N, hN, hselection⟩ :=
    Metric.exists_countable_disjoint_ball_cover_of_bounded_radii
      (E := EuclideanSpace ℝ (Fin d))
  refine ⟨α, hα, hα32, C, hC, N, ?_, ?_⟩
  · simpa only [finrank_euclideanSpace_fin] using hN
  intro Λ g hcap hΛ hg hhcap
  obtain ⟨κ, hκ, hκcap, b, hb, hbg, ξ, hξ, hhigh⟩ :=
    hparameters hΛ hg hhcap
  refine ⟨κ, hκ, hκcap, b, hb, hbg, ξ, hξ, ?_⟩
  intro n o u hu hstat henergy
  dsimp only
  let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
  intro a ha hanchor k ε P₀ K
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let τ := 1 / (10 : ℝ) ^ 16
  let c := fun x => 2 * witnessRadiusEnvelope (1 / 2) τ
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
      1 k g ε M) P₀ ((1 / 2 : ℝ) • (x - a))
  intro hcutoff
  let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
    dist y x ≤ min (c x) (2 * τ) / 100}
  let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
  let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
  let P (y x : EuclideanSpace ℝ (Fin d)) (s : ℝ) : Prop :=
    x ∈ K ∧ 0 < c x ∧ c x ≤ 2 * τ ∧ dist y x ≤ c x / 100 ∧
      0 < s ∧ s ≤ 1 / 2 ∧ ball y (4 * s) ⊆ ball o 20 ∧
      ((s = (c x / 50) * ρlow ∧ ball y (20 * s) ⊆ ball o 20 ∧
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * s)) ''
          ball y s) < M - b / 2) ∨
       (c x ≤ 400 * s ∧
        (IsQuantitativelySymmetric hu (k + 1) ε y (4 * s) ∨
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)), Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball y s ∧
            ball y s ⊆ ⋃ z ∈ E ∪ F, ball z (s * α) ∧
            (∀ z ∈ E ∪ F, ball z (20 * (s * α)) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun v => regularizedDirichletEnergy hu v
              (16 * (s * α))) '' ball z (s * α)) < M - ξ) ∧
            (∑ _z ∈ E, (s * α) ^ k) ≤ C * s ^ k ∧
            (∑ _z ∈ F, (s * α) ^ k) < η * s ^ k)))
  change ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (J : Fin N → Set (EuclideanSpace ℝ (Fin d))), (∀ y ∈ T, P y (w y) (s y)) ∧
    (∀ i, J i ⊆ T ∧ (J i).Countable ∧
      (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
    T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)
  have hpoint (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ T) :
      ∃ x s, P y x s := by
    obtain ⟨hy1, x, hxK, hcx, hxy⟩ := hy
    have hτ : (0 : ℝ) < τ := by dsimp only [τ]; positivity
    have hτ1 : τ ≤ 1 := by norm_num [τ]
    have hyo : dist y o < 1 := hy1
    have hao : dist a o < 1 := ha
    have hya : dist y a < 2 := by
      have htri := dist_triangle y o a
      rw [dist_comm o a] at htri
      linarith only [htri, hyo, hao]
    have hxycap : dist y x ≤ (2 * τ) / 100 :=
      hxy.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have hxa : x ∈ ball a 4 := by
      change dist x a < 4
      have htri := dist_triangle x y a
      rw [dist_comm x y] at htri
      linarith only [htri, hxycap, hya, hτ1]
    have hcapx : c x ≤ 2 * τ := hcutoff x ⟨hxK, hxa⟩
    have hxyc : dist y x ≤ c x / 100 := by
      simpa only [min_eq_left hcapx] using hxy
    have hq : 0 < c x / 50 := by positivity
    have hq8 : c x / 50 ≤ 1 / 8 := by linarith only [hcapx, hτ1]
    by_cases hlow : regularizedDirichletEnergy hu y (c x / 50) < M - b
    · have hy4 : y ∈ ball o 4 := ball_subset_ball (by norm_num) hy1
      have hgap : regularizedDirichletEnergy hu y (c x / 50) ≤ M - 2 * (b / 2) := by
        linarith only [hlow]
      have hl := hstat.small_ball_energy_sup_lt_of_original_source_gap henergy hy4
        hq hq8 (half_pos hb) hgap
      change 0 < (c x / 50) * ρlow ∧ (c x / 50) * ρlow ≤ (c x / 50) / 32 ∧
        ball y (20 * ((c x / 50) * ρlow)) ⊆ ball o 20 ∧
        sSup ((fun z => regularizedDirichletEnergy hu z
          (16 * ((c x / 50) * ρlow))) '' ball y ((c x / 50) * ρlow)) < M - b / 2 at hl
      refine ⟨x, (c x / 50) * ρlow, hxK, hcx, hcapx, hxyc, hl.1, ?_, ?_,
        Or.inl ⟨rfl, hl.2.2.1, hl.2.2.2⟩⟩
      · linarith only [hl.2.1, hq8]
      · exact (ball_subset_ball (by linarith only [hl.1])).trans hl.2.2.1
    · have hband : M - b ≤ regularizedDirichletEnergy hu y (c x / 50) := le_of_not_gt hlow
      obtain ⟨σ, hσlo, hσ2, hsource, hfail⟩ :=
        exists_physical_windowed_annular_failure_of_tube_high_band hu a k g ε M P₀
          (τ := τ) (ρ := c x) (x := x) (y := y) hcx
          (by
            calc
              c x / 100 ≤ (2 * τ) / 100 :=
                div_le_div_of_nonneg_right hcapx (by norm_num)
              _ ≤ τ := by norm_num [τ]) le_rfl hxyc
          (by change dist y a < 6; linarith only [hya])
          (by linarith only [hbg, hg]) hband
      have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσlo
      have hqσ : c x / 50 ≤ 2 * σ := by linarith only [hσlo]
      have hscale : 4 * (σ / 4) = σ := by ring
      refine ⟨x, σ / 4, hxK, hcx, hcapx, hxyc, by positivity,
        by linarith only [hσ2], ?_, Or.inr ⟨?_, ?_⟩⟩
      · simpa only [hscale] using hsource
      · linarith only [hσlo]
      · rcases hfail with hn | hh
        · exact Or.inr (hhigh o hu hstat henergy a ha hanchor y hya.le
            hq hσ hσ2 hqσ hband hn)
        · exact Or.inl (by simpa only [hscale] using hh)
  have htotal (y : EuclideanSpace ℝ (Fin d)) : ∃ x s, y ∈ T → P y x s := by
    by_cases hy : y ∈ T
    · obtain ⟨x, s, hxs⟩ := hpoint y hy
      exact ⟨x, s, fun _ => hxs⟩
    · exact ⟨0, 0, fun h => (hy h).elim⟩
  choose w s hws using htotal
  obtain ⟨J, hJ, hcover⟩ := hselection T (fun y => s y / 2) (1 / 4)
    (fun y hy => half_pos (hws y hy).2.2.2.2.1)
    (fun y hy => by have hh := (hws y hy).2.2.2.2.2.1; linarith only [hh])
  exact ⟨w, s, J, hws, hJ, hcover⟩

end DeGiorgi
end

/-!
# Original-source terminal assignments on one constructed carrier

The mass and cutoff inputs are literal outputs of the one existing harmonic
Gram producer. No packing, selected radii, or local covers are supplied.
This adapter does not construct a second family or improve an existing anchor.
The caller must request its returned anchor loss before selecting the map/anchor.

The high content constant is independent of the low radius. Global child-content
sums and marker packing are not conclusions of this leaf.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

/-- The original-source local assignment and exact-radius extraction have
separate high/low parent content bounds on the SAME constructed carrier.
Its upper-mass and stopping hypotheses are delivered by the existing harmonic
producer, and its cutoff is the literal normalized windowed-Good envelope. -/
theorem exists_countable_original_source_actual_carrier_parent_content
    (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ α > (0 : ℝ), α ≤ 1 / 32 ∧ ∃ C > (0 : ℝ),
      ∃ N : ℕ, N ≤ 5 ^ d ∧
      ∀ {Λ g hcap : ℝ}, 0 ≤ Λ → 0 < g → 0 < hcap →
      ∃ κ > (0 : ℝ), κ ≤ hcap ∧ ∃ b > (0 : ℝ), b ≤ g / 2 ∧ ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
        IsDomainStationary hu →
        (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
        let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
        ∀ a ∈ ball o 1, M - κ ≤ regularizedDirichletEnergy hu a 1 →
        ∀ (k : ℕ) (ε : ℝ) (P₀ : Set (EuclideanSpace ℝ (Fin d))),
        let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
        let τ := 1 / (10 : ℝ) ^ 16
        let cv := witnessRadiusEnvelope (1 / 2) τ
          (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
            1 k g ε M) P₀
        let cn := fun z => cv ((2 : ℝ) • z) / 2
        ∀ (M₁ M₂ Δ : ℝ≥0)
          (Ln : EuclideanSpace ℝ (Fin d) → ℝ →
            AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
          (hF : IsReifenbergSubspaceFamily k Δ cn Ln)
          (D : Reifenberg.CutoffData cn M₁ M₂),
        (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         F (F B₀) * Δ ≤ 1 / 100000) →
        (∀ z ∈ range (D.limitMap hF),
          z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (range (D.limitMap hF) ∩ ball z r) ≤
              (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * r) ^ k) →
        let K := range (fun v => a + (4 : ℝ) • D.limitMap hF v)
        let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        (∀ x ∈ K ∩ ball a 4, c x ≤ 2 * τ) →
        let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
          dist y x ≤ min (c x) (2 * τ) / 100}
        let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
        let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
        ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (s : EuclideanSpace ℝ (Fin d) → ℝ) (J : Fin N → Set (EuclideanSpace ℝ (Fin d))),
          (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧ c (w y) ≤ 2 * τ ∧
            dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
            ball y (4 * s y) ⊆ ball o 20 ∧
            ((s y = (c (w y) / 50) * ρlow ∧
              ball y (20 * s y) ⊆ ball o 20 ∧
              sSup ((fun z => regularizedDirichletEnergy hu z (16 * s y)) ''
                ball y (s y)) < M - b / 2) ∨
             (c (w y) ≤ 400 * s y ∧
              (IsQuantitativelySymmetric hu (k + 1) ε y (4 * s y) ∨
                ∃ E F : Finset (EuclideanSpace ℝ (Fin d)), Disjoint E F ∧
                  (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball y (s y) ∧
                  ball y (s y) ⊆ ⋃ z ∈ E ∪ F, ball z (s y * α) ∧
                  (∀ z ∈ E ∪ F, ball z (20 * (s y * α)) ⊆ ball o 20) ∧
                  (∀ z ∈ E, sSup ((fun v => regularizedDirichletEnergy hu v
                    (16 * (s y * α))) '' ball z (s y * α)) < M - ξ) ∧
                  (∑ _z ∈ E, (s y * α) ^ k) ≤ C * (s y) ^ k ∧
                  (∑ _z ∈ F, (s y * α) ^ k) < η * (s y) ^ k)))) ∧
          (∀ i, J i ⊆ T ∧ (J i).Countable ∧
            (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
          (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
          let Low := {y | s y = (c (w y) / 50) * ρlow ∧
            ball y (20 * s y) ⊆ ball o 20 ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * s y)) ''
              ball y (s y)) < M - b / 2}
          let r₀ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
          let B : ℝ → ℝ≥0∞ := fun A =>
            (5 : ℝ≥0∞) ^ d *
              ((80000 : ℝ≥0∞) ^ k *
                ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
                  ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d) *
                    (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k)
          (∑' p : Σ i : Fin N, {y // y ∈ J i ∩ Lowᶜ},
            ENNReal.ofReal (s p.2.1) ^ k ≤ B 400) ∧
          (∑' p : Σ i : Fin N, {y // y ∈ J i ∩ Low},
            ENNReal.ofReal (s p.2.1) ^ k ≤ B (50 / ρlow)) := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨α, hα, hα32, C, hC, N, hN, hparameters⟩ :=
    exists_countable_original_source_tube_local_covers d hd hη
  refine ⟨α, hα, hα32, C, hC, N, hN, ?_⟩
  intro Λ g hcap hΛ hg hhcap
  obtain ⟨κ, hκ, hκcap, b, hb, hbg, ξ, hξ, hterminal⟩ :=
    hparameters hΛ hg hhcap
  refine ⟨κ, hκ, hκcap, b, hb, hbg, ξ, hξ, ?_⟩
  intro n o u hu hstationary henergy
  dsimp only
  let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
  intro a ha hanchor k ε P₀
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let τ := 1 / (10 : ℝ) ^ 16
  let cv := witnessRadiusEnvelope (1 / 2) τ
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
      1 k g ε M) P₀
  let cn := fun z => cv ((2 : ℝ) • z) / 2
  intro M₁ M₂ Δ Ln hF D hreg hupper
  let K := range (fun v => a + (4 : ℝ) • D.limitMap hF v)
  let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
  intro hcutoff
  let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
    dist y x ≤ min (c x) (2 * τ) / 100}
  let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
  let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
  obtain ⟨w, s, J, hlocal, hJ, hcover⟩ :=
    hterminal o hu hstationary henergy a ha hanchor k ε P₀ K hcutoff
  let Low := {y | s y = (c (w y) / 50) * ρlow ∧
    ball y (20 * s y) ⊆ ball o 20 ∧
    sSup ((fun z => regularizedDirichletEnergy hu z (16 * s y)) ''
      ball y (s y)) < M - b / 2}
  have hc_eq (z : EuclideanSpace ℝ (Fin d)) :
      4 * cn ((1 / 4 : ℝ) • (z - a)) = c z := by
    dsimp only [cn, c]
    rw [smul_smul, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    ring
  have hcv : LipschitzWith 2 cv := by
    have hh := lipschitzWith_witnessRadiusEnvelope (1 / 2) τ
      (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
        1 k g ε M) P₀
    rw [show (1 / 2 : ℝ≥0)⁻¹ = 2 by norm_num] at hh
    exact hh
  have hcn : LipschitzWith 2 cn := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := hcv.dist_le_mul ((2 : ℝ) • x) ((2 : ℝ) • y)
    rw [dist_smul₀, Real.dist_eq] at hh
    norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      NNReal.coe_ofNat] at hh ⊢
    change |cv ((2 : ℝ) • x) / 2 - cv ((2 : ℝ) • y) / 2| ≤ 2 * dist x y
    rw [← sub_div, abs_div]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hh]
  let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
  let U : ℝ≥0 := 2 * 3200 ^ k
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hupper' : ∀ z ∈ range (D.limitMap hF) ∩
      ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
        (range (D.limitMap hF) ∩ ball z r) ≤
          (U : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
    intro z hz r hr hr0
    have hh := hupper z hz.1 hz.2 r hr hr0
    simpa only [U, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3200),
      ENNReal.ofReal_ofNat, mul_pow, mul_assoc] using hh
  have hρ : 0 < ρlow := by
    have hΛloc : 0 ≤ Λloc := by dsimp only [Λloc]; positivity
    exact lt_min (by norm_num) (div_pos (div_pos hb (by norm_num)) (by positivity))
  have hρcap : ρlow ≤ 1 / 32 := min_le_left _ _
  have hhigh : ∀ y ∈ T ∩ Lowᶜ,
      4 * cn ((1 / 4 : ℝ) • (w y - a)) ≤ 400 * s y := by
    intro y hy
    rw [hc_eq]
    rcases (hlocal y hy.1).2.2.2.2.2.2.2 with hlow | hhigh
    · exact (hy.2 hlow).elim
    · exact hhigh.1
  have hlow : ∀ y ∈ T ∩ Low,
      s y = ((4 * cn ((1 / 4 : ℝ) • (w y - a))) / 50) * ρlow := by
    intro y hy
    rw [hc_eq]
    exact hy.2.1
  have hpack := D.high_low_tsum_pow_le_of_colored_cutoff_displaced_fourfold_centers
    hF hreg hcn U hr₀ hupper' o a ha T Lowᶜ Low (fun _ hy => hy.1)
    (by simpa only [finrank_euclideanSpace_fin] using hN) J
    (fun j => (hJ j).1) w s
    (fun y hy => (hlocal y hy).2.2.2.2.1)
    (fun y hy => ((hlocal y hy).2.2.2.2.2.1).trans (by norm_num))
    (fun y hy => (hlocal y hy).1)
    (fun y hy => by rw [hc_eq]; exact (hlocal y hy).2.2.1)
    (fun y hy => by rw [hc_eq]; exact (hlocal y hy).2.2.2.1)
    (fun j => (hJ j).2.2) hhigh hρ hρcap hlow
  refine ⟨w, s, J, hlocal, hJ, hcover, ?_⟩
  simpa only [finrank_euclideanSpace_fin, U, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using hpack

end DeGiorgi
end
