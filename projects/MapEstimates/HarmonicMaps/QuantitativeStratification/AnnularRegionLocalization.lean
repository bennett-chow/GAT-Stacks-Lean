/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularRegionData
import HarmonicMaps.QuantitativeStratification.Strata
import HarmonicMaps.QuantitativeStratification.AnnularComplement

import HarmonicMaps.LinearAlgebra.AffineSubspace

/-!
# One original-source annular construction with complement localization

The full assigned-plane producer and original-source complement localization
are combined on one family. One call is made with the smaller annular tolerance; all requested
annular bounds are explicitly widened without changing its family or witnesses.
The localization tolerance is independent of the annular nonsymmetry tolerance.
Source: Chapter9, c:annular_decomp:original_raw_localization, working V114.
-/

open Set Metric MeasureTheory Filter EuclideanGeometry
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace DeGiorgi

private theorem localized_symmetry_tolerance_mono
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {k : ℕ} {δ δ' r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : IsQuantitativelySymmetric hu k δ x r) (hδ : δ ≤ δ') :
    IsQuantitativelySymmetric hu k δ' x r := by
  obtain ⟨hr, hb, P, hP, hs⟩ := h
  exact ⟨hr, hb, P, hP, hs.trans_le hδ⟩

/-- One full original-source proper-rank alternative, with an independently
requested localization tolerance. The actual raw-tube complement has higher
symmetry on a quantitatively controlled scale and is excluded from each
corresponding finite-scale stratum. All earlier requested annular outputs and
the SAME L/hF/D are retained. No ancestor or global zero-set assertion is made. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_rectifiable_localized
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ (εloc : ℝ), 0 < εloc →
      ∃ σ > (0 : ℝ), σ ≤ 1 / 8 ∧
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ →
            AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 2) \
                  ⋃ j, range (f j)) = 0) ∧
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (∀ x ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball a 4,
              ∀ r : ℝ, 0 < r → 2 * cv ((1 / 2 : ℝ) • (x - a)) < r → r ≤ 4 →
              let Q := (L ((1 / 2 : ℝ) • (x - a)) (r / 2)).map
                ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) a).toAffineMap.comp
                  (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) 2))
              Module.finrank ℝ Q.direction = k ∧
                weakSymmetryEnergy hu Q.direction x r < δann ∧
                hausdorffEDist
                  (range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball x r)
                  ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball x r) ≤
                    ENNReal.ofReal
                      ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let T := K ∩ ball o 2
             let Uraw := ⋃ y ∈ T,
               closedBall y (min (c y) (2 * (1 / (10 : ℝ) ^ 16)) / 100)
             ∀ x ∈ ball o 1, x ∉ Uraw →
               ∃ s, 0 < s ∧ σ * infDist x T ≤ s ∧ s ≤ 1 / 2 ∧
                 ball x s ⊆ ball o 20 ∧ IsQuantitativelySymmetric hu (k + 1) εloc x s ∧
                 ∀ r : ℝ, r ≤ σ * infDist x T →
                   x ∉ quantitativeStratumAtScale hu (ball o 1) k εloc r) ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) <
                              (∞ : ℝ≥0∞)) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let Uraw := ⋃ x ∈ T, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Araw := ball o 2 \ Uraw
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             MeasurableSet Uraw ∧ MeasurableSet Araw ∧
               Araw ∩ ball o 1 = A ∩ ball o 1 ∧
               ball o 1 ⊆ Araw ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 2 ∩
                      {x | min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable_raw d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ εloc hεloc
  obtain ⟨σ, hσ, δDR, hδDR, hσcap, hlocalization⟩ :=
    exists_same_family_annular_complement_symmetry_parameters d hd Λ εloc hεloc
  refine ⟨σ, hσ, hσcap, ?_⟩
  intro δann εann ν hδann hεann hν
  let δstar := min δann δDR
  have hδstar : 0 < δstar := lt_min hδann hδDR
  have hstarAnn : δstar ≤ δann := min_le_left _ _
  have hstarDR : δstar ≤ δDR := min_le_right _ _
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ :=
    hparameters Λ hΛ (δann := δstar) hδstar hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane, hassigned, hdata, hgeometry, hraw, hterminal⟩ := hgram
    let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
    let ε₀ := (2 : ℝ) ^ (d + 1) * (((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * εann)
    let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
    let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
        k g ε₀ M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    let Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
      (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
        16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
    let Ln := fun x r => (L ((2 : ℝ) • x) (2 * r)).map
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let cp := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
    obtain ⟨hfinite, hDini, hcoverN, hcoverP, hupperK, hupperFinite,
      hsmall, hreg, h8, hback, hfine, hcert⟩ := hdata
    have hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → Ln 0 s = P₀.toAffineSubspace := by
      intro s hs _hs2
      change (L ((2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d))) (2 * s)).map _ = _
      rw [smul_zero, hback 0 (2 * s) (by linarith only [hs])]
      exact P₀.toAffineSubspace_map_homothety_zero (by norm_num)
    have hgDR : g < δDR := by
      have hfirst : 3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) < δstar :=
        lt_of_add_lt_of_nonneg_left hplane (by positivity)
      have hp : (1 : ℝ) ≤ (4 * (10 : ℝ) ^ 16) ^ d := one_le_pow₀ (by norm_num)
      have hcoeff : (1 : ℝ) ≤ 3 * (4 * (10 : ℝ) ^ 16) ^ d * 7 := by
        linarith only [hp]
      have hgfirst : g ≤ 3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) := by
        nlinarith only [mul_le_mul_of_nonneg_right hcoeff hg.le]
      exact (hgfirst.trans_lt hfirst).trans_le hstarDR
    have hcutoff : ∀ y ∈ K ∩ ball a 4,
        0 ≤ cp y ∧ cp y ≤ 2 * (1 / (10 : ℝ) ^ 16) := by
      intro y hy
      exact ⟨(hcert y hy).1, (hcert y hy).2.1⟩
    have hquery : ∀ y ∈ K ∩ ball a 4, ∀ q : ℝ,
        0 < q → cp y < q → q ≤ 4 →
        ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          Module.finrank ℝ Q.direction = k ∧
          weakSymmetryEnergy hu Q.direction y q < δDR ∧
          hausdorffEDist (K ∩ ball y q)
            ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball y q) ≤
              ENNReal.ofReal (q / 1000) := by
      intro y hy q hq hcq hq4
      let Q := (L ((1 / 2 : ℝ) • (y - a)) (q / 2)).map
        ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) a).toAffineMap.comp
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) 2))
      have hphysical : Module.finrank ℝ Q.direction = k ∧
          weakSymmetryEnergy hu Q.direction y q < δstar ∧
          hausdorffEDist (K ∩ ball y q)
            ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball y q) ≤
              ENNReal.ofReal ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
                (Δ : ℝ) * q) := hassigned y hy q hq hcq hq4
      obtain ⟨hQrank, hQscore, hQclip⟩ := hphysical
      refine ⟨Q, hQrank, hQscore.trans_le hstarDR, hQclip.trans ?_⟩
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (1 / 1000 : ℝ) * q := mul_le_mul_of_nonneg_right halpha hq.le
        _ = q / 1000 := by ring
    have hlocal := hlocalization o hu hstat henergy hF D hsmall P₀ hP₀ hcoarse
      a ha (h8.trans hgDR) cp (2 * (1 / (10 : ℝ) ^ 16)) hcutoff hquery
    right
    right
    refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane.trans_le hstarAnn, ?_, ?_, ?_, ?_, hraw, hterminal⟩
    · intro x hx r hr hcr hr4
      obtain ⟨hQrank, hQscore, hQclip⟩ := hassigned x hx r hr hcr hr4
      exact ⟨hQrank, hQscore.trans_le hstarAnn, hQclip⟩
    · dsimp only
      intro x hx hout
      obtain ⟨s, hspos, hslow, hshigh, hball, hsym⟩ := hlocal x hx hout
      refine ⟨s, hspos, hslow, hshigh, hball, hsym, ?_⟩
      intro r hr
      exact not_mem_quantitativeStratumAtScale_of_symmetry (ball o 1) hsym hspos
        (hshigh.trans_lt (by norm_num)) (hr.trans hslow)
    · refine ⟨hfinite, hDini, hcoverN, hcoverP, hupperK, hupperFinite,
        hsmall, ?_, h8, hback, hfine, ?_⟩
      · exact hreg.trans (min_le_min le_rfl
          (div_le_div_of_nonneg_right hstarAnn (by norm_num)))
      · dsimp only
        intro x hx
        obtain ⟨hc0, hccap, hpos, hzero, hsym⟩ := hcert x hx
        refine ⟨hc0, hccap, ?_, ?_, ?_⟩
        · intro hcx
          exact ⟨(hpos hcx).1, (hpos hcx).2.trans_le hstarAnn⟩
        · intro hcx
          obtain ⟨density, hdensity, htendsto, hgap, hupperGap⟩ := hzero hcx
          exact ⟨density, hdensity, htendsto, hgap, hupperGap.trans_le hstarAnn⟩
        · intro r hr hr4
          obtain ⟨hk, hn, Q, hQne, hQrank, hQclip⟩ := hsym r hr hr4
          refine ⟨localized_symmetry_tolerance_mono hk hstarAnn,
            hn, Q, hQne, hQrank, hQclip.trans_le ?_⟩
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hstarAnn hk.1.le)
    · obtain ⟨htop, hgraph, hanalytic, hrest⟩ := hgeometry
      refine ⟨htop, ?_, ?_, hrest⟩
      · intro x hx hρx
        obtain ⟨P, q, hP, hproj, G, hcont, hsub, heq, hcenter, hderiv⟩ :=
          hgraph x hx hρx
        refine ⟨P, q, hP, hproj, G, hcont, hsub, heq,
          hcenter.trans (mul_le_mul_of_nonneg_right hstarAnn hρx.le), ?_⟩
        intro v hv
        exact (hderiv v hv).trans (mul_le_mul_of_nonneg_right hstarAnn hρx.le)
      · intro x hx
        obtain ⟨hρx, hρeq, hpos, hzero, hsym⟩ := hanalytic x hx
        refine ⟨hρx, hρeq, ?_, ?_, ?_⟩
        · intro hρpos
          exact (hpos hρpos).trans_le hstarAnn
        · intro hρzero
          obtain ⟨density, hdensity, htendsto, hgap⟩ := hzero hρzero
          exact ⟨density, hdensity, htendsto, hgap.trans_le hstarAnn⟩
        · intro r hr hball
          obtain ⟨hk, hn, Q, hQne, hQrank, hQclip⟩ := hsym r hr hball
          refine ⟨localized_symmetry_tolerance_mono hk hstarAnn,
            hn, Q, hQne, hQrank, hQclip.trans_le ?_⟩
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hstarAnn hk.1.le)

open Classical in
/-- Retain the original public contract on the same construction. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_localized
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ (εloc : ℝ), 0 < εloc →
      ∃ σ > (0 : ℝ), σ ≤ 1 / 8 ∧
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ →
            AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (∀ x ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball a 4,
              ∀ r : ℝ, 0 < r → 2 * cv ((1 / 2 : ℝ) • (x - a)) < r → r ≤ 4 →
              let Q := (L ((1 / 2 : ℝ) • (x - a)) (r / 2)).map
                ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) a).toAffineMap.comp
                  (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) 2))
              Module.finrank ℝ Q.direction = k ∧
                weakSymmetryEnergy hu Q.direction x r < δann ∧
                hausdorffEDist
                  (range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball x r)
                  ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball x r) ≤
                    ENNReal.ofReal
                      ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let T := K ∩ ball o 2
             let Uraw := ⋃ y ∈ T,
               closedBall y (min (c y) (2 * (1 / (10 : ℝ) ^ 16)) / 100)
             ∀ x ∈ ball o 1, x ∉ Uraw →
               ∃ s, 0 < s ∧ σ * infDist x T ≤ s ∧ s ≤ 1 / 2 ∧
                 ball x s ⊆ ball o 20 ∧ IsQuantitativelySymmetric hu (k + 1) εloc x s ∧
                 ∀ r : ℝ, r ≤ σ * infDist x T →
                   x ∉ quantitativeStratumAtScale hu (ball o 1) k εloc r) ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) <
                              (∞ : ℝ≥0∞)) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let Uraw := ⋃ x ∈ T, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Araw := ball o 2 \ Uraw
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             MeasurableSet Uraw ∧ MeasurableSet Araw ∧
               Araw ∩ ball o 1 = A ∩ ball o 1 ∧
               ball o 1 ⊆ Araw ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 2 ∩
                      {x | min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_rectifiable_localized d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ εloc hεloc
  obtain ⟨σ, hσ, hσcap, hparameters⟩ := hparameters Λ hΛ εloc hεloc
  refine ⟨σ, hσ, hσcap, ?_⟩
  intro δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _hfullCover, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)

end DeGiorgi
end
