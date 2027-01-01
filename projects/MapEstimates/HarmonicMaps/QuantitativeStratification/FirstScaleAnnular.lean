/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.FirstScaleEnergy
import HarmonicMaps.QuantitativeStratification.AnnularParameters

import HarmonicMaps.QuantitativeStratification.AnnularGramMass

import HarmonicMaps.Geometry.Reifenberg.LimitPacking

/-!
# An original-source first annular candidate alternative

The joint annular parameters are chosen before requesting their exact symmetry
tolerance and anchor loss from
the first energy dichotomy. The result retains one actual L/hF/D and its
cutoff/image; the alternative higher-symmetry ball covers the ORIGINAL unit ball.
The Gram alternative retains interior mass and rectifiability on the same
constructed image. Carrier packing follows on the original unit window; the E/F
branch retains its finite marker packing. No full annular structure, positive-tube
refinement, or packing for the entire zero part of the original B2 truncation is
asserted here.

Source: Chow--Jiang--Naber, Chapter9, working v65,
`p:annular_decomp:first_geometric_candidate`.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- Before choosing the actual map or its rank, fix parameters for either an
original-baseline E/F cover, one actual higher-symmetry ball, or a same-source
annular candidate. Its globally closed reduced tube covers the original unit
ball together with the open candidate and the genuine zero-cutoff set.
The quantitative local conclusions and graph budget belong to the SAME family.
The candidate branch does not assert a cover of its positive tube by b/e/f balls.
-/
theorem exists_original_source_first_annular_candidate_parameters
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    {δann εann ζ ν : ℝ} (hδann : 0 < δann) (hεann : 0 < εann)
    (hζ : 0 < ζ) (hν : 0 < ν) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h ξ C : ℝ,
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ,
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
            (annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
            Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε₀))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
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
              ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
                annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
                  k g ε₀ M z (q x r) ∧
                dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
                L x r = AffineSubspace.mk' z P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            have tube := ⋃ y ∈ K, closedBall y (ρ y)
            have A := ball a 2 \ tube
            IsClosed K ∧ Continuous ρ ∧
              (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
              IsClosed tube ∧ IsOpen A ∧
              ball o 1 ⊆ A ∪
                ((⋃ y ∈ {y | y ∈ K ∩ ball a 4 ∧ 0 < c y}, closedBall y (ρ y)) ∪
                  {x | x ∈ K ∩ ball o 1 ∧ c x = 0}) ∧
              ∀ x ∈ K ∩ ball a 4,
                0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                (0 < c x →
                  0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                    regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
                (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                  Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                  0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                    regularizedDirichletEnergy hu x 8 - density < ζ) ∧
                ∀ r : ℝ, ρ x < r → r ≤ 4 →
                  IsQuantitativelySymmetric hu k δann x r ∧
                    ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                    ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                      Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                      hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                        ENNReal.ofReal (δann * r)) := by
  classical
  dsimp only
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let εmid := F * εann
  let ε₀ := (2 : ℝ) ^ (d + 1) * εmid
  let ε₁ := F * ε₀
  obtain ⟨M₁, M₂, g, η, h, hg, hη, hh, hproduce⟩ :=
    exists_annular_limit_energy_symmetry_parameters d hd Λ hΛ hδann hεann hζ
  obtain ⟨ξ, hξ, C, hC, hdichotomy⟩ :=
    exists_original_baseline_symmetric_anchor_or_energy_drop_cover d hd hΛ hη hν hh
  refine ⟨M₁, M₂, g, η, h, ξ, C, hg, hη, hh, hξ, hC, ?_⟩
  intro n u o hu hstat henergy k
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  rcases hdichotomy o hu hstat henergy k with hanchor | hcover
  · obtain ⟨a, ha, hnear, _, _, P₀, hP₀, hscore⟩ := hanchor
    by_cases hhigh : IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10
    · right
      left
      refine ⟨a, ha, ?_, hhigh, ?_⟩
      · intro x hx
        have hxo : dist x o < 1 := hx
        have hoa : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
        exact (dist_triangle x o a).trans_lt (by linarith only [hxo, hoa])
      · have hkd : k ≤ d := by
          have hp := Submodule.finrank_le P₀
          simpa only [hP₀, finrank_euclideanSpace_fin] using hp
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hkd
    · right
      right
      have hb : BddAbove ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) := by
        refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ *
          (∫ y in ball o 20, weakEnergyDensity hu y), ?_⟩
        rintro _ ⟨y, _, rfl⟩
        exact (le_abs_self _).trans
          (by simpa only [Real.norm_eq_abs] using norm_regularizedDirichletEnergy_le hu y 16)
      have hupper : regularizedDirichletEnergy hu a 16 ≤ M :=
        le_csSup hb ⟨a, ha, rfl⟩
      refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh, ?_⟩
      obtain ⟨L, hF, D, hsmall, hreg, h8, hback, hfine, hpoint⟩ :=
        hproduce n u o hu a P₀ k M hstat ha hP₀ henergy hupper hnear hscore hhigh
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
      let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
      let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
      let tube := ⋃ y ∈ K, closedBall y (ρ y)
      let A := ball a 2 \ tube
      obtain ⟨hK, _hc, hρ, hρbounds, _hscale, htube, _hopen4, htube3⟩ :=
        annular_limit_reduced_tube_closed hw P₀ k g ε₀ M a D hF hsmall
      have hopen : IsOpen A := isOpen_ball.sdiff htube
      have hcover : ball o 1 ⊆ A ∪
          ((⋃ y ∈ {y | y ∈ K ∩ ball a 4 ∧ 0 < c y}, closedBall y (ρ y)) ∪
            {x | x ∈ K ∩ ball o 1 ∧ c x = 0}) := by
        intro x hx
        have hx2 : x ∈ ball a 2 := by
          have hxo : dist x o < 1 := hx
          have hoa : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
          exact (dist_triangle x o a).trans_lt (by linarith only [hxo, hoa])
        by_cases hxtube : x ∈ tube
        · have hx3 : x ∈ ball a 3 := (ball_subset_ball (by norm_num)) hx2
          have hrestricted :
              x ∈ (⋃ y ∈ K ∩ ball a 4, closedBall y (ρ y)) ∩ ball a 3 := by
            rw [← htube3]
            exact ⟨hxtube, hx3⟩
          obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hrestricted.1
          by_cases hcy : 0 < c y
          · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨y, ⟨hy, hcy⟩, hxy⟩))
          · have hcy0 : c y = 0 := le_antisymm (le_of_not_gt hcy) (hpoint y hy).1
            have hρy : ρ y = 0 := by simp only [ρ, hcy0]; norm_num
            have hxy' : x = y := by
              rw [hρy, Metric.closedBall_zero] at hxy
              exact Set.mem_singleton_iff.mp hxy
            subst x
            exact Or.inr (Or.inr ⟨⟨hy.1, hx⟩, hcy0⟩)
        · exact Or.inl ⟨hx2, hxtube⟩
      refine ⟨L, hF, D, hsmall, hreg, h8, hback, hfine, ?_⟩
      exact ⟨hK, hρ, hρbounds, htube, hopen, hcover, hpoint⟩
  · exact Or.inl hcover

end DeGiorgi

/-!
# An original-source first Gram-family alternative with interior coverage

The actual rectifiable Gram producer is selected before requesting its symmetry
threshold and anchor loss from the original-baseline first energy dichotomy.
The result has three branches: the original E/F cover, one B5 higher-symmetry
covering ball, or one actual Gram family with every conclusion of the producer.
The cutoff budgets precede all later tolerances, and the rank satisfies k < d.

This is a first construction alternative, not the maximal-annular theorem.
No terminal cover or packing of the Gram family's positive tube is asserted.
The Lipschitz covering now includes the actual physical carrier in the ORIGINAL
unit ball. Finite mass is on its normalized 33/64 collar; local Dini finiteness
and normalized Lipschitz coverage are on the half ball. The producer is called
once. Packing is a separate application to its returned D/hF and collar bound.

Sources: Chow--Jiang--Naber, Chapter9, revision2026-10-26-v98,
`l:annular_decomp:symmetric_anchor_or_energy_cover`,
`p:annular_decomp:first_geometric_candidate`,
`p:annular_decomp:gram_window_joint`; the interior rectifiable producer is the
sole new-family construction used below. The short case proof follows the
existing FirstScaleAnnular proof; its analytical producer proof is not copied.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- Fixed cutoff budgets give an original-source three-way alternative at every
proper rank. The third branch retains the complete conclusion of the actual
interior rectifiable Gram producer for one L/hF/D. The E/F branch includes its
finite-marker packing conclusion; the Gram branch has no terminal
packing and does not identify a maximal annular region. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_candidate_outer_mass
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ ν : ℝ}, 0 < δann → 0 < εann → 0 < ζ → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h ξ C : ℝ,
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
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
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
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
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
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
                  regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < ζ) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_outer_mass d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ ν hδann hεann hζ hν
  dsimp only
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let εmid := F * εann
  let ε₀ := (2 : ℝ) ^ (d + 1) * εmid
  let ε₁ := F * ε₀
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ :=
    hparameters Λ hΛ hδann hεann hζ
  obtain ⟨ξ, hξ, C, hC, hdichotomy⟩ :=
    exists_original_baseline_symmetric_anchor_or_energy_drop_cover d hd hΛ hη hν hh
  refine ⟨g, η, h, ξ, C, hg, hη, hh, hξ, hC, ?_⟩
  intro n u o hu hstat henergy k hkd
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  rcases hdichotomy o hu hstat henergy k with hanchor | hcover
  · obtain ⟨a, ha, hnear, _, _, P₀, hP₀, hscore⟩ := hanchor
    by_cases hhigh : IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10
    · right
      left
      refine ⟨a, ha, ?_, hhigh, ?_⟩
      · intro x hx
        have hxo : dist x o < 1 := hx
        have hoa : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
        exact (dist_triangle x o a).trans_lt (by linarith only [hxo, hoa])
      · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hkd.le
    · right
      right
      have hb : BddAbove ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) := by
        refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ *
          (∫ y in ball o 20, weakEnergyDensity hu y), ?_⟩
        rintro _ ⟨y, _, rfl⟩
        exact (le_abs_self _).trans
          (by simpa only [Real.norm_eq_abs] using norm_regularizedDirichletEnergy_le hu y 16)
      have hupper : regularizedDirichletEnergy hu a 16 ≤ M :=
        le_csSup hb ⟨a, ha, rfl⟩
      refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh, ?_⟩
      exact hproduce n u o hu a P₀ k M hstat ha hkd hP₀ henergy hupper hnear hscore hhigh
  · exact Or.inl hcover


/-- The original mass windows follow by restriction on the same construction. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_candidate_interior
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ ν : ℝ}, 0 < δann → 0 < εann → 0 < ζ → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h ξ C : ℝ,
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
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
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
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
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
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
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (17 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (17 / 32 - ‖x‖) →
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
                  regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < ζ) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_candidate_outer_mass d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ ν hδann hεann hζ hν
  obtain ⟨g, η, h, ξ, C, hg, hη, hh, hξ, hC, hcases⟩ :=
    hparameters Λ hΛ hδann hεann hζ hν
  refine ⟨g, η, h, ξ, C, hg, hη, hh, hξ, hC, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hdata⟩ := hgram
    right
    right
    refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, ?_⟩
    rcases hdata with
      ⟨hfiniteMeasure, hlocal, hcover, hphysical, hlimit, hinterior, hrest⟩
    refine ⟨hfiniteMeasure, hlocal, hcover, hphysical, ?_, ?_, hrest⟩
    · intro x hx hxb R hR hRcap
      exact hlimit x hx (ball_subset_ball (by norm_num) hxb) R hR hRcap
    · intro m hm x hx hxnorm r hr hrad
      apply hinterior m hm x hx (by linarith only [hxnorm]) r hr
      exact hrad.trans (mul_le_mul_of_nonneg_left (by linarith :
        (17 / 32 : ℝ) - ‖x‖ ≤ 25 / 32 - ‖x‖) (by positivity))

end DeGiorgi
end
