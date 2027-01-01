/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.EnergyDropCover
import HarmonicMaps.QuantitativeStratification.SmallEnergyCover
import HarmonicMaps.Analysis.Normed.FiniteCenterPacking

/-!
# An original-source first energy dichotomy

The map needs no initial radial-symmetry hypothesis. Either a near-maximal
anchor is k-symmetric, or low-anchor and shifted high-anchor mechanisms supply
an actual whole-cell E/F cover. The positive-symmetry alternative does not
construct an annular region. All constants precede the map and target.

Source: Chow--Jiang--Naber, Chapter9, working v63
`l:annular_decomp:symmetric_anchor_or_energy_cover`. The full First Scale
annular and terminal-packing conclusions remain separate.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

/-- A stationary map either has a near-maximal symmetric anchor or an
original-baseline whole-ball energy-drop cover with small exceptional content.
The same original source and covered ball are retained in both cases. The
anchor loss is prescribed by the caller before the output energy gap. The
common gap and packing constant may depend on all these analytic parameters. -/
theorem exists_original_baseline_symmetric_anchor_or_energy_drop_cover
    (d : ℕ) (hd : 0 < d) {Λ β η h : ℝ}
    (hΛ : 0 ≤ Λ) (hβ : 0 < β) (hη : 0 < η) (hh : 0 < h) :
    ∃ ξ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
        IsDomainStationary hu →
        (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ,
        let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
        (∃ a ∈ ball o 1, M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          IsQuantitativelySymmetric hu k β a 4) ∨
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < η ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k := by
  classical
  obtain ⟨r, hr, hr32, C₀, hC₀, hparameters⟩ :=
    exists_original_baseline_shifted_anchor_energy_drop_content_cover d hd hη
  obtain ⟨κ₀, hκ₀, ζ, hζ, hhigh⟩ := hparameters hΛ hβ
  let κ : ℝ := min κ₀ (h / 2)
  have hκ : 0 < κ := lt_min hκ₀ (half_pos hh)
  have hκ₀bound : κ ≤ κ₀ := min_le_left _ _
  have hκh : 2 * κ ≤ h := by
    have hle : κ ≤ h / 2 := min_le_right _ _
    linarith only [hle]
  obtain ⟨hρ, N, hlow⟩ := exists_finite_small_ball_energy_drop_cover d hΛ hκ
  let ρ : ℝ := min (1 / 32) (κ / (8 * (Λ + 1)))
  let ξ : ℝ := min κ ζ
  let C : ℝ := C₀ + N + 1
  have hξ : 0 < ξ := lt_min hκ hζ
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₀C : C₀ ≤ C := by
    dsimp only [C]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith only [hN]
  have hNC : (N : ℝ) ≤ C := by dsimp only [C]; linarith only [hC₀]
  refine ⟨ξ, hξ, C, hC, ?_⟩
  intro n o u hu hstat henergy k
  dsimp only
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  by_cases hanchor : ∃ a ∈ ball o 1, M - 2 * κ ≤ regularizedDirichletEnergy hu a 1
  · obtain ⟨a, ha, hnear⟩ := hanchor
    by_cases hsym : IsQuantitativelySymmetric hu k β a 4
    · exact Or.inl ⟨a, ha, (by linarith only [hnear, hκh]), hsym⟩
    · have hnear₀ : M - 2 * κ₀ ≤ regularizedDirichletEnergy hu a 1 := by
        linarith only [hnear, hκ₀bound]
      obtain ⟨E, F, hdisj, hball, hcover, hsource, hgap, he, hf, hpacking⟩ :=
        hhigh o a hu hstat henergy ha hnear₀ hsym
      refine Or.inr ⟨r, hr, hr32, E, F, hdisj, hball, hcover, hsource,
        ?_, he.trans hC₀C, hf, ?_⟩
      · intro z hz
        exact (hgap z hz).trans_le (sub_le_sub_left (min_le_right κ ζ) M)
      · intro I x s R hR hballs hmeet hsub
        exact (hpacking x s hR hballs hmeet hsub).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₀C) _)
  · have hpointwise (a : EuclideanSpace ℝ (Fin d)) (ha : a ∈ ball o 1) :
        regularizedDirichletEnergy hu a 1 ≤ M - 2 * κ := by
      have hh : ¬ M - 2 * κ ≤ regularizedDirichletEnergy hu a 1 :=
        fun hle => hanchor ⟨a, ha, hle⟩
      exact (lt_of_not_ge hh).le
    obtain ⟨S, hSball, hScover, hScard, hScontent, hSgap⟩ :=
      hlow n o u hu hstat henergy M hpointwise
    have hρ32 : ρ ≤ 1 / 32 := min_le_left _ _
    refine Or.inr ⟨ρ, hρ, hρ32, S, ∅, Finset.disjoint_empty_right S, ?_, ?_, ?_,
      ?_, (hScontent k).trans hNC, ?_, ?_⟩
    · intro x hx
      exact hSball x (by simpa only [Finset.union_empty, Finset.mem_coe] using hx)
    · intro x hx
      obtain ⟨z, hz, hxz⟩ := hScover x hx
      exact mem_iUnion₂.mpr ⟨z, by simpa only [Finset.union_empty] using hz, hxz⟩
    · intro z hz
      rw [Finset.union_empty] at hz
      exact (hSgap z hz).1
    · intro z hz
      exact (hSgap z hz).2.trans_le (sub_le_sub_left (min_le_left κ ζ) M)
    · simpa only [Finset.sum_empty] using hη
    · intro I x s R hR hballs hmeet hsub
      let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have hp := Metric.tsum_pow_le_card_mul_of_disjoint_ball_meets_finset
        (S ∪ ∅) x s o hR hballs hmeet hsub k
      rw [Finset.union_empty] at hp
      have hcardR : (S.card : ℝ) ≤ C := (by exact_mod_cast hScard :
        (S.card : ℝ) ≤ N).trans hNC
      have hcardE : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal C := by
        simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcardR
      exact hp.trans (mul_le_mul_left hcardE _)

end DeGiorgi
