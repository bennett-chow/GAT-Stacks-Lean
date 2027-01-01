/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.FirstScaleEnergy
import HarmonicMaps.QuantitativeStratification.FullRankSymmetry
import HarmonicMaps.MeasureTheory.EuclideanBallPacking


/-!
# The full-rank original-source first-scale alternative

Source: Chapter9, `c:annular_decomp:full_rank_first_scale`, working book v106.
One application of the existing all-rank first energy dichotomy supplies either
its unchanged finite E/F cover or the literal full-dimensional zero-cutoff data.
-/

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi

private theorem fullRank_disjoint_ball_volume_packing
    {d : ℕ} (o : EuclideanSpace ℝ (Fin d)) {I : Type*}
    (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
    (hs : ∀ i, 0 < s i)
    (hdisj : Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))))
    (hsub : ∀ i, ball (x i) (s i) ⊆ ball o 4) :
    ∑' i, ENNReal.ofReal (s i) ^ d ≤ (4 : ℝ≥0∞) ^ d := by
  simpa only [ENNReal.ofReal_ofNat] using
    MeasureTheory.tsum_pow_le_of_disjoint_euclidean_balls_subset_ball o
      (by norm_num : (0 : ℝ) < 4) x s hs hdisj hsub

private theorem fullRank_anchor_baseline_lt
    {d n : ℕ} (o a : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20))
    {M h β : ℝ} (hanchor : M - h ≤ regularizedDirichletEnergy hu a 1)
    (hsym : IsQuantitativelySymmetric hu d β a 4) :
    M < h + (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) / 16) * β := by
  obtain ⟨h4pos, h4, P, hP, hscore⟩ := hsym
  have htop : P = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa only [finrank_euclideanSpace_fin] using hP)
  subst P
  have h1 : ball a 1 ⊆ ball o 20 := (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4)).trans h4
  have hi : regularizedDirichletEnergy hu a 1 ≤
      ∫ x in ball a 4, weakEnergyDensity hu x := by
    have hh := regularizedDirichletEnergy_le_scaledDirichletEnergy hu measurableSet_ball a
      (by norm_num : (0 : ℝ) < 1) h1
    simp only [scaledDirichletEnergy, Real.one_rpow, one_mul] at hh
    exact hh.trans (setIntegral_mono_set ((integrable_weakEnergyDensity hu).mono_set h4)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Eventually.of_forall (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4))))
  have ht := integral_weakTangentialEnergyDensity_le_weakSymmetryEnergy
    hu ⊤ a h4pos h4
  simp only [weakTangentialEnergyDensity_top] at ht
  rw [Measure.addHaar_real_ball_center] at ht
  norm_num only [show (4 : ℝ) ^ 2 = 16 by norm_num] at ht
  have hA : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) / 16 := by
    apply div_pos _ (by norm_num)
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hh := hi.trans_lt (ht.trans_lt (mul_lt_mul_of_pos_left hscore hA))
  linarith only [hanchor, hh]

/-- Full rank needs no Gram construction: one original-source energy dichotomy
returns either the original E/F cover or the literal flat zero-cutoff annular data.
The second alternative has T=B2, rho=0, empty raw annulus and full T0 packing. -/
theorem exists_original_source_full_rank_energy_cover_or_flat_annular_data
    (d : ℕ) (hd : 0 < d) {Λ δ η : ℝ}
    (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ξ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu → (∫ x in ball o 20, weakEnergyDensity hu x) ≤ Λ →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
        ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
          Disjoint E F ∧ (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
          ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
          (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
          (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
            ball z r) < M - ξ) ∧
          (∑ _z ∈ E, r ^ d) ≤ C ∧ (∑ _z ∈ F, r ^ d) < η ∧
          ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
            {R : ℝ}, 0 ≤ R →
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
            (∀ i, ball (x i) (s i) ⊆ ball o R) →
            ∑' i, ENNReal.ofReal (s i) ^ d ≤ ENNReal.ofReal C * ENNReal.ofReal R ^ d) ∨
      ((ball o 2 \ ⋃ x ∈ ball o 2, closedBall x (0 : ℝ)) = ∅ ∧
        ball o 1 ⊆ ball o 2 ∧
        (∀ x ∈ ball o 2, ∀ r, ball x r ⊆ ball o 2 →
          (ball o 2 ∩ ball x r) = ball x r) ∧
        (∀ x ∈ ball o 2,
          (∀ r, 0 < r → r ≤ 2 → IsQuantitativelySymmetric hu d δ x r) ∧
          (∀ ε r, ¬ IsQuantitativelySymmetric hu (d + 1) ε x r) ∧
          ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            |regularizedDirichletEnergy hu x 4 - density| < δ) ∧
        ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
          (∀ i, 0 < s i) →
          Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
          (∀ i, ball (x i) (s i) ⊆ ball o 4) →
          ∑' i, ENNReal.ofReal (s i) ^ d ≤ (4 : ℝ≥0∞) ^ d) := by
  obtain ⟨κ, hκ, hsmall⟩ := exists_full_rank_small_baseline_tolerance d hδ
  let A : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 4) / 16
  have hA : 0 ≤ A := by positivity
  let β : ℝ := κ / (4 * (A + 1))
  let h : ℝ := κ / 4
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hh : 0 < h := by dsimp only [h]; positivity
  obtain ⟨ξ, hξ, C, hC, hfirst⟩ :=
    exists_original_baseline_symmetric_anchor_or_energy_drop_cover d hd hΛ hβ hη hh
  refine ⟨ξ, hξ, C, hC, ?_⟩
  intro n o u hu hstat henergy
  dsimp only
  rcases hfirst o hu hstat henergy d with ⟨a, _ha, hanchor, hsym⟩ | hcover
  · have hM := fullRank_anchor_baseline_lt o a hu hanchor hsym
    have hbudget : h + A * β < κ := by
      have hβeq : β * (4 * (A + 1)) = κ :=
        div_mul_cancel₀ _ (by positivity : 4 * (A + 1) ≠ 0)
      have hheq : 4 * h = κ := by dsimp only [h]; ring
      nlinarith only [hκ, hβ, hβeq, hheq]
    have hb : BddAbove ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) := by
      refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ *
        (∫ x in ball o 20, weakEnergyDensity hu x), ?_⟩
      rintro t ⟨y, _, rfl⟩
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
        norm_regularizedDirichletEnergy_le hu y 16)
    have hθ : regularizedDirichletEnergy hu o 16 < κ :=
      (le_csSup hb ⟨o, mem_ball_self (by norm_num), rfl⟩).trans_lt
        (hM.trans hbudget)
    refine Or.inr ⟨?_, ball_subset_ball (by norm_num), ?_, hsmall o hu hstat hθ, ?_⟩
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hnot⟩
      apply hnot
      exact mem_iUnion₂.mpr ⟨x, hx, mem_closedBall_self (by norm_num)⟩
    · intro x _hx r hsub
      exact inter_eq_right.mpr hsub
    · intro I x s hs hdisj hsub
      exact fullRank_disjoint_ball_volume_packing o x s hs hdisj hsub
  · exact Or.inl hcover

end DeGiorgi
