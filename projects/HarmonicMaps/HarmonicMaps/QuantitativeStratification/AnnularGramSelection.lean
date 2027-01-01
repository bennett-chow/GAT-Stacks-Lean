/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.GramPlaneSelectionScaling
import HarmonicMaps.QuantitativeStratification.WindowedAnnularStopping

/-!
# Same-ball Gram planes retaining their quantitative displacement

The original intersection API is a thin consequence of this same selection.
The actual Good window gives symmetry and nonsymmetry on Hr. The selected
normal anchor lies in the open query ball under one explicit scalar budget.
The pointwise drop retains the larger B_(5Hr/2) source. These are one-plane
conclusions; coherence, family/carrier identity and uniform mass remain open.
Source: working2026-10-26-v83, Chapter9, same-ball Good-plane lemma.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- A bounded Good certificate selects a map-dependent affine plane at the
SAME fine symmetry radius. The single scalar budget gives both coercivity
smallness and quarter-query-radius anchor displacement. In particular its
own anchor lies in the open query ball. The tangential minimum, strict score,
normal anchor, and pointwise energy fit concern this one plane. -/
theorem IsDomainStationary.exists_same_ball_gram_plane_with_displacement_of_windowed_good
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {S δ ε M q r H : ℝ} {k : ℕ} {x z : E}
    (hk : k < d) (hε : 0 < ε) (hr : 0 < r) (hH : 1 ≤ H)
    (hgood : windowedAnnularGoodRadius hu D S k δ ε M z q)
    (hq : q ≤ 3 * r / 2) (hzx : dist z x < 3 * r / 4)
    (hupper : H * r ≤ S) (hball : ball z (5 * (H * r / 2)) ⊆ Ω)
    (hbudget : 192 * ((k : ℝ) + 1) * H ^ 2 * δ ≤ ε) :
    ∃ (P : Submodule ℝ E) (w : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball z (H * r), weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball z (H * r), weakTangentialEnergyDensity hu Q y) ∧
      w - z ∈ Pᗮ ∧ weakSymmetryEnergy hu P z (H * r) < 7 * δ ∧
      ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε ∧
      dist w z ≤ r / 4 ∧ w ∈ ball x r ∧
      ∀ y ∈ ball z (H * r / 2),
        (ε * volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
            (infDist y (AffineSubspace.mk' w P : Set E) ^ 2 / (H * r / 2) ^ 2) ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu y (4 * (H * r / 2)) -
              regularizedDirichletEnergy hu y (H * r / 2)) := by
  let s := H * r / 2
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num) hH
  have hs : 0 < s := div_pos (mul_pos hHpos hr) (by norm_num)
  have htwo : 2 * s = H * r := by dsimp only [s]; ring
  have hqquery : q / 2 ≤ H * r := by
    have hHr := mul_le_mul_of_nonneg_right hH hr.le
    linarith only [hq, hHr, hr]
  have hsource : ball z (H * r) ⊆ Ω :=
    (ball_subset_ball (by dsimp only [s] at hs; linarith only [hs] :
      H * r ≤ 5 * (H * r / 2))).trans hball
  obtain ⟨houter, hn⟩ := hgood.2.1 (H * r) hqquery hupper hsource
  have hδpos : 0 < δ := houter.tolerance_pos
  have hHsq : 1 ≤ H ^ 2 := by nlinarith only [hH, sq_nonneg (H - 1)]
  have hp : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hpH : 1 ≤ ((k : ℝ) + 1) * H ^ 2 :=
    hHsq.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hp (sq_nonneg H))
  have hcoef : 8 ≤ 192 * ((k : ℝ) + 1) * H ^ 2 := by nlinarith only [hpH]
  have hweighted := mul_le_mul_of_nonneg_right hcoef hδpos.le
  have hunit : 2 * δ ≤ ε / 4 := by nlinarith only [hweighted, hbudget]
  obtain ⟨P, w, hP, hmin, hnormal, hscore, hanchor, hfit⟩ :=
    h.exists_affine_gram_plane_of_same_ball_symmetry hΩ hΩb hk hε hs hball
      (by simpa only [htwo] using houter) (by simpa only [htwo] using hn) hunit
  have hanchor' : ‖w - z‖ ^ 2 ≤
      12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε := by
    calc
      ‖w - z‖ ^ 2 ≤ s ^ 2 * (48 * ((k : ℝ) + 1) * δ / ε) := hanchor
      _ = 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε := by dsimp only [s]; ring
  have hquarter : s ^ 2 * (48 * ((k : ℝ) + 1) * δ / ε) ≤ (r / 4) ^ 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hε).mpr
    have hh := mul_le_mul_of_nonneg_right hbudget (sq_nonneg r)
    dsimp only [s]
    nlinarith only [hh]
  have hdist : dist w z ≤ r / 4 := by
    rw [dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ r / 4)).mp
      (hanchor.trans hquarter)
  have hw : w ∈ ball x r := by
    change dist w x < r
    calc
      dist w x ≤ dist w z + dist z x := dist_triangle _ _ _
      _ < r / 4 + 3 * r / 4 := add_lt_add_of_le_of_lt hdist hzx
      _ = r := by ring
  refine ⟨P, w, hP, ?_, hnormal, ?_, hanchor', hdist, hw, ?_⟩
  · intro Q hQ
    simpa only [htwo] using hmin Q hQ
  · simpa only [htwo] using hscore
  · exact hfit

/-- The original one-plane intersection conclusion, retaining its exact public
contract, is a thin consequence of the same selection with its sharper shift. -/
theorem IsDomainStationary.exists_same_ball_gram_plane_inter_ball_of_windowed_good
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {S δ ε M q r H : ℝ} {k : ℕ} {x z : E}
    (hk : k < d) (hε : 0 < ε) (hr : 0 < r) (hH : 1 ≤ H)
    (hgood : windowedAnnularGoodRadius hu D S k δ ε M z q)
    (hq : q ≤ 3 * r / 2) (hzx : dist z x < 3 * r / 4)
    (hupper : H * r ≤ S) (hball : ball z (5 * (H * r / 2)) ⊆ Ω)
    (hbudget : 192 * ((k : ℝ) + 1) * H ^ 2 * δ ≤ ε) :
    ∃ (P : Submodule ℝ E) (w : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball z (H * r), weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball z (H * r), weakTangentialEnergyDensity hu Q y) ∧
      w - z ∈ Pᗮ ∧ weakSymmetryEnergy hu P z (H * r) < 7 * δ ∧
      dist w z ≤ r / 4 ∧ w ∈ ball x r ∧
      ∀ y ∈ ball z (H * r / 2),
        (ε * volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
            (infDist y (AffineSubspace.mk' w P : Set E) ^ 2 / (H * r / 2) ^ 2) ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu y (4 * (H * r / 2)) -
              regularizedDirichletEnergy hu y (H * r / 2)) := by
  obtain ⟨P, w, hP, hmin, hn, hscore, _hshift, hdist, hw, hfit⟩ :=
    h.exists_same_ball_gram_plane_with_displacement_of_windowed_good hΩ hΩb hk hε hr hH
      hgood hq hzx hupper hball hbudget
  exact ⟨P, w, hP, hmin, hn, hscore, hdist, hw, hfit⟩

/-- Fine-radius source bookkeeping. The extra pointwise-drop source is `B₅.₅`,
not merely `B₄`: a Good center lies in `B₃`, and `Hr < 1`. -/
private theorem same_ball_fine_window_source
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    {δ ε M q r : ℝ} {k : ℕ} {z : E}
    (hgood : windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε M z q)
    (hr : r < 1 / (10 : ℝ) ^ 16) (hsource : ball (0 : E) (11 / 2) ⊆ Ω) :
    (10 : ℝ) ^ 16 * r ≤ 1 ∧
      ball z (5 * ((10 : ℝ) ^ 16 * r / 2)) ⊆ Ω := by
  have hHr : (10 : ℝ) ^ 16 * r < 1 := by
    have hh := (lt_div_iff₀ (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 16)).mp hr
    simpa only [mul_comm] using hh
  refine ⟨hHr.le, ?_⟩
  apply (ball_subset_ball' (y := (0 : E)) ?_).trans hsource
  have hz3 : dist z 0 < 3 := hgood.1
  linarith only [hz3, hHr]

/-- The actual source of `v(y)=u(a+2y)`, with `a ∈ B₁(o)`, contains `B₉.₅`.
This derives the enlarged margin without manufacturing `B₂₀(a)`. -/
private theorem enlarged_source_contains_nineteen_halves {o a : E} (ha : a ∈ ball o 1) :
    ball (0 : E) (19 / 2) ⊆
      (fun y : E => a + (2 : ℝ) • y) ⁻¹' ball o 20 := by
  intro y hy
  have hyn : ‖y‖ < 19 / 2 := by simpa only [mem_ball, dist_zero_right] using hy
  have hao : dist a o < 1 := ha
  have hdy : dist (a + (2 : ℝ) • y) a = 2 * ‖y‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    norm_num
  change dist (a + (2 : ℝ) • y) o < 20
  calc
    dist (a + (2 : ℝ) • y) o ≤ dist (a + (2 : ℝ) • y) a + dist a o :=
      dist_triangle _ _ _
    _ < 20 := by rw [hdy]; linarith only [hyn, hao]

end DeGiorgi
end
