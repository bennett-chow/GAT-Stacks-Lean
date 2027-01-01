/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ExtendedComparison

/-!
# Scale-dependent coherence errors

The normalized supremum uses extended Hausdorff distance, so an empty clipped
plane cannot silently contribute zero. Its finiteness and quantitative bounds
are consequences of the source family hypotheses. The window factor is real;
the book uses powers of ten.
-/
open Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized clipped-plane error over the prescribed center and scale
window. The supremum of an empty family is zero. -/
def coherenceError (D : Set E) (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E)
    (x : E) (r A : ℝ) : ℝ≥0∞ :=
  ⨆ y₁ ∈ ball x (A * r) ∩ D, ⨆ y₂ ∈ ball x (A * r) ∩ D,
  ⨆ s₁ : ℝ, ⨆ s₂ : ℝ, ⨆ (_ : max (c y₁) (r / A) < s₁),
  ⨆ (_ : s₁ < min (A * r) 2), ⨆ (_ : max (c y₂) (r / A) < s₂),
  ⨆ (_ : s₂ < min (A * r) 2),
    hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x (A * r))
      ((L y₂ s₂ : Set E) ∩ ball x (A * r)) / ENNReal.ofReal r

/-- At a positive radius, bounding the supremum is equivalent to bounding
each actual clipped comparison with the appropriate scale factor. -/
theorem coherenceError_le_iff {D : Set E} {c : E → ℝ}
    {L : E → ℝ → AffineSubspace ℝ E} {x : E} {r A : ℝ} {η : ℝ≥0∞} (hr : 0 < r) :
    coherenceError D c L x r A ≤ η ↔
      ∀ y₁ ∈ ball x (A * r) ∩ D, ∀ y₂ ∈ ball x (A * r) ∩ D, ∀ s₁ s₂,
      max (c y₁) (r / A) < s₁ → s₁ < min (A * r) 2 →
      max (c y₂) (r / A) < s₂ → s₂ < min (A * r) 2 →
      hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x (A * r))
        ((L y₂ s₂ : Set E) ∩ ball x (A * r)) ≤ η * ENNReal.ofReal r := by
  simp only [coherenceError, iSup_le_iff,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]

end Reifenberg

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- Every actual query plane meets a small ball about the original base.
An admissible anchor supplies the witness even at a positive stopping radius. -/
theorem query_plane_intersects_inner_ball
    {x y : E} {r A s : ℝ} (hx : x ∈ ball (0 : E) 1)
    (hr : 0 < r) (hcr : c x ≤ r) (hA : 0 < A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hy : y ∈ ball x (A * r) ∩ ball 0 1)
    (hl : max (c y) (r / A) < s) (hh : s < min (A * r) 2) :
    ((L y s : Set E) ∩ ball x ((3 / 2 + (δ : ℝ)) * r)).Nonempty := by
  have hAr := mul_le_mul_of_nonneg_right hAmax hr.le
  have hdiv : r / (10 : ℝ) ^ 13 ≤ r / A :=
    div_le_div_of_nonneg_left hr.le hA hAmax
  have hy' : y ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1 :=
    ⟨ball_subset_ball hAr hy.1, hy.2⟩
  have hl' : max (c y) (r / (10 : ℝ) ^ 13) < s :=
    (max_le_max_left _ hdiv).trans_lt hl
  have hh' : s < min ((10 : ℝ) ^ 13 * r) 2 :=
    hh.trans_le (min_le_min_right _ hAr)
  let a := max (c x) (r / (10 : ℝ) ^ 13)
  let b := min (3 * r / 2) 2
  have hc := hF.cutoff_bounds x hx
  have hlow2 : r / (10 : ℝ) ^ 13 < 2 :=
    ((le_max_right _ _).trans_lt hl').trans (hh.trans_le (min_le_right _ _))
  have hab : a < b := by
    apply max_lt
    · exact lt_min (by linarith) hc.2
    · apply lt_min _ hlow2
      norm_num
      linarith
  let s₀ := (a + b) / 2
  have has : a < s₀ := by dsimp [s₀]; linarith
  have hsb : s₀ < b := by dsimp [s₀]; linarith
  have hsc : c x < s₀ := (le_max_left _ _).trans_lt has
  have hs0 : 0 < s₀ := hc.1.trans_lt hsc
  have hs2 : s₀ < 2 := hsb.trans_le (min_le_right _ _)
  have hsr : s₀ < 3 * r / 2 := hsb.trans_le (min_le_left _ _)
  have hsup : s₀ < (10 : ℝ) ^ 13 * r := by norm_num; linarith
  obtain ⟨z, hz, hzs⟩ := hF.intersects x hx s₀ hs0 hsc.le hs2.le
  have hxwin : x ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1 :=
    ⟨mem_ball_self (by positivity), hx⟩
  have hcomp := hF.coherent x hx r hr hcr x hxwin y hy' s₀ s has
    (lt_min hsup hs2) hl' hh'
  have hS : (((L x s₀ : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r)) ∩
      ball x (3 * r / 2)).Nonempty :=
    ⟨z, ⟨hz, ball_subset_ball hsup.le hzs⟩, ball_subset_ball hsr.le hzs⟩
  obtain ⟨w, hw, hwr⟩ := nonempty_inter_ball_of_hausdorffEDist_le
    (mul_nonneg δ.coe_nonneg hr.le) hS hcomp
  refine ⟨w, hw.1, ?_⟩
  change dist w x < (3 / 2 + (δ : ℝ)) * r
  have hwr' : dist w x < 3 * r / 2 + (δ : ℝ) * r := hwr
  linarith


end IsReifenbergSubspaceFamily

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- Smaller comparison windows retain coherence with clipping cost four.
Inner intersections are derived using an admissible anchor at the base. -/
theorem coherent_on_smaller_window
    (hδ : (δ : ℝ) ≤ 1 / 4) {x y₁ y₂ : E} {r A s₁ s₂ : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hr : 0 < r) (hcr : c x ≤ r)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hy₁ : y₁ ∈ ball x (A * r) ∩ ball 0 1) (hy₂ : y₂ ∈ ball x (A * r) ∩ ball 0 1)
    (hl₁ : max (c y₁) (r / A) < s₁) (hh₁ : s₁ < min (A * r) 2)
    (hl₂ : max (c y₂) (r / A) < s₂) (hh₂ : s₂ < min (A * r) 2) :
    hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x (A * r))
      ((L y₂ s₂ : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (4 * (δ : ℝ) * r) := by
  have hA0 : 0 < A := by linarith
  have hAr := mul_le_mul_of_nonneg_right hAmax hr.le
  have hdiv : r / (10 : ℝ) ^ 13 ≤ r / A :=
    div_le_div_of_nonneg_left hr.le hA0 hAmax
  have hball : ball x (A * r) ⊆ ball x ((10 : ℝ) ^ 13 * r) := ball_subset_ball hAr
  have h₁ : y₁ ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1 := ⟨hball hy₁.1, hy₁.2⟩
  have h₂ : y₂ ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1 := ⟨hball hy₂.1, hy₂.2⟩
  have hl₁' : max (c y₁) (r / (10 : ℝ) ^ 13) < s₁ :=
    (max_le_max_left _ hdiv).trans_lt hl₁
  have hl₂' : max (c y₂) (r / (10 : ℝ) ^ 13) < s₂ :=
    (max_le_max_left _ hdiv).trans_lt hl₂
  have hh₁' : s₁ < min ((10 : ℝ) ^ 13 * r) 2 := hh₁.trans_le (min_le_min_right _ hAr)
  have hh₂' : s₂ < min ((10 : ℝ) ^ 13 * r) 2 := hh₂.trans_le (min_le_min_right _ hAr)
  have hH := hF.coherent x hx r hr hcr y₁ h₁ y₂ h₂ s₁ s₂ hl₁' hh₁' hl₂' hh₂'
  have hs₁ : 0 < s₁ := (div_pos hr hA0).trans ((le_max_right _ _).trans_lt hl₁)
  have hs₂ : 0 < s₂ := (div_pos hr hA0).trans ((le_max_right _ _).trans_lt hl₂)
  let : FiniteDimensional ℝ (L y₁ s₁).direction :=
    (hF.dimension y₁ hy₁.2 s₁ hs₁ ((le_max_left _ _).trans hl₁.le)
      (hh₁.le.trans (min_le_right _ _))).1
  let : FiniteDimensional ℝ (L y₂ s₂).direction :=
    (hF.dimension y₂ hy₂.2 s₂ hs₂ ((le_max_left _ _).trans hl₂.le)
      (hh₂.le.trans (min_le_right _ _))).1
  have hinner (y : E) (hy : y ∈ ball x (A * r) ∩ ball 0 1)
      (s : ℝ) (hl : max (c y) (r / A) < s) (hh : s < min (A * r) 2) :
      ((L y s : Set E) ∩ ball x (A * r / 2)).Nonempty := by
    obtain ⟨w, hw, hwr⟩ := hF.query_plane_intersects_inner_ball hx hr hcr hA0 hAmax hy hl hh
    refine ⟨w, hw, ?_⟩
    have hwr' : dist w x < (3 / 2 + (δ : ℝ)) * r := hwr
    have hδr := mul_le_mul_of_nonneg_right hδ hr.le
    have hAr' := mul_le_mul_of_nonneg_right hA hr.le
    change dist w x < A * r / 2
    nlinarith
  obtain ⟨a₁, ha₁⟩ := hinner y₁ hy₁ s₁ hl₁ hh₁
  obtain ⟨a₂, ha₂⟩ := hinner y₂ hy₂ s₂ hl₂ hh₂
  have h := (L y₁ s₁).hausdorffEDist_inter_ball_le_of_subset (L y₂ s₂)
    (mul_pos hA0 hr) (mul_nonneg δ.coe_nonneg hr.le) ha₁ ha₂ hball hH
  convert h using 1
  congr 1
  ring

/-- The original large-window hypothesis bounds every smaller error function;
its finiteness is proved rather than presumed. -/
theorem coherenceError_le (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {r A : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hr : 0 < r) (hcr : c x ≤ r)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) :
    Reifenberg.coherenceError (ball 0 1) c L x r A ≤ ENNReal.ofReal (4 * (δ : ℝ)) := by
  apply (Reifenberg.coherenceError_le_iff hr).mpr
  intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (δ : ℝ))]
  exact hF.coherent_on_smaller_window hδ hx hr hcr hA hAmax hy₁ hy₂ hl₁ hh₁ hl₂ hh₂

/-- Moving the comparison base by at most 2r and changing its radius by a
factor of two costs at most eight when the window is enlarged tenfold.
The clipped-set margin is derived from the family hypotheses. -/
theorem coherenceError_le_of_nearby (hδ : (δ : ℝ) ≤ 1 / 16)
    {x y : E} {r s A : ℝ} (hx : x ∈ ball (0 : E) 1) (hy : y ∈ ball (0 : E) 1)
    (hr : 0 < r) (hcr : c x ≤ r) (hcs : c y ≤ s)
    (hxy : dist x y ≤ 2 * r) (hslo : r / 2 < s) (hshi : s < 2 * r)
    (hA : 10 ≤ A) (hAmax : 10 * A ≤ (10 : ℝ) ^ 13) :
    Reifenberg.coherenceError (ball 0 1) c L x r A ≤
      8 * Reifenberg.coherenceError (ball 0 1) c L y s (10 * A) := by
  have hs : 0 < s := by linarith
  have hA0 : 0 < A := by linarith
  have hAs : A * r < 2 * (A * s) := by nlinarith
  have hAr := mul_le_mul_of_nonneg_right hA hr.le
  have hdiv : s / (10 * A) < r / A := by
    apply (div_lt_div_iff₀ (by positivity) hA0).mpr
    nlinarith
  have hball : ball x (A * r) ⊆ ball y ((10 * A) * s) := by
    intro z hz
    have hz' : dist z x < A * r := hz
    change dist z y < (10 * A) * s
    nlinarith [dist_triangle z x y]
  let e := Reifenberg.coherenceError (ball 0 1) c L y s (10 * A)
  have he : e ≤ ENNReal.ofReal (4 * (δ : ℝ)) :=
    hF.coherenceError_le (by linarith) hy hs hcs (by linarith) hAmax
  have hefin : e ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  let η := e.toNNReal
  have hηcoe : (η : ℝ≥0∞) = e := ENNReal.coe_toNNReal hefin
  have hη : (η : ℝ) ≤ 1 / 4 := by
    change e.toReal ≤ 1 / 4
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at h
    linarith
  have hlocal := (Reifenberg.coherenceError_le_iff hs).mp (le_refl e)
  have hlocal' : ∀ z₁ ∈ ball y ((10 * A) * s) ∩ ball 0 1,
      ∀ z₂ ∈ ball y ((10 * A) * s) ∩ ball 0 1, ∀ t₁ t₂,
      max (c z₁) (s / (10 * A)) < t₁ → t₁ < min ((10 * A) * s) 2 →
      max (c z₂) (s / (10 * A)) < t₂ → t₂ < min ((10 * A) * s) 2 →
      hausdorffEDist ((L z₁ t₁ : Set E) ∩ ball y ((10 * A) * s))
        ((L z₂ t₂ : Set E) ∩ ball y ((10 * A) * s)) ≤ ENNReal.ofReal ((η : ℝ) * s) := by
    intro z₁ hz₁ z₂ hz₂ t₁ t₂ hl₁ hh₁ hl₂ hh₂
    have h := hlocal z₁ hz₁ z₂ hz₂ t₁ t₂ hl₁ hh₁ hl₂ hh₂
    rwa [← hηcoe, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul η.coe_nonneg] at h
  have hbound : Reifenberg.coherenceError (ball 0 1) c L x r A ≤
      ENNReal.ofReal (8 * (η : ℝ)) := by
    apply (Reifenberg.coherenceError_le_iff hr).mpr
    intro z₁ hz₁ z₂ hz₂ t₁ t₂ hl₁ hh₁ hl₂ hh₂
    have h₁ : z₁ ∈ ball y ((10 * A) * s) ∩ ball 0 1 := ⟨hball hz₁.1, hz₁.2⟩
    have h₂ : z₂ ∈ ball y ((10 * A) * s) ∩ ball 0 1 := ⟨hball hz₂.1, hz₂.2⟩
    have hl₁' : max (c z₁) (s / (10 * A)) < t₁ :=
      (max_le_max_left _ hdiv.le).trans_lt hl₁
    have hl₂' : max (c z₂) (s / (10 * A)) < t₂ :=
      (max_le_max_left _ hdiv.le).trans_lt hl₂
    have hwindow : A * r ≤ (10 * A) * s := by nlinarith
    have hh₁' : t₁ < min ((10 * A) * s) 2 := hh₁.trans_le (min_le_min_right _ hwindow)
    have hh₂' : t₂ < min ((10 * A) * s) 2 := hh₂.trans_le (min_le_min_right _ hwindow)
    have hH := hlocal' z₁ h₁ z₂ h₂ t₁ t₂ hl₁' hh₁' hl₂' hh₂'
    have ht₁ : 0 < t₁ := (div_pos hr hA0).trans ((le_max_right _ _).trans_lt hl₁)
    have ht₂ : 0 < t₂ := (div_pos hr hA0).trans ((le_max_right _ _).trans_lt hl₂)
    let : FiniteDimensional ℝ (L z₁ t₁).direction :=
      (hF.dimension z₁ hz₁.2 t₁ ht₁ ((le_max_left _ _).trans hl₁.le)
        (hh₁.le.trans (min_le_right _ _))).1
    let : FiniteDimensional ℝ (L z₂ t₂).direction :=
      (hF.dimension z₂ hz₂.2 t₂ ht₂ ((le_max_left _ _).trans hl₂.le)
        (hh₂.le.trans (min_le_right _ _))).1
    let a := max (c x) (s / (10 * A))
    let b := min (3 * r / 2) 2
    have hc := hF.cutoff_bounds x hx
    have hlow2 : s / (10 * A) < 2 :=
      ((le_max_right _ _).trans_lt hl₁').trans (hh₁.trans_le (min_le_right _ _))
    have hab : a < b := by
      apply max_lt
      · exact lt_min (by linarith) hc.2
      · apply lt_min _ hlow2
        apply (div_lt_iff₀ (by positivity : 0 < 10 * A)).mpr
        nlinarith
    let t₀ := (a + b) / 2
    have hat : a < t₀ := by dsimp [t₀]; linarith
    have htb : t₀ < b := by dsimp [t₀]; linarith
    have htc : c x < t₀ := (le_max_left _ _).trans_lt hat
    have ht0 : 0 < t₀ := hc.1.trans_lt htc
    have ht2 : t₀ < 2 := htb.trans_le (min_le_right _ _)
    have htr : t₀ < 3 * r / 2 := htb.trans_le (min_le_left _ _)
    have htup : t₀ < (10 * A) * s := by nlinarith
    obtain ⟨v, hv, hvt⟩ := hF.intersects x hx t₀ ht0 htc.le ht2.le
    have hxwin : x ∈ ball y ((10 * A) * s) ∩ ball 0 1 :=
      ⟨hball (mem_ball_self (mul_pos hA0 hr)), hx⟩
    have hvbig : v ∈ ball y ((10 * A) * s) := by
      have hv' : dist v x < t₀ := hvt
      change dist v y < (10 * A) * s
      nlinarith [dist_triangle v x y]
    have hinner (z : E) (hz : z ∈ ball y ((10 * A) * s) ∩ ball 0 1)
        (t : ℝ) (hl : max (c z) (s / (10 * A)) < t)
        (hh : t < min ((10 * A) * s) 2) :
        ((L z t : Set E) ∩ ball x (A * r / 2)).Nonempty := by
      have hcomp := hlocal' x hxwin z hz t₀ t hat (lt_min htup ht2) hl hh
      have hS : (((L x t₀ : Set E) ∩ ball y ((10 * A) * s)) ∩
          ball x (3 * r / 2)).Nonempty :=
        ⟨v, ⟨hv, hvbig⟩, ball_subset_ball htr.le hvt⟩
      obtain ⟨w, hw, hwr⟩ := nonempty_inter_ball_of_hausdorffEDist_le
        (mul_nonneg η.coe_nonneg hs.le) hS hcomp
      refine ⟨w, hw.1, ?_⟩
      have hwr' : dist w x < 3 * r / 2 + (η : ℝ) * s := hwr
      have hηs := mul_le_mul_of_nonneg_right hη hs.le
      change dist w x < A * r / 2
      linarith
    obtain ⟨a₁, ha₁⟩ := hinner z₁ h₁ t₁ hl₁' hh₁'
    obtain ⟨a₂, ha₂⟩ := hinner z₂ h₂ t₂ hl₂' hh₂'
    have hclip := (L z₁ t₁).hausdorffEDist_inter_ball_le_of_subset (L z₂ t₂)
      (mul_pos hA0 hr) (mul_nonneg η.coe_nonneg hs.le) ha₁ ha₂ hball hH
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (η : ℝ))]
    apply hclip.trans (ENNReal.ofReal_le_ofReal ?_)
    have hηs := mul_le_mul_of_nonneg_left hshi.le η.coe_nonneg
    nlinarith
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, hηcoe] using hbound

/-- The corrected scale-dependent comparison for the actual extended family.
The source radius is doubled, its window is enlarged by 1000, and the error
cost is eight. The original hypotheses imply the required local smallness. -/
theorem extended_coherenceError_le
    (hδ : (δ : ℝ) ≤ 1 / 16) {σ : E → ℝ}
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {x : E} {r A : ℝ} (hx : x ∈ ball (0 : E) 1)
    (hr : 0 < r) (hσr : σ x ≤ r) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 10) :
    Reifenberg.coherenceError univ σ (Reifenberg.extendedPlane c L σ) x r A ≤
      8 * Reifenberg.coherenceError (ball 0 1) c L x (2 * r) (1000 * A) := by
  have hcr : c x ≤ 2 * r := by
    have h := hF.cutoff_le_mul_of_admissible_centers hcenter hx
    linarith
  have hbase : 0 < 2 * r := by positivity
  let e := Reifenberg.coherenceError (ball 0 1) c L x (2 * r) (1000 * A)
  have he : e ≤ ENNReal.ofReal (4 * (δ : ℝ)) :=
    hF.coherenceError_le (by linarith) hx hbase hcr (by linarith)
      (by norm_num at hAmax ⊢; linarith)
  have hefin : e ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  let η := e.toNNReal
  have hηcoe : (η : ℝ≥0∞) = e := ENNReal.coe_toNNReal hefin
  have hη : (η : ℝ) ≤ 1 / 4 := by
    change e.toReal ≤ 1 / 4
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at h
    linarith
  have hlocal := (Reifenberg.coherenceError_le_iff hbase).mp (le_refl e)
  have hbound : Reifenberg.coherenceError univ σ (Reifenberg.extendedPlane c L σ) x r A ≤
      ENNReal.ofReal (8 * (η : ℝ)) := by
    apply (Reifenberg.coherenceError_le_iff hr).mpr
    intro z₁ hz₁ z₂ hz₂ t₁ t₂ hl₁ hh₁ hl₂ hh₂
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (η : ℝ))]
    apply hF.extendedPlane_coherent_of_local_bound hη hcenter hx
      (by simp only [dist_self]; positivity) hr hcr hA le_rfl
    · intro y₁ hy₁ y₂ hy₂ s₁ s₂ hs₁ hs₁' hs₂ hs₂'
      have h := hlocal y₁ hy₁ y₂ hy₂ s₁ s₂ hs₁ hs₁' hs₂ hs₂'
      rw [← hηcoe, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul η.coe_nonneg] at h
      exact h
    · exact hz₁.1
    · exact hz₂.1
    · exact (le_max_left _ _).trans hl₁.le
    · exact (le_max_right _ _).trans_lt hl₁
    · exact hh₁.trans_le (min_le_left _ _)
    · exact (le_max_left _ _).trans hl₂.le
    · exact (le_max_right _ _).trans_lt hl₂
    · exact hh₂.trans_le (min_le_left _ _)
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, hηcoe] using hbound

/-- The extended supremum also satisfies the sharper uniform bound from the
original full window, including comparison bases in B₂. -/
theorem extended_coherenceError_le_uniform
    (hδ : (δ : ℝ) ≤ 1 / 4) {σ : E → ℝ}
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {x : E} {r A : ℝ} (hx : x ∈ ball (0 : E) 2)
    (hr : 0 < r) (hσr : σ x ≤ r) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 10) :
    Reifenberg.coherenceError univ σ (Reifenberg.extendedPlane c L σ) x r A ≤
      ENNReal.ofReal (8 * (δ : ℝ)) := by
  apply (Reifenberg.coherenceError_le_iff hr).mpr
  intro z₁ hz₁ z₂ hz₂ t₁ t₂ hl₁ hh₁ hl₂ hh₂
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (δ : ℝ))]
  exact hF.extendedPlane_coherent hδ hcenter hx hr hσr hA hAmax hz₁.1 hz₂.1
    ((le_max_left _ _).trans hl₁.le) ((le_max_right _ _).trans_lt hl₁) hh₁
    ((le_max_left _ _).trans hl₂.le) ((le_max_right _ _).trans_lt hl₂) hh₂

end IsReifenbergSubspaceFamily
