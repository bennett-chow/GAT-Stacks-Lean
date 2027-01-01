/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Coherence

/-!
# Stage coherence from the original stopping-scale error

This is the initial-error transport needed by the strict-reference regularity
route in Chapter6, `p:reifenberg:regularity_target` (book v39). Each queried
plane obtains its own inner point by comparison with a strict reference query.
The clipping step uses those two distinct own-plane witnesses and retains the
normalization by 2t. No graph or ambient finite-dimensionality is assumed.
-/
open Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- At a scale between c(x) and 1000c(x), the finite-chart error is bounded
by the original local stopping error, with its radius normalization retained.
No ambient finite-dimensionality or graph hypothesis is required. -/
theorem coherenceError_toReal_le_of_stopping_scale
    (hδ : (δ : ℝ) ≤ 1 / 16) {x : E} (hx : x ∈ ball (0 : E) 1)
    (hc : 0 < c x) {t : ℝ} (hct : c x ≤ t) (htc : t ≤ 1000 * c x) :
    (Reifenberg.coherenceError (ball 0 1) c L x (2 * t) ((10 : ℝ) ^ 7)).toReal ≤
      2 * (Reifenberg.coherenceError (ball 0 1) c L x (c x)
        ((10 : ℝ) ^ 13)).toReal * c x / t := by
  let R := (10 : ℝ) ^ 13 * c x
  let S := (10 : ℝ) ^ 7 * (2 * t)
  let e := Reifenberg.coherenceError (ball 0 1) c L x (c x) ((10 : ℝ) ^ 13)
  let η := e.toReal
  have ht : 0 < t := hc.trans_le hct
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hSR : S ≤ R := by
    dsimp only [S, R]
    norm_num
    linarith
  have hball : ball x S ⊆ ball x R := ball_subset_ball hSR
  have hquerylow : c x / (10 : ℝ) ^ 13 ≤ (2 * t) / (10 : ℝ) ^ 7 := by
    norm_num
    linarith
  have he : e ≤ ENNReal.ofReal (δ : ℝ) := by
    apply (Reifenberg.coherenceError_le_iff hc).mpr
    intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    rw [← ENNReal.ofReal_mul δ.coe_nonneg]
    exact hF.coherent x hx (c x) hc le_rfl y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
  have hefin : e ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  have hηδ : η ≤ (δ : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [ENNReal.toReal_ofReal δ.coe_nonneg] at h
  have hη : η ≤ 1 / 16 := hηδ.trans hδ
  have hε : 0 ≤ η * c x := mul_nonneg hη0 hc.le
  have hlocal := (Reifenberg.coherenceError_le_iff hc).mp (le_refl e)
  have hnorm : e * ENNReal.ofReal (c x) = ENNReal.ofReal (η * c x) := by
    rw [ENNReal.ofReal_mul hη0, ENNReal.ofReal_toReal hefin]
  let ρ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  have hc2 : c x < 2 := (hF.cutoff_bounds x hx).2
  have hρc : c x < ρ := lt_min (by linarith) (by linarith)
  have hρ2 : ρ < 2 := (min_le_right _ _).trans_lt (by linarith)
  have hρnear : ρ ≤ (101 / 100 : ℝ) * c x := min_le_left _ _
  have hρlow : max (c x) (c x / (10 : ℝ) ^ 13) < ρ := by
    apply max_lt hρc
    norm_num
    linarith
  have hρhigh : ρ < min R 2 := by
    apply lt_min _ hρ2
    dsimp only [R]
    norm_num
    linarith
  have hxwin : x ∈ ball x R ∩ ball (0 : E) 1 := ⟨mem_ball_self hR, hx⟩
  obtain ⟨q, hq, hqρ⟩ := hF.intersects x hx ρ (hc.trans hρc) hρc.le hρ2.le
  have hqR : q ∈ ball x R :=
    ball_subset_ball ((hρhigh.trans_le (min_le_left _ _)).le) hqρ
  have hqnear : q ∈ ball x ((101 / 100 : ℝ) * c x) := ball_subset_ball hρnear hqρ
  have hanchor : ((((L x ρ : AffineSubspace ℝ E) : Set E) ∩ ball x R) ∩
      ball x ((101 / 100 : ℝ) * c x)).Nonempty := ⟨q, ⟨hq, hqR⟩, hqnear⟩
  have hinner (y : E) (hy : y ∈ ball x R ∩ ball (0 : E) 1)
      (s : ℝ) (hl : max (c y) (c x / (10 : ℝ) ^ 13) < s)
      (hh : s < min R 2) : ((L y s : Set E) ∩ ball x (S / 2)).Nonempty := by
    have hcomp := hlocal x hxwin y hy ρ s hρlow hρhigh hl hh
    rw [hnorm] at hcomp
    obtain ⟨a, ha, hanear⟩ := nonempty_inter_ball_of_hausdorffEDist_le hε hanchor hcomp
    have ha2 : dist a x < 2 * c x := by
      have h := mem_ball.mp hanear
      nlinarith [mul_le_mul_of_nonneg_right hη hc.le]
    refine ⟨a, ha.1, ?_⟩
    change dist a x < S / 2
    dsimp only [S]
    norm_num
    linarith
  have hbound : Reifenberg.coherenceError (ball 0 1) c L x (2 * t) ((10 : ℝ) ^ 7) ≤
      ENNReal.ofReal (2 * η * c x / t) := by
    apply (Reifenberg.coherenceError_le_iff (by positivity : 0 < 2 * t)).mpr
    intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    have hy₁' : y₁ ∈ ball x R ∩ ball (0 : E) 1 := ⟨hball hy₁.1, hy₁.2⟩
    have hy₂' : y₂ ∈ ball x R ∩ ball (0 : E) 1 := ⟨hball hy₂.1, hy₂.2⟩
    have hl₁' : max (c y₁) (c x / (10 : ℝ) ^ 13) < s₁ :=
      (max_le_max_left _ hquerylow).trans_lt hl₁
    have hl₂' : max (c y₂) (c x / (10 : ℝ) ^ 13) < s₂ :=
      (max_le_max_left _ hquerylow).trans_lt hl₂
    have hh₁' : s₁ < min R 2 := hh₁.trans_le (min_le_min_right _ hSR)
    have hh₂' : s₂ < min R 2 := hh₂.trans_le (min_le_min_right _ hSR)
    have hs₁ : 0 < s₁ :=
      (div_pos hc (by norm_num : (0 : ℝ) < 10 ^ 13)).trans
        ((le_max_right _ _).trans_lt hl₁')
    have hs₂ : 0 < s₂ :=
      (div_pos hc (by norm_num : (0 : ℝ) < 10 ^ 13)).trans
        ((le_max_right _ _).trans_lt hl₂')
    let : FiniteDimensional ℝ (L y₁ s₁).direction :=
      (hF.dimension y₁ hy₁.2 s₁ hs₁ ((le_max_left _ _).trans hl₁'.le)
        (hh₁'.le.trans (min_le_right _ _))).1
    let : FiniteDimensional ℝ (L y₂ s₂).direction :=
      (hF.dimension y₂ hy₂.2 s₂ hs₂ ((le_max_left _ _).trans hl₂'.le)
        (hh₂'.le.trans (min_le_right _ _))).1
    obtain ⟨a₁, ha₁⟩ := hinner y₁ hy₁' s₁ hl₁' hh₁'
    obtain ⟨a₂, ha₂⟩ := hinner y₂ hy₂' s₂ hl₂' hh₂'
    have hH := hlocal y₁ hy₁' y₂ hy₂' s₁ s₂ hl₁' hh₁' hl₂' hh₂'
    rw [hnorm] at hH
    have hclip := (L y₁ s₁).hausdorffEDist_inter_ball_le_of_subset (L y₂ s₂)
      hS hε ha₁ ha₂ hball hH
    calc
      _ ≤ ENNReal.ofReal (4 * (η * c x)) := hclip
      _ = ENNReal.ofReal ((2 * η * c x / t) * (2 * t)) := by
        congr 1
        field_simp [ht.ne']
        ring
      _ = ENNReal.ofReal (2 * η * c x / t) * ENNReal.ofReal (2 * t) :=
        ENNReal.ofReal_mul (by positivity)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ 2 * η * c x / t) hbound

end IsReifenbergSubspaceFamily
