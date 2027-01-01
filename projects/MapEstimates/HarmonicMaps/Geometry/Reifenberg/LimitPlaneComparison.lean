/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitApproximation
import HarmonicMaps.Geometry.Reifenberg.LimitLowerMass
import HarmonicMaps.Geometry.Reifenberg.Coherence
import HarmonicMaps.Geometry.Reifenberg.CutoffTruncation
import HarmonicMaps.Geometry.AffinePlaneReifenbergComparison

import HarmonicMaps.Geometry.Reifenberg.LimitMaximality

/-!
# Actual-carrier spatial fit and local-to-large plane clipping

Source: working v89, Chapter6, `l:reifenberg:actual_carrier_clipped_comparison`.
The actual spherical measure is restricted to the
same range and fixed interior window throughout. No upper mass, finite measure,
harmonic fit, or Dini conclusion is assumed or asserted. The existing frame
comparison and affine clipping transport supply the entire comparison engine.
The 64s sampling theorem is reused; only the actual fit/comparison ball is
reduced to 32s, which still strictly exceeds the returned cutoff bound 21s.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The actual range supplies the sampling point, bilateral approximation and
all lower masses. Only the combined extended spatial fit is left as an analytic
input. Constants precede the construction, query and error. The two assigned
query planes retain genuine inner anchors in the final clipping ball. -/
theorem exists_constants_actual_limit_clipped_plane_comparison_with_sampling_window (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L),
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (b₀ b : ℝ), b₀ ≤ 13 / 16 → b ≤ 15 / 16 →
      b₀ + 67 / 1000 ≤ b →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) b₀ → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      y ∈ ball x (A * r) → max (c y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ range (D.limitMap hF),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) b ∧ c p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) b ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (range (D.limitMap hF) ∩ ball (0 : E) b))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (C * e * (A * r)) := by
  classical
  obtain ⟨δ₀, ε₀, C₀, hδ₀, hε₀, hC₀, hcompare⟩ :=
    AffineSubspace.exists_constants_hausdorffEDist_inter_ball_le_of_lintegral_reifenberg
      (E := E) k
  refine ⟨δ₀, ε₀, 288 * C₀, hδ₀, hε₀, by positivity, ?_⟩
  intro c M₁ M₂ D δ L hF
  dsimp only
  intro hreg hα b₀ b hb₀ hb hmargin x y r s A hx hr hcr hA hAmax hAr hy hl hh
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from bot_le)).trans hreg
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    have hs : (δ : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast Reifenberg.le_of_graphBound_mul_le hsmall
    exact hs.trans (by norm_num)
  have hA0 : 0 < A := by linarith only [hA]
  have hR : 0 < A * r := mul_pos hA0 hr
  have hs : 0 < s := (div_pos hr hA0).trans ((le_max_right _ _).trans_lt hl)
  have hsr : s < A * r := hh.trans_le (min_le_left _ _)
  have hs2 : s < 2 := hh.trans_le (min_le_right _ _)
  have hsmax : s ≤ 1 / 1000 := hsr.le.trans hAr
  have hb1 : b ≤ 1 := hb.trans (by norm_num)
  have hx1 : x ∈ ball (0 : E) 1 :=
    ball_subset_ball (hb₀.trans (by norm_num)) hx
  have hxy : dist y x < A * r := hy
  have hy1 : y ∈ ball (0 : E) 1 := by
    have hx0 : dist x 0 < b₀ := hx
    have ht := dist_triangle y x 0
    change dist y 0 < 1
    linarith only [hx0, hxy, ht, hAr, hb₀]
  have hsampling : dist y 0 + 66 * s ≤ b := by
    have hx0 : dist x 0 < b₀ := hx
    have ht := dist_triangle y x 0
    linarith only [hx0, hxy, ht, hAr, hsr, hmargin]
  have hcy : c y ≤ s := (le_max_left _ _).trans hl.le
  obtain ⟨p, hp, hpy, hp34, hcp, _hS64, hS264, hwindow64⟩ :=
    D.exists_range_limitMap_sampling_center_in_ball hF hsmall hy1 hs hsmax hcy
      hb1 hsampling
  have hS : 0 < 32 * s := by positivity
  have hS2 : 32 * s < 2 := by linarith only [hS264, hs]
  have hwindow : ball p (32 * s) ⊆ ball (0 : E) b :=
    (ball_subset_ball (by linarith only [hs] : 32 * s ≤ 64 * s)).trans hwindow64
  have hp1 : p ∈ ball (0 : E) 1 := ball_subset_ball hb1 hp34
  have hcpS : c p < 32 * s := by linarith only [hcp, hs]
  have hr2 : r ≤ 2 := by nlinarith only [hA, hAr, hr]
  have hPdim := (hF.dimension x hx1 r hr hcr hr2).2
  have hQdim := (hF.dimension y hy1 s hs hcy hs2.le).2
  have hLdim := (hF.dimension p hp1 (32 * s) hS hcpS.le hS2.le).2
  obtain ⟨a, haP, ha⟩ := hF.intersects x hx1 r hr hcr hr2
  obtain ⟨bQ, hbQ, hbDist⟩ := hF.query_plane_intersects_inner_ball
    hx1 hr hcr hA0 hAmax ⟨hy, hy1⟩ hl hh
  have haR : a ∈ ball x (A * r / 2) := by
    have har : dist a x < r := ha
    change dist a x < A * r / 2
    nlinarith only [har, hA, hr]
  have hbR : bQ ∈ ball x (A * r / 2) := by
    have hbr : dist bQ x < (3 / 2 + (δ : ℝ)) * r := hbDist
    have hδr := mul_le_mul_of_nonneg_right hδ hr.le
    have hAr' := mul_le_mul_of_nonneg_right hA hr.le
    change dist bQ x < A * r / 2
    nlinarith only [hbr, hδr, hAr', hr]
  let μ : Measure E := (Measure.sphericalHausdorffMeasure k : Measure E).restrict
    (range (D.limitMap hF) ∩ ball (0 : E) b)
  have hlower : ∀ z ∈ range (D.limitMap hF) ∩ ball p (32 * s), ∀ t : ℝ,
      0 < t → ball z t ⊆ ball p (32 * s) →
      ENNReal.ofReal ((1 / 200 : ℝ) ^ k * t ^ k) ≤ μ (ball z t) := by
    intro z hz t ht hball
    have hz1 : z ∈ ball (0 : E) 1 :=
      ball_subset_ball hb1 (hwindow hz.2)
    have htS : t ≤ 32 * s := by
      have hd := diam_mono hball isBounded_ball
      rw [diam_ball_eq z ht.le, diam_ball_eq p hS.le] at hd
      linarith only [hd]
    have ht2 : t ≤ 2 := htS.trans hS2.le
    have hm := D.pow_le_sphericalHausdorffMeasure_limitMap_inter_ball_of_stopping_budget
      hF hz1 hz.1 ht ht2 hreg
    have hrestricted : μ (ball z t) =
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (range (D.limitMap hF) ∩ ball z t) := by
      dsimp only [μ]
      rw [Measure.restrict_apply measurableSet_ball]
      congr 1
      ext w
      constructor
      · rintro ⟨hwt, hwr, _⟩
        exact ⟨hwr, hwt⟩
      · rintro ⟨hwr, hwt⟩
        exact ⟨hwt, hwr, hwindow (hball hwt)⟩
    rw [hrestricted]
    have heq : (1 / 200 : ℝ) ^ k * t ^ k = (t / 200) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    rw [heq, ENNReal.ofReal_pow (by positivity : 0 ≤ t / 200)]
    exact hm
  have hbilateral := D.hausdorffEDist_range_limitMap_inter_ball_le
    hF hsmall ⟨hp, hp1⟩ hcpS hS2
  have hbilateral' : hausdorffEDist
      (range (D.limitMap hF) ∩ ball p (32 * s))
      ((L p (32 * s) : Set E) ∩ ball p (32 * s)) ≤
      ENNReal.ofReal (δ₀ * (32 * s)) :=
    hbilateral.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hα hS.le))
  refine ⟨p, hp, hpy, hp34, hcp, hwindow, ?_⟩
  intro e he heε hfit
  have hP : Nonempty (L x r) := ⟨⟨a, haP⟩⟩
  have hQ : Nonempty (L y s) := ⟨⟨bQ, hbQ⟩⟩
  obtain ⟨hPinner, hQinner, hlocal⟩ := hcompare μ (range (D.limitMap hF))
    (L p (32 * s)) (L x r) (L y s) hLdim hP hQ hPdim hQdim
    p (32 * s) ((1 / 200 : ℝ) ^ k) e hS (by positivity) he heε
    hp hbilateral' hlower hfit
  obtain ⟨a₀, ha₀⟩ := hPinner
  obtain ⟨b₀, hb₀⟩ := hQinner
  have htransport := (L x r).hausdorffEDist_inter_ball_le_of_hausdorffEDist_inter_ball_le
    (L y s) hR hS (mul_nonneg (mul_nonneg hC₀.le he) hS.le)
    ha₀ hb₀ ⟨haP, haR⟩ ⟨hbQ, hbR⟩ hlocal
  have hxp : dist x p < A * r + 2 * s := by
    have ht := dist_triangle x y p
    rw [dist_comm x y, dist_comm y p] at ht
    linarith only [ht, hxy, hpy]
  have hsize : 32 * s + A * r + dist x p ≤ 36 * (A * r) := by
    linarith only [hxp, hsr]
  have heq : 8 * (1 + (A * r + dist x p) / (32 * s)) * (C₀ * e * (32 * s)) =
      8 * (C₀ * e) * (32 * s + A * r + dist x p) := by
    field_simp [hs.ne']
    ring
  apply htransport.trans
  apply ENNReal.ofReal_le_ofReal
  rw [heq]
  calc
    _ ≤ 8 * (C₀ * e) * (36 * (A * r)) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = (288 * C₀) * e * (A * r) := by ring

/-- The original interior base/support windows are exact restrictions of the
shared boundary-margin comparison. -/
theorem exists_constants_actual_limit_clipped_plane_comparison_interior (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L),
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000 → (δ : ℝ) ≤ 1 / 4 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) (9 / 16) → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      y ∈ ball x (A * r) → max (c y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ range (D.limitMap hF),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) (3 / 4) ∧ c p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) (3 / 4) ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (range (D.limitMap hF) ∩ ball (0 : E) (3 / 4)))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (C * e * (A * r)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcompare⟩ :=
    exists_constants_actual_limit_clipped_plane_comparison_with_sampling_window (E := E) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro c M₁ M₂ D δ L hF
  dsimp only
  intro hreg _hδ hα
  exact hcompare D hF hreg hα (9 / 16) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num)

/-- The canonical truncation has exactly the old finite image at N+1. The
comparison and its spatial-fit measure therefore use that same finite image,
not the original limit or an independently rebuilt floored construction. -/
theorem exists_constants_canonical_prefix_clipped_plane_comparison_with_sampling_window (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L)
        (P : AffineSubspace ℝ E),
      (∀ t : ℝ, 1 ≤ t → t < 2 → L 0 t = P) →
      ∀ (N : ℕ), 0 < N →
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      B₂ * δ ≤ 1 / 100000 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (b₀ b : ℝ), b₀ ≤ 13 / 16 → b ≤ 15 / 16 →
      b₀ + 67 / 1000 ≤ b →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) b₀ → 0 < r → cN x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      y ∈ ball x (A * r) → max (cN y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ D.finiteImage hF (N + 1),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) b ∧ cN p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) b ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (D.finiteImage hF (N + 1) ∩ ball (0 : E) b))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (C * e * (A * r)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcompare⟩ :=
    exists_constants_actual_limit_clipped_plane_comparison_with_sampling_window (E := E) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro c M₁ M₂ D δ L hF P hcoarse N hN
  dsimp only
  intro hreg hα b₀ b hb₀ hb hmargin x y r s A hx hr hcr hA hAmax hAr hy hl hh
  have hFN := hF.max_stage_cutoff N hN
  have hfloor : 2 * (1 / 1000 : ℝ) ^ N < 2 :=
    (le_max_right (c 0) _).trans_lt
      (hFN.cutoff_bounds 0 (mem_ball_self (by norm_num))).2
  have hseed := hF.seed_eq_max_cutoff_of_constant_coarse
    (by positivity : 0 ≤ 2 * (1 / 1000 : ℝ) ^ N) hfloor P hcoarse
  have hident := D.range_limitMap_truncate_eq_finiteImage hF N hN hseed
  have hout := hcompare (D.truncate N) hFN hreg hα b₀ b hb₀ hb hmargin
    x y r s A hx hr hcr hA hAmax hAr hy hl hh
  rw [hident] at hout
  exact hout

/-- The original prefix comparison retains its literal restricted measure
and follows from the shared windowed construction. -/
theorem exists_constants_canonical_prefix_clipped_plane_comparison_interior (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L)
        (P : AffineSubspace ℝ E),
      (∀ t : ℝ, 1 ≤ t → t < 2 → L 0 t = P) →
      ∀ (N : ℕ), 0 < N →
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      B₂ * δ ≤ 1 / 100000 → (δ : ℝ) ≤ 1 / 4 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) (9 / 16) → 0 < r → cN x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      y ∈ ball x (A * r) → max (cN y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ D.finiteImage hF (N + 1),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) (3 / 4) ∧ cN p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) (3 / 4) ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (D.finiteImage hF (N + 1) ∩ ball (0 : E) (3 / 4)))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (C * e * (A * r)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcompare⟩ :=
    exists_constants_canonical_prefix_clipped_plane_comparison_with_sampling_window (E := E) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro c M₁ M₂ D δ L hF P hcoarse N hN
  dsimp only
  intro hreg _hδ hα
  exact hcompare D hF P hcoarse N hN hreg hα (9 / 16) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num)

end Reifenberg.CutoffData
end

noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Original half-ball contract, restricted from the enlarged interior window. -/
theorem exists_constants_actual_limit_clipped_plane_comparison (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L),
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000 → (δ : ℝ) ≤ 1 / 4 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) (1 / 2) → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      y ∈ ball x (A * r) → max (c y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ range (D.limitMap hF),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) (3 / 4) ∧ c p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) (3 / 4) ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (range (D.limitMap hF) ∩ ball (0 : E) (3 / 4)))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (C * e * (A * r)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_actual_limit_clipped_plane_comparison_interior (E := E) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro c M₁ M₂ D δ L hF
  dsimp only
  intro hreg hδ hα x y r s A hx hr hcr hA hAmax hAr hy hl hh
  exact h D hF hreg hδ hα x y r s A
    (ball_subset_ball (by norm_num) hx) hr hcr hA hAmax hAr hy hl hh

end Reifenberg.CutoffData
end

noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Original half-ball contract, restricted from the enlarged interior window. -/
theorem exists_constants_canonical_prefix_clipped_plane_comparison (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L)
        (P : AffineSubspace ℝ E),
      (∀ t : ℝ, 1 ≤ t → t < 2 → L 0 t = P) →
      ∀ (N : ℕ), 0 < N →
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      B₂ * δ ≤ 1 / 100000 → (δ : ℝ) ≤ 1 / 4 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) (1 / 2) → 0 < r → cN x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      y ∈ ball x (A * r) → max (cN y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ D.finiteImage hF (N + 1),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) (3 / 4) ∧ cN p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) (3 / 4) ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (D.finiteImage hF (N + 1) ∩ ball (0 : E) (3 / 4)))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (C * e * (A * r)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_canonical_prefix_clipped_plane_comparison_interior (E := E) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro c M₁ M₂ D δ L hF P hcoarse N hN
  dsimp only
  intro hreg hδ hα x y r s A hx hr hcr hA hAmax hAr hy hl hh
  exact h D hF P hcoarse N hN hreg hδ hα x y r s A
    (ball_subset_ball (by norm_num) hx) hr hcr hA hAmax hAr hy hl hh

end Reifenberg.CutoffData
end

/-!
## Actual comparison on a smaller restricted carrier

The existing actual geometric comparison is reused;
only the carrier restriction on its same sampling ball is changed.
-/

noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Comparison on the actual range restricted to any ball with the sampling margin.
The constants are chosen before the restriction radius and the query. -/
theorem exists_constants_actual_limit_clipped_plane_comparison_outer (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L),
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (b : ℝ), b ≤ 15 / 16 →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) (13 / 16) → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      dist x 0 + 35 * A * r ≤ b →
      y ∈ ball x (A * r) → max (c y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ range (D.limitMap hF),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) b ∧ c p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) b ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (range (D.limitMap hF) ∩ ball (0 : E) b))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤
              ENNReal.ofReal (C * e * (A * r)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcompare⟩ :=
    exists_constants_actual_limit_clipped_plane_comparison_with_sampling_window (E := E) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro c M₁ M₂ D δ L hF
  dsimp only
  intro hreg hα b hb x y r s A hx hr hcr hA hAmax hAr hmargin hy hl hh
  obtain ⟨p, hp, hpy, _hp34, hcp, _hwindow34, hresult⟩ :=
    hcompare D hF hreg hα (13 / 16) (15 / 16)
      (by norm_num) (by norm_num) (by norm_num) x y r s A hx hr hcr hA hAmax hAr hy hl hh
  have hApos : 0 < A := by linarith only [hA]
  have hs : 0 < s := (div_pos hr hApos).trans ((le_max_right _ _).trans_lt hl)
  have hsr : s < A * r := hh.trans_le (min_le_left _ _)
  have hxy : dist y x < A * r := hy
  have hwindow : ball p (32 * s) ⊆ ball (0 : E) b := by
    intro z hz
    have hzp : dist z p < 32 * s := hz
    have ht₁ := dist_triangle z p y
    have ht₂ := dist_triangle z y x
    have ht₃ := dist_triangle z x 0
    change dist z 0 < b
    linarith only [hzp, hpy, hxy, hsr, hmargin, ht₁, ht₂, ht₃]
  have hpb : p ∈ ball (0 : E) b := hwindow (mem_ball_self (by positivity))
  have hwindow34 : ball p (32 * s) ⊆ ball (0 : E) (15 / 16) :=
    hwindow.trans (ball_subset_ball hb)
  have hmeasures :
      ((Measure.sphericalHausdorffMeasure k : Measure E).restrict
        (range (D.limitMap hF) ∩ ball (0 : E) (15 / 16))).restrict (ball p (32 * s)) =
      ((Measure.sphericalHausdorffMeasure k : Measure E).restrict
        (range (D.limitMap hF) ∩ ball (0 : E) b)).restrict (ball p (32 * s)) := by
    rw [Measure.restrict_restrict measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball]
    congr 1
    ext z
    constructor
    · rintro ⟨hz, hzK, _hz34⟩
      exact ⟨hz, hzK, hwindow hz⟩
    · rintro ⟨hz, hzK, _hzb⟩
      exact ⟨hz, hzK, hwindow34 hz⟩
  refine ⟨p, hp, hpy, hpb, hcp, hwindow, ?_⟩
  intro e he heε hfit
  apply hresult e he heε
  rw [hmeasures]
  exact hfit

/-- The original actual restriction window, with its exact public type. -/
theorem exists_constants_actual_limit_clipped_plane_comparison_restrict_ball (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L),
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (b : ℝ), b ≤ 3 / 4 →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) (9 / 16) → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      dist x 0 + 35 * A * r ≤ b →
      y ∈ ball x (A * r) → max (c y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ range (D.limitMap hF),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) b ∧ c p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) b ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (range (D.limitMap hF) ∩ ball (0 : E) b))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤
              ENNReal.ofReal (C * e * (A * r)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcompare⟩ :=
    exists_constants_actual_limit_clipped_plane_comparison_outer (E := E) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro c M₁ M₂ D δ L hF
  dsimp only
  intro hreg hα b hb x y r s A hx hr hcr hA hAmax hAr hmargin hy hl hh
  exact hcompare D hF hreg hα b (hb.trans (by norm_num)) x y r s A
    (ball_subset_ball (by norm_num) hx) hr hcr hA hAmax hAr hmargin hy hl hh

/-- The original quarter-base, half-carrier contract is a restriction specialization. -/
theorem exists_constants_actual_limit_clipped_plane_comparison_quarter (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
        {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
        (hF : IsReifenbergSubspaceFamily k δ c L),
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000 →
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ δ₀ →
      ∀ (x y : E) (r s A : ℝ),
      x ∈ ball (0 : E) (1 / 4) → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r ≤ 1 / 1000 →
      y ∈ ball x (A * r) → max (c y) (r / A) < s → s < min (A * r) 2 →
      ∃ p ∈ range (D.limitMap hF),
        dist p y < 2 * s ∧ p ∈ ball (0 : E) (1 / 2) ∧ c p < 21 * s ∧
        ball p (32 * s) ⊆ ball (0 : E) (1 / 2) ∧
        ∀ e : ℝ, 0 ≤ e → e ≤ ε₀ →
          (∫⁻ z in ball p (32 * s), ENNReal.ofReal
            (infDist z (L x r : Set E) ^ 2 + infDist z (L y s : Set E) ^ 2)
            ∂((Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (range (D.limitMap hF) ∩ ball (0 : E) (1 / 2)))) ≤
                ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) →
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y s : Set E) ∩ ball x (A * r)) ≤
              ENNReal.ofReal (C * e * (A * r)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcompare⟩ :=
    exists_constants_actual_limit_clipped_plane_comparison_restrict_ball (E := E) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro c M₁ M₂ D δ L hF
  dsimp only
  intro hreg hα x y r s A hx hr hcr hA hAmax hAr hy hl hh
  have hx0 : dist x 0 < (1 / 4 : ℝ) := hx
  have hmargin : dist x 0 + 35 * A * r ≤ (1 / 2 : ℝ) := by
    linarith only [hx0, hAr]
  exact hcompare D hF hreg hα (1 / 2) (by norm_num) x y r s A
    (ball_subset_ball (by norm_num) hx) hr hcr hA hAmax hAr hmargin hy hl hh

end Reifenberg.CutoffData
end
