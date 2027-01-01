/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.StoppingInitialGraph
import HarmonicMaps.Geometry.Reifenberg.StoppingTransitionStep
import HarmonicMaps.Geometry.Reifenberg.LimitStopping

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantitative graphs at positive stopping scales

The actual limit range has a local normal graph over the strict reference
query on radius c(x)/100. One initial finite chart and two actual partial
transitions preserve full inclusion and exact ambient clipping. Exact stopping
then identifies the limit, and canonical coordinates at its center derive the
sharp local-error offset. One graph carries the summed scaled C² bound.

Source: Chow--Jiang--Naber, Chapter 6, corrected working revision
2026-10-24-v41, `p:reifenberg:positive_cutoff_graph`. This replaces the false
full-radius and endpoint-plane clause; the annular interfaces remain separate.
The explicit regularity budget implies the earlier finite-graph budget.
-/
open Set Metric EuclideanGeometry Filter
open scoped NNReal ENNReal ContDiff Topology
noncomputable section

namespace Reifenberg.CutoffData

theorem graphBound_le_two_stopping_steps (M₁ M₂ : ℝ≥0) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    graphBound M₁ M₂ ≤ B₂ := by
  let O : ℝ≥0 := 2000 * M₁ + 4000000 * M₂
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  have hOM : (O : ℝ) ≤ M := by
    simp only [O, M, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    nlinarith only [M₁.coe_nonneg, M₂.coe_nonneg]
  have hF (B : ℝ≥0) : 8 * (B : ℝ) + 100 + 288 * (M : ℝ) ≤ F B := by
    simp only [F, k₀, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
    nlinarith only [mul_nonneg M.coe_nonneg B.coe_nonneg]
  have hB₂ : 64 * (B₀ : ℝ) + 900 + 2592 * (M : ℝ) ≤ B₂ := by
    have h₀ := hF B₀
    have h₁ := hF B₁
    change 8 * (B₀ : ℝ) + 100 + 288 * (M : ℝ) ≤ B₁ at h₀
    change 8 * (B₁ : ℝ) + 100 + 288 * (M : ℝ) ≤ B₂ at h₁
    linarith only [h₀, h₁]
  have hB₀ : (B₀ : ℝ) = 517024 / 125 + (3072 / 125 : ℝ) * O := by
    simp only [B₀, localGraphBound, O, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
    ring
  have hA : (graphBound M₁ M₂ : ℝ) = 257280 + 3072 * (O : ℝ) := by
    simp only [graphBound, O, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_ofNat, NNReal.coe_one]
    ring
  dsimp only
  apply NNReal.coe_le_coe.mp
  change (graphBound M₁ M₂ : ℝ) ≤ B₂
  rw [hB₀] at hB₂
  rw [hA]
  nlinarith only [hB₂, hOM, O.coe_nonneg]


private theorem exists_last_admissible_stopping_stage {h : ℝ}
    (hh : 0 < h) (hh2 : h < 2) :
    ∃ n : ℕ, h ≤ 2 * (1 / 1000 : ℝ) ^ n ∧
      2 * (1 / 1000 : ℝ) ^ n < 1000 * h := by
  classical
  have htend : Tendsto (fun n : ℕ => 2 * (1 / 1000 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) < 1)).const_mul 2
  have hex : ∃ m : ℕ, 2 * (1 / 1000 : ℝ) ^ m < h :=
    ((tendsto_order.1 htend).2 h hh).exists
  have hm0 : Nat.find hex ≠ 0 := by
    intro hm
    have hbelow := Nat.find_spec hex
    rw [hm, pow_zero, mul_one] at hbelow
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hnlt : n < Nat.find hex := by omega
  have hprev : h ≤ 2 * (1 / 1000 : ℝ) ^ n :=
    le_of_not_gt (Nat.find_min hex hnlt)
  have hbelow := Nat.find_spec hex
  rw [hn, pow_succ] at hbelow
  exact ⟨n, hprev, by nlinarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

omit [FiniteDimensional ℝ E] in
private theorem regularity_reference_nonempty {x : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x) :
    Nonempty (L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))) := by
  have hc2 := (hF.cutoff_bounds x hx).2
  have hlo : c x < min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2) :=
    lt_min (by linarith) (by linarith)
  have hhi : min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2) < 2 :=
    (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨z, hz, _⟩ := hF.intersects x hx _ (hc.trans hlo) hlo.le hhi.le
  exact ⟨⟨z, hz⟩⟩

/-- At positive stopping scale, the actual limit range has a quantitative
normal graph on the reduced ball, over the strict reference query. The
coefficient depends only on the cutoff budgets. The explicit two-transition
smallness hypothesis also implies the original finite-graph budget; the
original local coherence error is retained. -/
theorem range_limitMap_exists_graph_at_positive_cutoff
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hxrange : x ∈ range (d.limitMap hF)) (hc : 0 < c x) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂ * δ ≤ 1 / 100000 →
      let Q := L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))
      letI : NormedSpace ℝ Q.direction := Q.direction.normedSpace
      letI : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
      letI : Nonempty Q := regularity_reference_nonempty hF hx hc
      let q := orthogonalProjection Q x
      let r := c x / 100
      let e := (coherenceError (ball 0 1) c L x (c x) ((10 : ℝ) ^ 13)).toReal
      let Creg : ℝ≥0 := 200 * B₂
      ∃ g : Q.direction → Q.directionᗮ, ContDiffOn ℝ 2 g (ball 0 r) ∧
        (fun y : Q.direction => (q : E) + (y : E) + (g y : E)) '' ball 0 r ⊆
          range (d.limitMap hF) ∧
        range (d.limitMap hF) ∩ ball x r =
          (fun y : Q.direction => (q : E) + (y : E) + (g y : E)) ''
            ball 0 r ∩ ball x r ∧
        dist (q : E) x ≤ (Creg : ℝ) * e * r ∧
        ∀ y ∈ ball (0 : Q.direction) r,
          ‖g y‖ + r * ‖fderiv ℝ g y‖ + r ^ 2 * ‖fderiv ℝ (fderiv ℝ g) y‖ ≤
            (Creg : ℝ) * e * r := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  dsimp only
  intro hreg
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from bot_le)).trans hreg
  let h := c x
  let Q := L x (min ((101 / 100 : ℝ) * h) ((h + 2) / 2))
  let : NormedSpace ℝ Q.direction := Q.direction.normedSpace
  let : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
  let : Nonempty Q := regularity_reference_nonempty hF hx hc
  let q := orthogonalProjection Q x
  let r := h / 100
  let e₀ := coherenceError (ball 0 1) c L x h ((10 : ℝ) ^ 13)
  let e := e₀.toReal
  let Creg : ℝ≥0 := 200 * B₂
  have hh : 0 < h := hc
  have hr : 0 < r := by dsimp [r]; positivity
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have he₀ : e₀ ≤ ENNReal.ofReal (δ : ℝ) := by
    apply (coherenceError_le_iff hh).mpr
    intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    rw [← ENNReal.ofReal_mul δ.coe_nonneg]
    exact hF.coherent x hx h hh le_rfl y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
  have heδ : e ≤ (δ : ℝ) := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he₀
    rwa [ENNReal.toReal_ofReal δ.coe_nonneg] at ht
  have hgrow (B : ℝ≥0) : B ≤ F B := by
    apply NNReal.coe_le_coe.mp
    simp only [F, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    nlinarith only [mul_nonneg M.coe_nonneg B.coe_nonneg, k₀.coe_nonneg, B.coe_nonneg]
  have hB₁₂ : (B₁ : ℝ) ≤ B₂ := by exact_mod_cast hgrow B₁
  have hB₂δ : (B₂ : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hreg
  have hB₂e : (B₂ : ℝ) * e ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_left heδ B₂.coe_nonneg).trans hB₂δ
  have hB₁e : (B₁ : ℝ) * e ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right hB₁₂ he0).trans hB₂e
  obtain ⟨n, hct, htc⟩ :=
    exists_last_admissible_stopping_stage hh (hF.cutoff_bounds x hx).2
  have hfirstlo : h / 1000 ≤ 2 * (1 / 1000 : ℝ) ^ n := by linarith
  have hchildlo : h / 1000 ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    nlinarith
  have hchildhi : 2 * (1 / 1000 : ℝ) ^ (n + 1) ≤ 1000 * h := by
    rw [pow_succ]
    nlinarith
  have hterminal : 2 * (1 / 1000 : ℝ) ^ (n + 2) < h / 1000 := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, pow_succ]
    nlinarith
  have hstagesmall : 2 * (1 / 1000 : ℝ) ^ (n + 2) ≤ c x / 4 := by
    change _ ≤ h / 4
    linarith
  obtain ⟨horigin, u₀, hu₀, hinc₀, hclip₀, hbounds₀⟩ :=
    d.finiteImage_exists_graph_at_stopping_reference hF hsmall n hx hxrange hc hct htc
  have hbounds₀' (y : Q.direction) (hy : y ∈ ball (0 : Q.direction) (h / 4)) :
      ‖u₀ y‖ ≤ (B₀ : ℝ) * e * h ∧ ‖fderiv ℝ u₀ y‖ ≤ (B₀ : ℝ) * e ∧
        h * ‖fderiv ℝ (fderiv ℝ u₀) y‖ ≤ (B₀ : ℝ) * e := by
    have hb : ‖u₀ y‖ ≤ (B₀ : ℝ) * e * h ∧
        ‖fderiv ℝ u₀ y‖ ≤ (B₀ : ℝ) * e ∧
        ‖fderiv ℝ (fderiv ℝ u₀) y‖ ≤ (B₀ : ℝ) * e / h := by
      simpa only [B₀, e, e₀, h, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal] using
        hbounds₀ y hy
    refine ⟨hb.1, hb.2.1, ?_⟩
    have hs := (le_div_iff₀ hh).mp hb.2.2
    nlinarith
  obtain ⟨u₁, hu₁, hinc₁, hclip₁, hbounds₁⟩ :=
    d.exists_finiteImage_succ_graph_on_stopping_disk hF hsmall n hx hc hfirstlo htc.le
      (α := h / 4) (by linarith) le_rfl B₀ hB₁e horigin u₀ hu₀ hbounds₀' hinc₀ hclip₀
  have hhalf₁ : h / 4 / 2 = h / 8 := by ring
  simp only [hhalf₁] at hu₁ hinc₁ hclip₁ hbounds₁
  obtain ⟨g, hg, hincg, hclipg, hboundsg⟩ :=
    d.exists_finiteImage_succ_graph_on_stopping_disk hF hsmall (n + 1) hx hc hchildlo hchildhi
      (α := h / 8) le_rfl (by linarith) B₁ hB₂e horigin u₁ hu₁ hbounds₁ hinc₁ hclip₁
  have hhalf₂ : h / 8 / 2 = h / 16 := by ring
  simp only [hhalf₂, show n + 1 + 1 = n + 2 by omega] at hg hincg hclipg hboundsg
  change ∀ y ∈ ball (0 : Q.direction) (h / 16),
    ‖g y‖ ≤ (B₂ : ℝ) * e * h ∧ ‖fderiv ℝ g y‖ ≤ (B₂ : ℝ) * e ∧
      h * ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ (B₂ : ℝ) * e at hboundsg
  let G : Q.direction → E := fun y => (q : E) + (y : E) + (g y : E)
  let U := ball (0 : Q.direction) (h / 16)
  let V := ball (0 : Q.direction) r
  have hVU : V ⊆ U := ball_subset_ball (by dsimp [r]; linarith)
  have hzeroU : (0 : Q.direction) ∈ U := mem_ball_self (by positivity)
  have hstop := d.range_limitMap_inter_ball_eq_finiteImage hF hsmall (n + 2) hx hstagesmall
  have hxfinite : x ∈ d.finiteImage hF (n + 2) := by
    have ht : x ∈ range (d.limitMap hF) ∩ ball x (c x / 40) :=
      ⟨hxrange, mem_ball_self (by positivity)⟩
    rw [hstop] at ht
    exact ht.1
  have hxgraph : x ∈ G '' U := by
    have ht : x ∈ d.finiteImage hF (n + 2) ∩ ball x (h / 16) :=
      ⟨hxfinite, mem_ball_self (by positivity)⟩
    rw [hclipg] at ht
    exact ht.1
  obtain ⟨y₀, _hy₀, hy₀x⟩ := hxgraph
  have hy₀norm : ‖y₀‖ ≤ 0 := by
    have ht := Q.norm_tangent_le_dist_graph_point x y₀ (g y₀)
    change ‖y₀‖ ≤ dist (G y₀) x at ht
    simpa only [hy₀x, dist_self] using ht
  have hy₀zero : y₀ = 0 := norm_eq_zero.mp (le_antisymm hy₀norm (norm_nonneg _))
  have hcenter : G 0 = x := by simpa only [hy₀zero] using hy₀x
  have hoffset : dist (q : E) x ≤ (B₂ : ℝ) * e * h := by
    calc
      dist (q : E) x = dist x (q : E) := dist_comm _ _
      _ = infDist x (Q : Set E) := dist_orthogonalProjection_eq_infDist Q x
      _ = infDist (G 0) (Q : Set E) :=
        congrArg (fun z : E => infDist z (Q : Set E)) hcenter.symm
      _ = ‖g 0‖ := Q.infDist_graph_point_eq_norm q 0 (g 0)
      _ ≤ (B₂ : ℝ) * e * h := (hboundsg 0 hzeroU).1
  have hgraphstopped (y : Q.direction) (hy : y ∈ V) : G y ∈ ball x (c x / 40) := by
    have hyn : ‖y‖ < r := by simpa only [V, mem_ball, dist_zero_right] using hy
    have hheight := (hboundsg y (hVU hy)).1
    have hGq : dist (G y) (q : E) ≤ ‖y‖ + ‖g y‖ := by
      rw [dist_eq_norm]
      have hv : G y - (q : E) = (y : E) + (g y : E) := by dsimp [G]; abel
      rw [hv]
      exact norm_add_le _ _
    have htri := dist_triangle (G y) (q : E) x
    have hsmallheight := mul_le_mul_of_nonneg_right hB₂e hh.le
    change dist (G y) x < h / 40
    dsimp only [r] at hyn
    linarith only [hyn, hheight, hGq, htri, hsmallheight, hoffset, hh]
  have hnewinc : G '' V ⊆ range (d.limitMap hF) := by
    rintro z ⟨y, hy, rfl⟩
    have ht : G y ∈ d.finiteImage hF (n + 2) ∩ ball x (c x / 40) :=
      ⟨hincg ⟨y, hVU hy, rfl⟩, hgraphstopped y hy⟩
    rw [← hstop] at ht
    exact ht.1
  have hnewclip : range (d.limitMap hF) ∩ ball x r = G '' V ∩ ball x r := by
    apply Subset.antisymm
    · intro z hz
      have hzstop : z ∈ ball x (c x / 40) :=
        ball_subset_ball (by dsimp [r, h]; linarith) hz.2
      have ht : z ∈ range (d.limitMap hF) ∩ ball x (c x / 40) := ⟨hz.1, hzstop⟩
      rw [hstop] at ht
      have hzlarge : z ∈ ball x (h / 16) :=
        ball_subset_ball (by dsimp [r]; linarith) hz.2
      have hzchart : z ∈ d.finiteImage hF (n + 2) ∩ ball x (h / 16) := ⟨ht.1, hzlarge⟩
      rw [hclipg] at hzchart
      obtain ⟨y, _hy, hyz⟩ := hzchart.1
      change G y = z at hyz
      have hytan := Q.norm_tangent_le_dist_graph_point x y (g y)
      change ‖y‖ ≤ dist (G y) x at hytan
      rw [hyz] at hytan
      have hyV : y ∈ V := by
        change dist y 0 < r
        rw [dist_zero_right]
        exact hytan.trans_lt hz.2
      exact ⟨⟨y, hyV, hyz⟩, hz.2⟩
    · exact inter_subset_inter_left _ hnewinc
  refine ⟨g, hg.mono hVU, hnewinc, hnewclip, ?_, ?_⟩
  · change dist (q : E) x ≤ (200 * (B₂ : ℝ)) * e * (h / 100)
    have hnonneg := mul_nonneg (mul_nonneg B₂.coe_nonneg he0) hh.le
    nlinarith
  · intro y hy
    have hb := hboundsg y (hVU hy)
    have hfirst := mul_le_mul_of_nonneg_left hb.2.1 hr.le
    have hsecond := mul_le_mul_of_nonneg_left hb.2.2 (by positivity : 0 ≤ h / 10000)
    change ‖g y‖ + (h / 100) * ‖fderiv ℝ g y‖ +
        (h / 100) ^ 2 * ‖fderiv ℝ (fderiv ℝ g) y‖ ≤
      (200 * (B₂ : ℝ)) * e * (h / 100)
    dsimp only [r] at hfirst
    nlinarith only [hb.1, hfirst, hsecond,
      mul_nonneg (mul_nonneg B₂.coe_nonneg he0) hh.le]

/-- The actual positive-cutoff graph on its full reduced parameter disk,
with exact image clipping, canonical center, and the unrounded Lipschitz
slope. All properties belong to the same C² graph witness. -/
theorem range_limitMap_exists_lipschitz_graph_at_positive_cutoff
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hxrange : x ∈ range (d.limitMap hF)) (hc : 0 < c x) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂ * δ ≤ 1 / 100000 →
      let Q := L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))
      letI : NormedSpace ℝ Q.direction := Q.direction.normedSpace
      letI : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
      letI : Nonempty Q := regularity_reference_nonempty hF hx hc
      let q := orthogonalProjection Q x
      let ρ := c x / 100
      ∃ g : Q.direction → Q.directionᗮ, ContDiffOn ℝ 2 g (ball 0 ρ) ∧
        (fun v : Q.direction => (q : E) + (v : E) + (g v : E)) '' ball 0 ρ ⊆
          range (d.limitMap hF) ∧
        range (d.limitMap hF) ∩ ball x ρ =
          (fun v : Q.direction => (q : E) + (v : E) + (g v : E)) ''
            ball 0 ρ ∩ ball x ρ ∧
        (q : E) + ((0 : Q.direction) : E) + (g 0 : E) = x ∧
        LipschitzOnWith (200 * B₂ * δ) g (ball 0 ρ) := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  dsimp only
  intro hreg
  let ρ : ℝ := c x / 100
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let σ : ℝ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  have hc2 := (hF.cutoff_bounds x hx).2
  have hcσ : c x < σ := lt_min (by linarith) (by linarith)
  have hσ2 : σ < 2 := (min_le_right _ _).trans_lt (by linarith)
  let Q := L x σ
  let P := Q.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  let : Nonempty Q := regularity_reference_nonempty hF hx hc
  let q : E := orthogonalProjection Q x
  let e₀ := coherenceError (ball 0 1) c L x (c x) ((10 : ℝ) ^ 13)
  let e : ℝ := e₀.toReal
  have he₀ : e₀ ≤ ENNReal.ofReal (δ : ℝ) := by
    apply (coherenceError_le_iff hc).mpr
    intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    rw [← ENNReal.ofReal_mul δ.coe_nonneg]
    exact hF.coherent x hx (c x) hc le_rfl y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
  have heδ : e ≤ (δ : ℝ) := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he₀
    rwa [ENNReal.toReal_ofReal δ.coe_nonneg] at ht
  let slope : ℝ≥0 := 200 * B₂ * δ
  obtain ⟨g, hg, hinc, hclip, _hoffset, hbounds⟩ :=
    d.range_limitMap_exists_graph_at_positive_cutoff hF hx hxrange hc hreg
  let U : Set P := ball 0 ρ
  let G : P → E := fun v => q + (v : E) + (g v : E)
  have hxgraph : x ∈ G '' U := by
    have hh : x ∈ range (d.limitMap hF) ∩ ball x ρ :=
      ⟨hxrange, mem_ball_self hρ⟩
    rw [hclip] at hh
    exact hh.1
  obtain ⟨v₀, _hv₀, hv₀x⟩ := hxgraph
  have hv₀norm : ‖v₀‖ ≤ 0 := by
    have hh := Q.norm_tangent_le_dist_graph_point x v₀ (g v₀)
    change ‖v₀‖ ≤ dist (G v₀) x at hh
    simpa only [hv₀x, dist_self] using hh
  have hv₀zero : v₀ = 0 := norm_eq_zero.mp (le_antisymm hv₀norm (norm_nonneg _))
  have hcenter : G 0 = x := by simpa only [hv₀zero] using hv₀x
  have hderiv (v : P) (hv : v ∈ U) : ‖fderiv ℝ g v‖ ≤ (slope : ℝ) := by
    have hb := hbounds v hv
    change ‖g v‖ + ρ * ‖fderiv ℝ g v‖ +
      ρ ^ 2 * ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ (200 * (B₂ : ℝ)) * e * ρ at hb
    have hd : ‖fderiv ℝ g v‖ * ρ ≤ ((200 * (B₂ : ℝ)) * e) * ρ := by
      nlinarith only [hb, norm_nonneg (g v),
        mul_nonneg (sq_nonneg ρ) (norm_nonneg (fderiv ℝ (fderiv ℝ g) v))]
    have hδbound : (200 * (B₂ : ℝ)) * e ≤ (slope : ℝ) := by
      simpa only [slope, NNReal.coe_mul, NNReal.coe_ofNat] using
        mul_le_mul_of_nonneg_left heδ (by positivity : 0 ≤ 200 * (B₂ : ℝ))
    exact ((mul_le_mul_iff_of_pos_right hρ).mp hd).trans hδbound
  have hgLip : LipschitzOnWith slope g U :=
    (convex_ball (0 : P) ρ).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun v hv => (hg.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt
        (by norm_num))
      (fun v hv => NNReal.coe_le_coe.mp (hderiv v hv))
  exact ⟨g, hg, hinc, hclip, hcenter, hgLip⟩


end Reifenberg.CutoffData
