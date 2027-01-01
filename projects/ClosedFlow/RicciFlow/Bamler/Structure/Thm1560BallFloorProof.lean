/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560FrequentStarProof
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence
import RicciFlow.Bamler.Structure.Thm1528WindowFamilyExtensionProof

/-! # The ball floor of the slab radius over one row-level child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4848–4859, with
`Lem_conv_P_star`(b), l.4610–4617; Bamler, HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`,
`Cor_P_sub_Pvar`(b), l.1916–1925 (proof l.2054–2090).

* `Thm1560RowPStarRadiusStatement` — the child: on one smooth compact row, `r_Rm(p) ≥ ε` and
  `q ∈ P*(p; 2r, -2r², 2r²)` with `r ≤ cε` give `r_Rm(q) ≥ r` (`Cor_P_sub_Pvar`(b) and distance
  distortion).
* `thm1560SlabRadiusBallFloor_of_rowPStar` — `Thm1560SlabRadiusBallFloorStatement` over the
  child: window families `y_k → y`, `z_k → z` on one window, `r_Rm(y_k) > ε/2` eventually, the
  proved `Lem_conv_P_star`(b) (`eventually_mem_parabolicNeighborhood_of_pointConverges`) puts
  `z_k ∈ P*(y_k; 2ρ, -2ρ², 2ρ²)`, the child gives `r_Rm(z_k) ≥ ρ`, and the limit is `r̃(z)`.
  No continuity of kernels in time is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: a row `P*`-neighbourhood keeps a curvature radius floor** (Bamler, HK paper
arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1923–1925, proof l.2063ff., with
`Prop_Var_location_Ric_bound`, l.1907–1913, and distance distortion). There is a dimensional
`c > 0` such that, for every window row of a limit row (a Ricci flow on a compact manifold on the
slab `[shiftStart, 0]`, restricted to the times of `(a, 0)`), if `r_Rm(p) ≥ ε > 0` for the slab
radius, `r ≤ c ε`, and `q ∈ P*(p; 2r, -2r², 2r²)`, then `r_Rm(q) ≥ r`.

*Why true.* For `0 < ε' < ε`, `|Rm| ≤ ε'⁻²` on the two-sided cylinder `P(p; ε')` of the slab
(`curvatureRadius`, two-sided, intersected with the slab). Then `|Ric| ≤ C(n) ε⁻² ≤ K r⁻²`
with `K = C(n)` on it, as `r ≤ cε ≤ ε`. `Cor_P_sub_Pvar`(b) with `A = 2`, `T^± = 2`, `K` gives
`A' = A'(n)`; if `A' c ≤ 1/4` and `2c² ≤ 1/8`, the conventional cylinder `P(p; A' r, -2r², 2r²)`
lies in `P(p; ε/2)` (its base time `t(p) - 2r²` is a time of the row, by `hb`), so
`P*(p; 2r, -2r², 2r²) ⊆ P(p; A' r, -2r², 2r²)`: `d_{t(p)}(p, q) < A' r ≤ ε/4` and
`|t(q) - t(p)| ≤ 2r²`. On `P(p; ε/2)` the metrics are `2`-bilipschitz over times `≤ 3c²ε²` for
`c` small, so `P(q; r) ⊆ P(p; ε/2)` (times `|s - t(p)| ≤ 3r² ≤ ε²/4`, space
`d_{t(p)}(p, ·) < ε/4 + 2r ≤ ε/2`), whence `|Rm| ≤ 4ε⁻² ≤ r⁻²` on `P(q; r)` and `r_Rm(q) ≥ r`.
For `r = 0` the conclusion is trivial. Bamler III applies this at l.4848–4859. -/
def Thm1560RowPStarRadiusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ c : ℝ≥0, 0 < c ∧
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (κ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (a : ℝ) (k : ℕ) (p q : (limitRowWindow Z κ R M a (some k)).flow.SpaceTime)
    (ε r : ℝ≥0), 0 < ε → r ≤ c * ε →
    (ε : ℝ≥0∞) ≤ selbrSlabRadius Z R (κ (k + M)) p.point.val (p.time : ℝ) →
    ∀ hb : (p.time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈ (limitRowWindow Z κ R M a (some k)).times,
      q ∈ (limitRowWindow Z κ R M a (some k)).flow.parabolicNeighborhood p (2 * r)
        (2 * r ^ 2) (2 * r ^ 2) hb →
      (r : ℝ≥0∞) ≤ selbrSlabRadius Z R (κ (k + M)) q.point.val (q.time : ℝ)

/-- **`Thm1560SlabRadiusBallFloorStatement` over the row child** (Bamler III, proof of
`Lem_tdrrm`, l.4848–4859; `Lem_conv_P_star`(b), l.4610–4617). With `c = c₂/2` and `ρ = cε`, take
window families `y_k → y`, `z_k → z` on the window `(min(t(y), t(z)) - 2ρ² - 1, 0)` of a far
tail of `φ ∘ ψ`. Their radii tend to `r̃(y) ≥ ε` and `r̃(z)`, so `r_Rm(y_k) > ε/2` eventually;
`Lem_conv_P_star`(b) gives `z_k ∈ P*(y_k; 2ρ, -2ρ², 2ρ²)` eventually; the child with `ε/2`
gives `r_Rm(z_k) ≥ ρ`, and so `r̃(z) ≥ ρ`. -/
theorem thm1560SlabRadiusBallFloor_of_rowPStar
    (hrow : Thm1560RowPStarRadiusStatement.{u} E) :
    Thm1560SlabRadiusBallFloorStatement.{u} E := by
  intro _
  obtain ⟨c₂, hc₂, hrowc⟩ := @hrow inferInstance
  refine ⟨c₂ / 2, div_pos hc₂ two_pos, ?_⟩
  intro Y Z hlim φ R C hZ ψ Rad hRad y z ε hε hyt hzt hRy hb hz
  set ρ : ℝ≥0 := c₂ / 2 * ε with hρ_def
  have hρ : 0 < ρ := mul_pos (div_pos hc₂ two_pos) hε
  have hρle : ρ ≤ c₂ * (ε / 2) := le_of_eq (by rw [hρ_def]; ring)
  set a : ℝ := min (y.time : ℝ) (z.time : ℝ) - 2 * (ρ : ℝ) ^ 2 - 1 with ha_def
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim
    (isLimitRowSlabLimit_subseq hZ hRad.1) a
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hmy := min_le_left (y.time : ℝ) (z.time : ℝ)
  have hmz := min_le_right (y.time : ℝ) (z.time : ℝ)
  have hρ2 : (0 : ℝ) ≤ (ρ : ℝ) ^ 2 := sq_nonneg _
  have hm0 : ((ρ ^ 2 : ℝ≥0) : ℝ) = (ρ : ℝ) ^ 2 := by push_cast; ring
  have hm1 : ((2 * ρ ^ 2 : ℝ≥0) : ℝ) = 2 * (ρ : ℝ) ^ 2 := by push_cast; ring
  have hyw : (y.time : ℝ) ∈ Ioo a 0 := ⟨by linarith, hyt⟩
  have hzw : (z.time : ℝ) ∈ Ioo a 0 := ⟨by linarith, hzt⟩
  obtain ⟨X, hX, hXc⟩ := selbr_exists_window_family_at hlt hS
    (limitRowWindowPoint Z (φ ∘ ψ) R N a y.time.2 hyw y.point)
  obtain ⟨X', hX', hX'c⟩ := selbr_exists_window_family_at hlt hS
    (limitRowWindowPoint Z (φ ∘ ψ) R N a z.time.2 hzw z.point)
  have hXy : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = y := by
    rw [hX]; rfl
  have hX'z : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X' none)).val = z := by
    rw [hX']; rfl
  have hTy := hRad.2 y a N hlt hS X hXy hXc
  have hTz := hRad.2 z a N hlt hS X' hX'z hX'c
  -- eventually `r_Rm(y_k) > ε/2`
  have hεy : ((ε / 2 : ℝ≥0) : ℝ≥0∞) < Rad y :=
    lt_of_lt_of_le (by exact_mod_cast NNReal.half_lt_self hε.ne') hRy
  have hev1 := hTy.eventually (lt_mem_nhds hεy)
  -- `Lem_conv_P_star`(b)
  have hXc0 := hXc
  have hX'c0 := hX'c
  simp only [Set.empty_inter] at hXc0 hX'c0
  have hXt : ((X none).time : ℝ) = y.time := by rw [hX]; rfl
  have hbase₀ : ((X none).time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈
      (limitRowWindow Z (φ ∘ ψ) R N a none).times := by
    refine hS.fullyDefined none ⟨mem_Iic.mpr ?_, ?_, ?_⟩ <;> rw [hXt, hm0] <;> linarith
  have hbase₁ : ((X none).time : ℝ) - ((2 * ρ ^ 2 : ℝ≥0) : ℝ) ∈
      (limitRowWindow Z (φ ∘ ψ) R N a none).times := by
    refine hS.fullyDefined none ⟨mem_Iic.mpr ?_, ?_, ?_⟩ <;> rw [hXt, hm1] <;> linarith
  have hsrc : ∀ᶠ n in atTop, ((X (some n)).time : ℝ) - ((2 * ρ ^ 2 : ℝ≥0) : ℝ) ∈
      (limitRowWindow Z (φ ∘ ψ) R N a (some n)).times := by
    have htime : Tendsto (fun n => ((X (some n)).time : ℝ)) atTop (𝓝 (y.time : ℝ)) := by
      rw [← hXt]; exact hXc.1
    filter_upwards [htime.eventually (lt_mem_nhds (show a + 2 * (ρ : ℝ) ^ 2 < y.time by
      linarith))] with n hn
    have hmem := (limitRowWindow Z (φ ∘ ψ) R N a (some n)).subset (X (some n)).time.2
    obtain ⟨⟨-, hle0⟩, -, hlt0⟩ := hmem
    have hsn := hlt n
    rw [hm1]
    exact hS.fullyDefined (some n) ⟨⟨by simp only [Function.comp_apply] at hsn ⊢; linarith,
      by linarith⟩, by linarith, by linarith⟩
  have hmem : X' none ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.parabolicNeighborhood
      (X none) ρ (ρ ^ 2) (ρ ^ 2) hbase₀ := by
    have key : ∀ (x' y' : (limitRowWindow Z (φ ∘ ψ) R N a none).flow.SpaceTime),
        x' = limitRowWindowPoint Z (φ ∘ ψ) R N a y.time.2 hyw y.point →
        y' = limitRowWindowPoint Z (φ ∘ ψ) R N a z.time.2 hzw z.point →
        ∀ hb' : (x'.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈
          (limitRowWindow Z (φ ∘ ψ) R N a none).times,
        y' ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.parabolicNeighborhood
          x' ρ (ρ ^ 2) (ρ ^ 2) hb' := by
      rintro _ _ rfl rfl hb'
      exact hz
    exact key _ _ hX hX' hbase₀
  have hA : ρ < 2 * ρ := by
    have : (ρ : ℝ) < 2 * ρ := by linarith [(NNReal.coe_pos.mpr hρ)]
    exact_mod_cast this
  have hm : ρ ^ 2 < 2 * ρ ^ 2 := by
    have : ((ρ : ℝ)) ^ 2 < 2 * (ρ : ℝ) ^ 2 := by nlinarith [(NNReal.coe_pos.mpr hρ)]
    exact_mod_cast this
  have hev2 := eventually_mem_parabolicNeighborhood_of_pointConverges hS.converges
    (hS.ordConnected_times none) X X' hXc0 hX'c0 hA hm hm hbase₀ hbase₁ hsrc hmem
  -- the row child, and the limit
  refine ge_of_tendsto hTz ?_
  filter_upwards [hev1, hev2] with k hk hk2
  obtain ⟨hbk, hmk⟩ := hk2
  exact hrowc Y Z (φ ∘ ψ) R N a k (X (some k)) (X' (some k)) (ε / 2) ρ (half_pos hε) hρle
    hk.le hbk hmk

end RicciFlow.Bamler.Structure
