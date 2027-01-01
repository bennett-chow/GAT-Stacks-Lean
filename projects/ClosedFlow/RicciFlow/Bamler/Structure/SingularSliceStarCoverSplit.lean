/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SingularSliceMinkowskiSplit

/-! # Child (i) `SingularSliceStarCover`: spacetime cover + time transport, glued by pigeonhole

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4988–4995; Assumption 15.6 at `Δ = 4` by
`Cor_working_ass_holds`, l.5997), Theorem 2.16(b) (static identification) and Theorem 2.18(b)
(self-similarity), used at (`eq_dim_SS_star`), l.7603–7606, and along `∂_𝔱 - ∇f`, l.7649–7664.

`SingularSliceStarCoverStatement` (child (i) of `SingularSliceMinkowskiSplit.lean`, frozen) is
closed here over two children:

* (i-a) `NoncollapsedSpacetimeStarCoverStatement`: Theorem 15.28(a) at `Δ = 4` for every
  non-collapsed limit `L` (no static/soliton hypothesis): `𝒮 ∩ P*(z₀; A, T₋, T₊)` is covered by
  `≤ C r^{-(n-2)-ε}` sets `P*(q; r)`.
* (i-b) `SingularSliceTimeTransportStatement`: under `Ric ≡ 0` on `ℛ` or constant `𝒩_{x_∞}`,
  every slice `s ∈ [t, t + δ]` carries a copy `χ_s(K)` of `K ⊆ 𝒳_t` (singular points to singular
  points, inside one fixed `P*(z₀; A, T₋, T₊)`), and a `P*(q; ρ r)` through `χ_s(y)` transports to
  a `P*(Θ_s q; r)` through `y` (static: time shift; soliton: parabolic homothety, factor near
  `1`).

The glue `singularSliceStarCover_of_children` is the pigeonhole of J228's "why true": the slices
`s_k = t + 3 k (ρ r)²`, `k < m ≍ δ (ρ r)^{-2}`, are `3 (ρ r)²` apart, so each `P*(q; ρ r)` meets at
most one of them (`exists_sparse_slice`); one slice meets `≤ N / m ≲ r^{2} N` of the cover sets,
and transporting those to `t` gives `≤ C r^{-(n-4)-ε}` sets `P*(·; r)` covering `𝒮_t ∩ K`.

No route through B1, `NashRowOriginalRadius*` or `hstar`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The two children -/

/-- **Child (i-a): Theorem 15.28(a) at `Δ = 4` in `NoncollapsedRFLimit` form.** For every
non-collapsed limit `L`, every spacetime region `P*(z₀; A, T₋, T₊)` (base time `t_{z₀} - T₋` a time
of `L`) and `ε > 0` there are `r̄ > 0` and `C` such that for `r ∈ (0, r̄]` at most
`C r^{-(n-2)-ε}` sets `P*(q; r) = P*(q; r, -r², r²)` cover `𝒮 ∩ P*(z₀; A, T₋, T₊)`, `𝒮 = 𝒳 ∖ ℛ`.
*Source:* Theorem 15.28(a), l.4991–4995, with `Δ = 4` (Assumption 15.6 at `Δ = 4`,
`Cor_working_ass_holds`, l.5997): `-n - 2 + Δ - ε = -(n-2) - ε`.
*Why true:* by the triangle inequality and monotonicity of `W₁` along the flow,
`P*(z₀; A, T₋, T₊) ⊆ P*(x_∞; A', -T)` with `-T = t_{z₀} - T₋`,
`A' = A + d_{W₁}(μ_{∞,-T}, ν_{z₀;-T})` (`ν_{x_∞;s} = μ_{∞,s}`); `𝒮 ⊆ 𝒮* = {r̃_Rm = 0}`
(`Lem_tdrrm`(b), `Thm1528RadiusSingularStatement`); then 15.28(a), with `r̄² < T_∞ - T` so that
the bases `t_q - r²` are times of `L`.
*Route (split first):* for `T_∞ = ∞`, the proved bridge `noncollapsedRFLimitRowBridge`
(rows with poles `x'ᵢ → x_∞`, `R` over `(-∞, 0]`, `RowBridgeIdentification L R`), then
`thm1528Cover_of_pole_le` (`Δ = 4 ≤ n + 2`, `n ≥ 2`; over the radius transfer `htr` and
`CanonicalSplittingRegularity n 4`, the spine's `canonicalSplittingRegularityFour_of_hLimGen`),
a radius `r̃_Rm` along a subsequence (`IsThm1528Radius`), and transport of `ℛ`, `P*` and `W₁`
through the flow isometry of `RowBridgeIdentification`. For `n = 1`, `Δ = 4 > n + 2` and the cover
is empty (`Thm1528StarEmptyLargeDeltaStatement`). Finite `T_∞` waits for the
`IsLimitRowSlabLimitOn` sibling of the bridge (`NoncollapsedRFLimitRowBridgeFiniteStatement`).
*Size:* 400+ (bridge transport 200-300, `𝒮 ⊆ 𝒮*` and the radius 150-250, finite `T_∞` apart). -/
def NoncollapsedSpacetimeStarCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (z₀ : L.flow.SpaceTime) (A Tm Tp : ℝ≥0) (hbase : (z₀.time : ℝ) - Tm ∈ L.limit.times)
    (ε : ℝ), 0 < ε →
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) ≤ rbar →
      ∃ c : Finset L.flow.SpaceTime,
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-((n : ℝ) - 2) - ε) ∧
        ∀ z ∈ L.flow.parabolicNeighborhood z₀ A Tm Tp hbase, z ∉ L.flow.regularPart →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
            z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Child (i-b): time transport of a slice under the static or soliton structure.** Under
`Ric ≡ 0` on `ℛ` or constant `𝒩_{x_∞}`: for every slice `𝒳_t` and compact `K ⊆ 𝒳_t` there are
`δ > 0`, `ρ > 0` and a region `P*(z₀; A, T₋, T₊)` such that for every `s ∈ [t, t + δ]` (a time of
`L`) there are maps `χ : 𝒳_t → 𝒳_s` and `Θ : 𝒳 → 𝒳` with, for `y ∈ K`:
(1) `y ∈ 𝒮_t ⇒ χ y ∈ 𝒮_s`; (2) `(χ y, s) ∈ P*(z₀; A, T₋, T₊)`; (3) for `r ≤ δ`, if
`(χ y, s) ∈ P*(q; ρ r)` then `(y, t) ∈ P*(Θ q; r)`.
*Source:* Theorem 2.16(a),(b) (`𝒳_{<0}` static, `ℛ = R_X × (-T_∞, 0)`), Theorem 2.18(a),(b)
(metric soliton, self-similar along `∂_𝔱 - ∇f`), as used in the proof of (`eq_dim_SS_star`),
l.7603–7606, and of 2.18, l.7649–7664.
*Why true:* static case: `χ = φ_s⁻¹ ∘ φ_t`, `Θ` = time shift by `t - s`, an isometry of the
static flow (kernels depend on time differences only) preserving `ℛ`; `P*(q; ρ r)` goes to
`P*(Θ q; ρ r) ⊆ P*(Θ q; r)` for `ρ = 1` once `δ + 2 δ² < t + T_∞` and `t + δ + δ² < 0` (bases
and tops stay in `(-T_∞, 0)`). Soliton case: `Θ` = the self-similarity `(x, t') ↦ (Ψ x, λ² t')`,
`λ² = t / s ∈ [1, 2]` for `δ ≤ |t|/2` (2.18(a),(b), l.757–761), maps `P*(q; ρ r)` to
`P*(Θ q; λ ρ r)`, inside `P*(Θ q; r)` for `ρ = 1/2`; `ℛ` is invariant. (2): the copies form
the image of the compact `[t, t + δ] × K` under a continuous map, on which
`d_{W₁}(ν_{z₀;b}, ν_{·;b})` is bounded (`W₁` is `1`-Lipschitz in the point; `z₀ ∈ K` or any
point, `b` any time `< t`).
*Size:* 300-500; split by the disjunction (static: the 2.16 static identification and time
shift; soliton: the 2.18 self-similarity). -/
def SingularSliceTimeTransportStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    (L.regSpacetime.IsRicciFlat ∨
      ∃ W : ℝ, ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (t : L.limit.times) (K : Set (L.flow.Slice t)), IsCompact K →
    ∃ (δ : ℝ) (ρ : ℝ≥0) (z₀ : L.flow.SpaceTime) (A Tm Tp : ℝ≥0)
      (hbase : (z₀.time : ℝ) - Tm ∈ L.limit.times), 0 < δ ∧ 0 < ρ ∧
      ∀ s : ℝ, (t : ℝ) ≤ s → s ≤ (t : ℝ) + δ → ∃ hs : s ∈ L.limit.times,
        ∃ (χ : L.flow.Slice t → L.flow.Slice ⟨s, hs⟩)
          (Θ : L.flow.SpaceTime → L.flow.SpaceTime), ∀ y ∈ K,
          ((⟨t, y⟩ : L.flow.SpaceTime) ∉ L.flow.regularPart →
            (⟨⟨s, hs⟩, χ y⟩ : L.flow.SpaceTime) ∉ L.flow.regularPart) ∧
          (⟨⟨s, hs⟩, χ y⟩ : L.flow.SpaceTime) ∈
            L.flow.parabolicNeighborhood z₀ A Tm Tp hbase ∧
          ∀ (q : L.flow.SpaceTime) (r : ℝ≥0), (r : ℝ) ≤ δ →
            ∀ hb : (q.time : ℝ) - (((ρ * r) ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
            (⟨⟨s, hs⟩, χ y⟩ : L.flow.SpaceTime) ∈
              L.flow.parabolicNeighborhood q (ρ * r) ((ρ * r) ^ 2) ((ρ * r) ^ 2) hb →
            ∃ hb' : ((Θ q).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
              (⟨t, y⟩ : L.flow.SpaceTime) ∈
                L.flow.parabolicNeighborhood (Θ q) r (r ^ 2) (r ^ 2) hb'

/-! ## Pigeonhole over equally spaced slices -/

/-- **Pigeonhole.** Among `m > 0` times `t + 3 k h` (`h > 0`, `k < m`), one is within `h` of the
tags of at most `#c / m` elements of `c` (each tag is within `h` of at most one of them). -/
theorem exists_sparse_slice {ι : Type*} (c : Finset ι) (τ : ι → ℝ) (t h : ℝ) (hh : 0 < h)
    (m : ℕ) (hm : 0 < m) :
    ∃ k < m, (c.filter fun q => |τ q - (t + 3 * k * h)| ≤ h).card * m ≤ c.card := by
  classical
  by_contra hcon
  push Not at hcon
  set f : ℕ → Finset ι := fun k => c.filter fun q => |τ q - (t + 3 * k * h)| ≤ h with hf
  have hdisj : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ hij
    simp only [Function.onFun, hf]
    rw [Finset.disjoint_filter]
    intro q _ hi hj
    apply hij
    obtain ⟨hi1, hi2⟩ := abs_le.mp hi
    obtain ⟨hj1, hj2⟩ := abs_le.mp hj
    have h1 : ((i : ℝ) - j - 1) * h < 0 := by nlinarith
    have h2 : ((j : ℝ) - i - 1) * h < 0 := by nlinarith
    have h1' : (i : ℝ) < j + 1 := by
      by_contra hc; push Not at hc; nlinarith
    have h2' : (j : ℝ) < i + 1 := by
      by_contra hc; push Not at hc; nlinarith
    have : i < j + 1 := by exact_mod_cast h1'
    have : j < i + 1 := by exact_mod_cast h2'
    omega
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne')
    (fun k hk => hcon k (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul,
    ← Finset.card_biUnion hdisj] at hlt
  have hsub : (Finset.range m).biUnion f ⊆ c :=
    Finset.biUnion_subset.mpr fun k _ => Finset.filter_subset _ _
  have hle := Finset.card_le_card hsub
  nlinarith

/-! ## The glue -/

/-- **Child (i) over (i-a) and (i-b)** (the pigeonhole of J228's "why true"). -/
theorem singularSliceStarCover_of_children (hA : NoncollapsedSpacetimeStarCoverStatement)
    (hB : SingularSliceTimeTransportStatement) : SingularSliceStarCoverStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L hL t K hK ε hε
  obtain ⟨δ, ρ, z₀, A, Tm, Tp, hbase, hδ, hρ, hT⟩ := hB L hL t K hK
  obtain ⟨rbar, C₁, hrbar, hC₁⟩ := hA L z₀ A Tm Tp hbase ε hε
  choose hs χ Θ hχ using hT
  have hρ' : (0 : ℝ) < ρ := hρ
  set a : ℝ := -((n : ℝ) - 4) - ε with ha
  refine ⟨min (rbar / ρ) δ, 3 * C₁ / δ * (ρ : ℝ) ^ a, lt_min (div_pos hrbar hρ') hδ,
    fun r hr0 hr1 => ?_⟩
  have hrδ : (r : ℝ) ≤ δ := hr1.trans (min_le_right _ _)
  have hr' : (((ρ * r : ℝ≥0)) : ℝ) = (ρ : ℝ) * r := NNReal.coe_mul _ _
  have hr'0 : 0 < (((ρ * r : ℝ≥0)) : ℝ) := by rw [hr']; exact mul_pos hρ' hr0
  have hr'bar : (((ρ * r : ℝ≥0)) : ℝ) ≤ rbar := by
    rw [hr']
    calc (ρ : ℝ) * r ≤ ρ * (rbar / ρ) :=
          mul_le_mul_of_nonneg_left (hr1.trans (min_le_left _ _)) hρ'.le
      _ = rbar := by field_simp
  obtain ⟨c, hcard, hcov⟩ := hC₁ (ρ * r) hr'0 hr'bar
  set h : ℝ := (((ρ * r) ^ 2 : ℝ≥0) : ℝ) with hh
  have hhsq : h = ((ρ : ℝ) * r) ^ 2 := by rw [hh]; push_cast; ring
  have hh0 : 0 < h := by rw [hhsq]; exact pow_pos (mul_pos hρ' hr0) 2
  set m : ℕ := ⌊δ / (3 * h)⌋₊ + 1 with hm
  have hm0 : 0 < m := Nat.succ_pos _
  obtain ⟨k, hkm, hk⟩ := exists_sparse_slice c (fun q : L.flow.SpaceTime => (q.time : ℝ))
    (t : ℝ) h hh0 m hm0
  set s : ℝ := (t : ℝ) + 3 * k * h with hsdef
  have hs1 : (t : ℝ) ≤ s := by
    rw [hsdef]; have : (0 : ℝ) ≤ 3 * k * h := by positivity
    linarith
  have hs2 : s ≤ (t : ℝ) + δ := by
    have hk' : (k : ℝ) ≤ ⌊δ / (3 * h)⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp hkm
    have hfl : (⌊δ / (3 * h)⌋₊ : ℝ) ≤ δ / (3 * h) := Nat.floor_le (by positivity)
    have h3 : (k : ℝ) * (3 * h) ≤ δ := by
      rw [← le_div_iff₀ (by positivity)]; exact hk'.trans hfl
    rw [hsdef]; linarith
  set ck := c.filter fun q : L.flow.SpaceTime => |(q.time : ℝ) - ((t : ℝ) + 3 * k * h)| ≤ h
    with hck
  refine ⟨ck.image (Θ s hs1 hs2), ?_, ?_⟩
  · -- the count
    have hδm : δ ≤ 3 * h * m := by
      have := Nat.lt_floor_add_one (δ / (3 * h))
      rw [div_lt_iff₀ (by positivity)] at this
      rw [hm]; push_cast; linarith
    have hk' : (ck.card : ℝ) * m ≤ c.card := by exact_mod_cast hk
    have hpow : h * (((ρ * r : ℝ≥0)) : ℝ) ^ (-((n : ℝ) - 2) - ε) = (ρ : ℝ) ^ a * (r : ℝ) ^ a := by
      rw [hr', ← Real.mul_rpow hρ'.le (NNReal.coe_nonneg r), hhsq, ← Real.rpow_two,
        ← Real.rpow_add (mul_pos hρ' hr0), ha]
      ring_nf
    have hck0 : (0 : ℝ) ≤ ck.card := Nat.cast_nonneg _
    have key : (ck.card : ℝ) * δ ≤ 3 * C₁ * (h * (((ρ * r : ℝ≥0)) : ℝ) ^ (-((n : ℝ) - 2) - ε)) := by
      calc (ck.card : ℝ) * δ ≤ ck.card * (3 * h * m) := mul_le_mul_of_nonneg_left hδm hck0
        _ = 3 * h * (ck.card * m) := by ring
        _ ≤ 3 * h * c.card := mul_le_mul_of_nonneg_left hk' (by positivity)
        _ ≤ 3 * h * (C₁ * (((ρ * r : ℝ≥0)) : ℝ) ^ (-((n : ℝ) - 2) - ε)) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = _ := by ring
    rw [hpow] at key
    calc ((ck.image (Θ s hs1 hs2)).card : ℝ) ≤ ck.card := by
          exact_mod_cast Finset.card_image_le
      _ ≤ 3 * C₁ / δ * (ρ : ℝ) ^ a * (r : ℝ) ^ a := by
          rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hδ]
          linarith
  · -- the cover
    rintro y ⟨hyS, hyK⟩
    obtain ⟨hreg, hmemR, htr⟩ := hχ s hs1 hs2 y hyK
    obtain ⟨q, hqc, hb, hmem⟩ := hcov _ hmemR (hreg hyS)
    have hqk : q ∈ ck := by
      refine Finset.mem_filter.mpr ⟨hqc, ?_⟩
      obtain ⟨hlo, hhi, -⟩ := hmem
      have hlo' : (q.time : ℝ) - h ≤ s := hlo
      have hhi' : s ≤ (q.time : ℝ) + h := hhi
      rw [← hsdef]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨hb', hmem'⟩ := htr q r hrδ hb hmem
    exact ⟨Θ s hs1 hs2 q, Finset.mem_image_of_mem _ hqk, hb', hmem'⟩

/-! ## The box binders over (i-a), (i-b) and (ii) -/

/-- **Box 2.16′ binder `hMink` over (i-a), (i-b) and (ii).** -/
theorem box216Mink_of_sliceGrandchildren (hA : NoncollapsedSpacetimeStarCoverStatement)
    (hB : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement) :
    Box216MinkowskiStatement :=
  box216Mink_of_sliceChildren (singularSliceStarCover_of_children hA hB) hdiam

/-- **Boxes 2.18 and 2.18(e) binder `hmink` over (i-a), (i-b) and (ii).** -/
theorem box218Mink_of_sliceGrandchildren (hA : NoncollapsedSpacetimeStarCoverStatement)
    (hB : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement) :
    Box218MinkowskiStatement :=
  box218Mink_of_sliceChildren (singularSliceStarCover_of_children hA hB) hdiam

end RicciFlow.Bamler.Structure
