/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528MinkowskiShared

/-! # `dim_𝓜 𝒮_t ≤ n - 4` in the slice: split into a `P*`-cover and a `P*`-diameter bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4988–4995), Claim 22.9(c) (`Cl_HK_no_drift`, l.7590–7596,
proof l.7600–7602) and (`eq_dim_SS_star`), l.7603–7606.

`SingularSliceMinkowskiStatement` (`Thm1528MinkowskiShared.lean`) closes boxes 2.16′ (`hMink`)
and 2.18, 2.18(e) (`hmink`). Here it is closed over two children, under the same hypothesis
(`Ric ≡ 0` on `ℛ`, or constant `𝒩_{x_∞}`):

* (i) `SingularSliceStarCoverStatement`: for `r ≤ r̄`, `𝒮_t ∩ K` meets at most
  `C r^{-(n-4)-ε}` sets `P*(q; r)` that cover it (Theorem 15.28(a) at `Δ = 4`, read on the
  slice `t` by time counting);
* (ii) `SingularSlicePStarDiamStatement`: for `r ≤ r₁`, every `P*(q; r)` meets `K ⊆ 𝒳_t` in a
  set of `d_t`-diameter `≤ C r` (Claim 22.9(c)).

The glue `singularSliceMinkowski_of_children` picks one point of `K` in each slice
`P*(q; r) ∩ 𝒳_t` that meets `K`; the balls of radius `r` about these points cover `𝒮_t ∩ K`
once the `P*`-radius is `m r` with `m ≤ 1 / (|C| + 1)`.

No route through B1, `NashRowOriginalRadius*` or `hstar`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (i): Theorem 15.28(a) at `Δ = 4`, on one time slice.** Under `Ric ≡ 0` on `ℛ` or
constant `𝒩_{x_∞}`: for every slice `𝒳_t`, compact `K ⊆ 𝒳_t` and `ε > 0` there are `r̄ > 0`
and `C` such that for `r ∈ (0, r̄]`, at most `C r^{-(n-4)-ε}` parabolic neighbourhoods
`P*(q; r) = P*(q; r, -r², r²)` cover `𝒮_t ∩ K`.
*Source:* Theorem 15.28(a), l.4991–4995 (Assumption 15.6 at `Δ = 4` by `Cor_working_ass_holds`,
l.5997), used at l.7603–7606 for (`eq_dim_SS_star`); 2.18 along `∂_𝔱 - ∇f` (l.7649–7664).
*Why true:* 15.28(a) covers `𝒮* ∩ P*(x_∞; A, -T)` (which contains `𝒮_t ∩ K` for large `A`, `T`,
as `𝒮_t ⊆ 𝒮*_t` and `K` is compact) by `N ≤ C r^{-n-2+4-ε}` sets `P*(x'_i; r)`, each spanning
times `[t_i - r², t_i + r²]`. By 2.16(b) / 2.18(b), `𝒮` is a product `𝒮_X × (-T_∞, 0)` (static,
resp. along `∂_𝔱 - ∇f`), so each slice `t_k` of a family of `≍ r⁻²` times `3 r²` apart near `t`
carries a copy of `𝒮_t ∩ K`, and each `P*(x'_i; r)` meets at most one of these slices. By
pigeonhole one slice `t_k` is covered by `≤ C r² N = C r^{-(n-4)-ε}` of them; transport the slice
cover to `t` by the identification (Claim 22.9(c)). For `n < 4` the count tends to `0`, i.e.
`𝒮_t ∩ K = ∅` (Thm 15.28 with `Δ > n`; 2.16 for `n ≤ 3` gives flat regular parts).
*Size:* 400+; split first into the `NoncollapsedRFLimit` form of 15.28(a) (row bridge to
`Thm1528CoverStatement`, `thm1528Cover_of_pole_le`) and the pigeonhole/transport step. -/
def SingularSliceStarCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    (L.regSpacetime.IsRicciFlat ∨
      ∃ W : ℝ, ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (t : L.limit.times) (K : Set (L.flow.Slice t)), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) ≤ rbar →
      ∃ c : Finset L.flow.SpaceTime,
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-((n : ℝ) - 4) - ε) ∧
        ∀ y ∈ noncollapsedSingularSlice L t ∩ K, ∃ q ∈ c,
          ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
            (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Child (ii): Claim 22.9(c), the slice of a `P*`-neighbourhood has diameter `≤ C r`.** Under
`Ric ≡ 0` on `ℛ` or constant `𝒩_{x_∞}`: for every slice `𝒳_t` and compact `K ⊆ 𝒳_t` there are
`r₁ > 0` and `C` such that for every `q`, `r ≤ r₁`, any two points of `K` in `P*(q; r)` have
`d_t`-distance `≤ C r`.
*Source:* Claim 22.9(c), l.7590–7596: `P*(x, t; r) ⊂ B(x, C(ε) r) × [t - r², t + r²]` in the
identification `𝒳_{<0} = X × (-T_∞, 0)`, when `[t - r², t + r²] ⊂ (-T_∞ + 2ε, -ε)`,
`r ≤ ε⁻¹` and `𝒩_x(ε) ≥ -ε⁻¹` (proof l.7600–7602); for 2.18 along `∂_𝔱 - ∇f` (l.7649–7664).
*Why true:* if `P*(q; r)` meets `K` at time `t`, then `|t_q - t| ≤ r²` and `ν_{q; t_q - r²}` is
`W₁`-close to the kernel of a point of `K`, so `𝒩_q(ε) ≥ -ε⁻¹` for an `ε` depending on `K`
(Prop_NN_variation_bound in the limit, Lem_conv_P_star); Claim 22.9(c) at `q` puts the slice at
`t` in a ball of radius `C(ε) r` about the point of `𝒳_t` with the coordinate of `q` (static:
isometric slices; soliton: homothetic, factor bounded near `t`). Hence diameter `≤ 2 C(ε) r`.
No such bound holds for general limits (it fails across a neckpinch).
*Size:* 250-400 (the `L`-length bound Lemma 22.8 / `Lem_LL_in_XX` and the static identification);
split by the disjunction. -/
def SingularSlicePStarDiamStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    (L.regSpacetime.IsRicciFlat ∨
      ∃ W : ℝ, ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (t : L.limit.times) (K : Set (L.flow.Slice t)), IsCompact K →
    ∃ r₁ Cst : ℝ, 0 < r₁ ∧ ∀ (q : L.flow.SpaceTime) (r : ℝ≥0), (r : ℝ) ≤ r₁ →
      ∀ (hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times) (y y' : L.flow.Slice t),
        y ∈ K → y' ∈ K →
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb →
        (⟨t, y'⟩ : L.flow.SpaceTime) ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb →
        dist y y' ≤ Cst * r

/-- **`dim_𝓜 𝒮_t ≤ n - 4` from (i) and (ii)** (the counting glue). -/
theorem singularSliceMinkowski_of_children (hcov : SingularSliceStarCoverStatement)
    (hdiam : SingularSlicePStarDiamStatement) : SingularSliceMinkowskiStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L hL t K hK d' hdd'
  obtain ⟨r₁, C₂, hr₁, hC₂⟩ := hdiam L hL t K hK
  obtain ⟨rbar, C₁, hrbar, hC₁⟩ := hcov L hL t K hK (d' - ((n : ℝ) - 4)) (by linarith)
  set m : ℝ := min (min rbar r₁) (1 / (|C₂| + 1)) with hm
  have hC2abs : 0 < |C₂| + 1 := by positivity
  have hm0 : 0 < m := lt_min (lt_min hrbar hr₁) (by positivity)
  refine ⟨C₁ * m ^ (-d'), fun r hr0 hr1 => ?_⟩
  set ρ : ℝ≥0 := ⟨m * r, (mul_pos hm0 hr0).le⟩ with hρ
  have hρr : (ρ : ℝ) = m * r := rfl
  have hρ0 : 0 < (ρ : ℝ) := by rw [hρr]; exact mul_pos hm0 hr0
  have hρm : (ρ : ℝ) ≤ m := by
    rw [hρr]; exact mul_le_of_le_one_right hm0.le hr1
  have hρbar : (ρ : ℝ) ≤ rbar := hρm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ₁ : (ρ : ℝ) ≤ r₁ := hρm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρC : C₂ * ρ < r := by
    have hm1 : m * (|C₂| + 1) ≤ 1 := by
      have := min_le_right (min rbar r₁) (1 / (|C₂| + 1))
      rw [← hm] at this
      calc m * (|C₂| + 1) ≤ 1 / (|C₂| + 1) * (|C₂| + 1) :=
            mul_le_mul_of_nonneg_right this hC2abs.le
        _ = 1 := by field_simp
    have h1 : C₂ * ρ ≤ |C₂| * ρ := mul_le_mul_of_nonneg_right (le_abs_self _) hρ0.le
    rw [hρr] at h1 ⊢
    nlinarith [mul_pos hm0 hr0, mul_le_mul_of_nonneg_right hm1 hr0.le]
  obtain ⟨c, hcard, hcover⟩ := hC₁ ρ hρ0 hρbar
  -- the points of `K` in the slice of `P*(q; ρ)`
  set S : L.flow.SpaceTime → Set (L.flow.Slice t) := fun q =>
    {y | y ∈ K ∧ ∃ hb : (q.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
      (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.parabolicNeighborhood q ρ (ρ ^ 2) (ρ ^ 2) hb}
    with hS
  set c' := c.filter fun q => (S q).Nonempty with hc'
  let ctr : c' → L.flow.Slice t := fun q => (Finset.mem_filter.mp q.2).2.some
  refine ⟨c'.attach.image ctr, ?_, ?_⟩
  · have hexp : -((n : ℝ) - 4) - (d' - ((n : ℝ) - 4)) = -d' := by ring
    rw [hexp, hρr, Real.mul_rpow hm0.le hr0.le, ← mul_assoc] at hcard
    refine le_trans ?_ hcard
    refine Nat.cast_le.mpr ?_
    calc (c'.attach.image ctr).card ≤ c'.attach.card := Finset.card_image_le
      _ = c'.card := Finset.card_attach
      _ ≤ c.card := Finset.card_filter_le _ _
  · rintro y ⟨hyS, hyK⟩
    obtain ⟨q, hqc, hb, hmem⟩ := hcover y ⟨hyS, hyK⟩
    have hqc' : q ∈ c' := Finset.mem_filter.mpr ⟨hqc, ⟨y, hyK, hb, hmem⟩⟩
    have hz : ctr ⟨q, hqc'⟩ ∈ S q := (Finset.mem_filter.mp hqc').2.some_mem
    obtain ⟨hzK, hb', hzmem⟩ := hz
    have hd := hC₂ q ρ hρ₁ hb y (ctr ⟨q, hqc'⟩) hyK hzK hmem hzmem
    refine mem_iUnion₂.mpr ⟨ctr ⟨q, hqc'⟩,
      Finset.mem_image.mpr ⟨⟨q, hqc'⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [mem_ball]
    exact hd.trans_lt hρC

/-! ## The box binders over (i) and (ii) -/

/-- **Box 2.16′ binder `hMink` over (i) and (ii).** -/
theorem box216Mink_of_sliceChildren (hcov : SingularSliceStarCoverStatement)
    (hdiam : SingularSlicePStarDiamStatement) : Box216MinkowskiStatement :=
  (boxMink_of_singularSlice (singularSliceMinkowski_of_children hcov hdiam)).1

/-- **Boxes 2.18 and 2.18(e) binder `hmink` over (i) and (ii).** -/
theorem box218Mink_of_sliceChildren (hcov : SingularSliceStarCoverStatement)
    (hdiam : SingularSlicePStarDiamStatement) : Box218MinkowskiStatement :=
  (boxMink_of_singularSlice (singularSliceMinkowski_of_children hcov hdiam)).2

end RicciFlow.Bamler.Structure
