/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularCurveTubeSplit

/-! # Box 2.18, (Tu-chain): a finite chain of framed tubes along a curve, split over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 (route J457); clause 3
of Definition 2.15 (l.690–700). The target is (Tu-chain) `RegularCurveFramedChainStatement`
(`RegularCurveTubeSplit.lean`, frozen).

The split isolates the local geometry in one step lemma and does the global part, (Tu-1) of the
docstring of `RegularCurveFramedChainStatement` (compactness of `γ([0, 1])`, a Lebesgue number,
a fine partition) and the induction over the vertices, here. The frames that are carried along
are the *regular frames* (`RegularFrame`): maps `e : ℝⁿ → ℛ_X` continuous at `0` that are `C¹`
at `0` with invertible derivative when read in the chart at `e 0`.

* (Tu-frame, child, PROVED here) `RegularFrameExistsStatement`: every point carries a regular
  frame (`v ↦ φ⁻¹(φ(p) + v)` for the chart `φ` at `p`).
* (Tu-const, child) `RegularFrameConstTubeStatement`: the constant family on a regular frame is a
  framed tube of variation `0` (only needed when `ℓ + η ≤ 0`, where `γ` is constant).
* (Tu-step, child) `RegularFrameStepStatement`: (Tu-1) locally, (Tu-2), (Tu-3), (Tu-4): near
  every point `p` and for every `δ > 0`, a regular frame at `q` is joined to some regular frame at
  `q'` by a framed tube of variation `≤ (1 + δ) d(q, q') + η`.
* (Chain, PROVED here) `exists_chain_of_step`: a sequence built by a step relation.
* (Glue, PROVED here) `regularCurveFramedChain_of_children`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric Manifold
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Regular frames -/

/-- **A regular frame.** `e : ℝⁿ → ℛ_X` is continuous at `0`, and in the chart `φ` at `e 0` the
map `v ↦ φ(e v)` is `C¹` at `0` with invertible derivative there. -/
def RegularFrame {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (e : EuclideanSpace ℝ (Fin n) → reg.R) : Prop :=
  ContinuousAt e 0 ∧ ContDiffAt ℝ 1 (fun v => extChartAt (𝓡 n) (e 0) (e v)) 0 ∧
    (fderiv ℝ (fun v => extChartAt (𝓡 n) (e 0) (e v)) 0).IsInvertible

/-! ## Children -/

/-- **Child (Tu-frame): every point carries a regular frame.** For `p ∈ ℛ_X` there is a regular
frame `e` with `e 0 = p`.
*Why true:* `e v = φ⁻¹(φ(p) + v)` for the chart `φ` at `p`; near `0`, `φ ∘ e` is the translation
`v ↦ φ(p) + v`, with derivative the identity. Proved below (`regularFrameExists`). -/
def RegularFrameExistsStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (p : reg.R),
    ∃ e : EuclideanSpace ℝ (Fin n) → reg.R, RegularFrame reg e ∧ e 0 = p

/-- **Child (Tu-const): the constant tube on a regular frame.** For a regular frame `e`, the
constant family `σ_v(s) = e(v)` is a framed tube from `e` to `e` of variation `0`.
*Why true:* in the chart `φ` at `e 0`, `ψ = φ ∘ e - φ(e 0)` is `C¹` at `0` with `A = Dψ(0)`
invertible, so for `r` small `ψ` is injective on `B(0, r)` with Jacobian `≥ |det A| / 2` and
`e(B̄(0, r))` is a compact subset of the chart domain (this is (Tu-4) at `θ ≡ 0`); with (Tu-3)
(`vol_g ≥ c · Lebesgue` on that compact, in the chart) the change of variables gives
`vol{v ∈ B(0, r) : e v ∈ A} ≤ 2 / (c |det A|) · vol_g A`. `Q = e(B̄(0, r))`, `L = 0`, variation
`0`. For `n = 0` the bound is `vol_g{e 0} > 0`, as in the parent's docstring.
*Size:* 60–100 lines over (Tu-3) and the Euclidean (Tu-4). -/
def RegularFrameConstTubeStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (e : EuclideanSpace ℝ (Fin n) → reg.R), RegularFrame reg e → FramedTube reg e e 0

/-- **Child (Tu-step): one chart step.** For every `p ∈ ℛ_X` and `δ > 0` there is a
neighbourhood `U` of `p` such that for `q, q' ∈ U`, every regular frame `e` at `q` and every
`η > 0` there are a regular frame `e'` at `q'` and a framed tube from `e` to `e'` of variation
`≤ (1 + δ) d(q, q') + η`.
*Source:* behind l.770 (route J457); clause 3 of Definition 2.15 (`d = d_g` on `ℛ_X`).
*Why true:* (Tu-1, local) take a chart `φ` at `p` and a convex chart ball `B(φ p, ρ)` on which
`(1 + δ)^{-1/2} |ξ|_{g(p)} ≤ |ξ|_g ≤ (1 + δ)^{1/2} |ξ|_{g(p)}`; let `U = φ⁻¹(B(φ p, ρ / 4))`
(shrunk in the `g(p)`-norm), so that `d_g(q, q') ≥ (1 + δ)^{-1/2} |φ q - φ q'|_{g(p)}` for
`q, q' ∈ U` (curves leaving `B(φ p, ρ)` are longer). (Tu-2) the chart segment
`x(s) = (1 - s) φ q + s φ q'` has `g`-length `≤ (1 + δ) d(q, q')`, and `Var(ι ∘ ·) ≤ g`-length.
(Tu-4) in `φ`, `φ(e v) = φ q + ψ(v)`, `ψ ∈ C¹` near `0`, `ψ(0) = 0`, `A = Dψ(0)` invertible
(chart transition of the regular frame); `σ_v(s) = φ⁻¹(x(s) + (1 - θ(s)) ψ(v) + θ(s) A v)` with
`θ` the affine ramp `0 → 1`; `e'(v) = φ⁻¹(φ q' + A v)` is a regular frame at `q'`. The
`s`-speed is `|x'| + |ψ(v) - A v| = |x'| + o(|v|)`, so the variation is `≤ (1 + δ) d(q, q') + η`
for `|v| < r` small; the `v`-derivative is `(1 - θ) Dψ(v) + θ A = A + o(1)`, so `v ↦ σ_v(s)` is
injective on `B(0, r)` with Jacobian `≥ |det A| / 2`, and (Tu-3) gives the tube bound. Lipschitz
from the bounded `s`-speed; `Q` the image of the compact `B̄(0, r) × [0, 1]`.
*Size:* 250–350 lines; split next into the generic Euclidean (Tu-4) (near-identity
interpolation: injectivity, Jacobian and pushforward bound), (Tu-3) (`vol_g ≥ c · Lebesgue` in a
chart) and the chart-comparison (Tu-1/2) lemma. -/
def RegularFrameStepStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (p : reg.R) (δ : ℝ),
    0 < δ → ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, ∀ e : EuclideanSpace ℝ (Fin n) → reg.R,
      RegularFrame reg e → e 0 = q → ∀ η : ℝ, 0 < η →
        ∃ e' : EuclideanSpace ℝ (Fin n) → reg.R, RegularFrame reg e' ∧ e' 0 = q' ∧
          FramedTube reg e e' (ENNReal.ofReal ((1 + δ) * dist (reg.ι q) (reg.ι q') + η))

/-! ## (Tu-frame) -/

/-- **(Tu-frame) proved.** `e v = φ⁻¹(φ p + v)` for `φ = extChartAt p`. -/
theorem regularFrameExists : RegularFrameExistsStatement := by
  intro n X _ reg p
  let e : EuclideanSpace ℝ (Fin n) → reg.R :=
    fun v => (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p + v)
  have he0 : e 0 = p := by simp [e]
  have hev : (fun v => extChartAt (𝓡 n) p (e v)) =ᶠ[𝓝 0]
      fun v => extChartAt (𝓡 n) p p + v := by
    have ht : (extChartAt (𝓡 n) p).target ∈ 𝓝 (extChartAt (𝓡 n) p p + 0) := by
      rw [add_zero]; exact extChartAt_target_mem_nhds p
    have hc : ContinuousAt (fun v : EuclideanSpace ℝ (Fin n) => extChartAt (𝓡 n) p p + v) 0 := by
      fun_prop
    filter_upwards [hc.preimage_mem_nhds ht] with v hv
    exact (extChartAt (𝓡 n) p).right_inv hv
  refine ⟨e, ⟨?_, ?_, ?_⟩, he0⟩
  · have hs : ContinuousAt (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p + 0) := by
      rw [add_zero]; exact continuousAt_extChartAt_symm p
    exact hs.comp (f := fun v => extChartAt (𝓡 n) p p + v) (by fun_prop)
  · rw [he0]
    exact (contDiffAt_const.add contDiffAt_id).congr_of_eventuallyEq hev
  · rw [he0, hev.fderiv_eq, fderiv_const_add, fderiv_fun_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

/-! ## Chain and glue -/

/-- **(Chain) proved.** From `a₀` with `P 0 a₀` and a step `P k a → ∃ a', P (k + 1) a' ∧ R k a a'`
there is a sequence `e` with `e 0 = a₀`, `P k (e k)` and `R k (e k) (e (k + 1))` for all `k`. -/
theorem exists_chain_of_step {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop) (a₀ : α)
    (h₀ : P 0 a₀) (hstep : ∀ k a, P k a → ∃ a', P (k + 1) a' ∧ R k a a') :
    ∃ e : ℕ → α, e 0 = a₀ ∧ ∀ k, P k (e k) ∧ R k (e k) (e (k + 1)) := by
  have : Nonempty α := ⟨a₀⟩
  choose! f hf using hstep
  let e : ℕ → α := fun k => Nat.rec a₀ (fun k a => f k a) k
  have he : ∀ k, P k (e k) := by
    intro k
    induction k with
    | zero => exact h₀
    | succ k ih => exact (hf k _ ih).1
  exact ⟨e, rfl, fun k => ⟨he k, (hf k _ (he k)).2⟩⟩

/-- **(Tu-chain) over (Tu-frame), (Tu-const), (Tu-step).** If `ℓ + η ≤ 0`, `γ` is constant and
the constant tube on a regular frame at `γ 0` does it (`N = 1`). Otherwise put `ℓ⁺ = max ℓ 0`,
`κ = min η (ℓ + η) > 0` (so `ℓ⁺ + κ ≤ ℓ + η`) and `δ = κ / (2 (ℓ⁺ + 1))`; cover `γ([0, 1])` by
the neighbourhoods of (Tu-step), take a Lebesgue number of their preimages in `[0, 1]` and
`1 / N` below it, vertices `p_k = γ(min (k / N) 1)`; the frames are built by (Tu-step) with
`η' = κ / (2 N)`, so `∑ Λ_k ≤ (1 + δ) ∑ d(p_k, p_{k+1}) + κ / 2 ≤ ℓ⁺ + κ`, using
`∑ d(p_k, p_{k+1}) ≤ Var(ι ∘ γ) ≤ ℓ⁺`. The end conditions are continuity of the end frames. -/
theorem regularCurveFramedChain_of_children (hframe : RegularFrameExistsStatement)
    (hconst : RegularFrameConstTubeStatement) (hstep : RegularFrameStepStatement) :
    RegularCurveFramedChainStatement := by
  intro n X _ reg γ ℓ η hγ hvar hη
  have hιc : Continuous reg.ι := reg.singular.isOpenEmbedding.continuous
  have hend : ∀ e : EuclideanSpace ℝ (Fin n) → reg.R, RegularFrame reg e →
      ∃ r > 0, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
        dist (reg.ι (e 0)) (reg.ι (e v)) < η := by
    intro e he
    have hc : ContinuousAt (reg.ι ∘ e) 0 := hιc.continuousAt.comp he.1
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.1 hc η hη
    exact ⟨r, hr, fun v hv => by rw [dist_comm]; exact h (mem_ball.1 hv)⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hκ : ℓ + η ≤ 0
  · -- `γ` is constant: one constant tube.
    have hV : eVariationOn (reg.ι ∘ γ) (Icc 0 1) = 0 :=
      le_antisymm (hvar.trans (ENNReal.ofReal_eq_zero.2 (by linarith)).le) zero_le
    have h01 : γ 1 = γ 0 := by
      have h := eVariationOn.edist_le (reg.ι ∘ γ) h1I h0I
      rw [hV, nonpos_iff_eq_zero, edist_eq_zero] at h
      exact reg.singular.isOpenEmbedding.injective h
    obtain ⟨e, he, he0⟩ := hframe reg (γ 0)
    obtain ⟨r, hr, hr'⟩ := hend e he
    refine ⟨1, fun _ => e, fun _ => 0, r, Nat.one_pos, hr, fun k _ => hconst reg e he, by simp,
      fun v hv => ?_⟩
    have h := hr' v hv
    rw [he0] at h
    exact ⟨h, by rw [h01]; exact h⟩
  · have hκ' : 0 < ℓ + η := not_le.1 hκ
    obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = max ℓ 0 := ⟨_, rfl⟩
    obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min η (ℓ + η) := ⟨_, rfl⟩
    have hκpos : 0 < κ := by rw [hκdef]; exact lt_min hη hκ'
    have hLpκ : Lp + κ ≤ ℓ + η := by
      rcases le_total ℓ 0 with h | h
      · rw [hLp, max_eq_right h, hκdef]; linarith [min_le_right η (ℓ + η)]
      · rw [hLp, max_eq_left h, hκdef]; linarith [min_le_left η (ℓ + η)]
    have hLp0 : 0 ≤ Lp := by rw [hLp]; exact le_max_right _ _
    have hℓLp : ℓ ≤ Lp := by rw [hLp]; exact le_max_left _ _
    have hL1 : Lp + 1 ≠ 0 := by linarith
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = κ / 2 / (Lp + 1) := ⟨_, rfl⟩
    have hδpos : 0 < δ := by rw [hδ]; exact div_pos (half_pos hκpos) (by linarith)
    have h2 : δ * (Lp + 1) = κ / 2 := by rw [hδ]; exact div_mul_cancel₀ _ hL1
    choose U hU hUstep using fun p => hstep reg p δ hδpos
    -- Lebesgue number of the preimages `γ⁻¹(U (γ s))` in `[0, 1]`.
    have hc : ∀ s ∈ Icc (0 : ℝ) 1, γ ⁻¹' U (γ s) ∈ 𝓝[Icc 0 1] s :=
      fun s hs => (hγ s hs).preimage_mem_nhdsWithin (hU (γ s))
    obtain ⟨V, hVu, hV⟩ := lebesgue_number_lemma_nhdsWithin isCompact_Icc hc
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hVu
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hNr : (0 : ℝ) < N := lt_trans (one_div_pos.2 hε) hN
    have hNpos : 0 < N := Nat.cast_pos.1 hNr
    have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
    let u : ℕ → ℝ := fun k => min ((k : ℝ) / N) 1
    have huI : ∀ k, u k ∈ Icc (0 : ℝ) 1 :=
      fun k => ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
    have hmono : Monotone u := fun a b hab => min_le_min (by gcongr) le_rfl
    have hu0 : u 0 = 0 := by
      simp only [u, Nat.cast_zero, zero_div]; exact min_eq_left zero_le_one
    have huN : u N = 1 := by simp only [u]; rw [div_self hN0, min_self]
    have hstepu : ∀ k, dist (u k) (u (k + 1)) < ε := by
      intro k
      rw [Real.dist_eq]
      refine (abs_min_sub_min_le_max _ _ _ _).trans_lt ?_
      rw [sub_self, abs_zero, max_lt_iff]
      refine ⟨?_, hε⟩
      rw [Nat.cast_succ, add_div, sub_add_cancel_left, abs_neg, abs_of_pos (one_div_pos.2 hNr),
        div_lt_iff₀ hNr]
      rw [div_lt_iff₀ hε] at hN
      linarith
    -- The vertices and their common neighbourhoods.
    let p : ℕ → reg.R := fun k => γ (u k)
    have hpU : ∀ k, ∃ y, p k ∈ U y ∧ p (k + 1) ∈ U y := by
      intro k
      obtain ⟨y, hy⟩ := hV (u k) (huI k)
      refine ⟨γ y, hy ⟨?_, huI k⟩, hy ⟨?_, huI (k + 1)⟩⟩
      · exact hεV (a := u k) (b := u k) (by rw [dist_self]; exact hε)
      · exact hεV (a := u k) (b := u (k + 1)) (hstepu k)
    -- The variation bound for the vertices.
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
        D = ∑ k ∈ Finset.range N, dist (reg.ι (p k)) (reg.ι (p (k + 1))) := ⟨_, rfl⟩
    have hD : D ≤ Lp := by
      have h := eVariationOn.sum_le (f := reg.ι ∘ γ) (n := N) hmono huI
      simp only [Function.comp_apply, edist_dist] at h
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at h
      have h' := (h.trans hvar).trans (ENNReal.ofReal_le_ofReal hℓLp)
      rw [ENNReal.ofReal_le_ofReal_iff hLp0] at h'
      rw [hDdef]
      exact (Finset.sum_congr rfl fun k _ => dist_comm _ _).trans_le h'
    have hD0 : 0 ≤ D := by rw [hDdef]; exact Finset.sum_nonneg fun _ _ => dist_nonneg
    obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = κ / 2 / N := ⟨_, rfl⟩
    have hη'pos : 0 < η' := by rw [hη']; exact div_pos (half_pos hκpos) hNr
    have h1 : η' * N = κ / 2 := by rw [hη']; exact div_mul_cancel₀ _ hN0
    let Λ : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal ((1 + δ) * dist (reg.ι (p k)) (reg.ι (p (k + 1))) + η')
    -- The frames.
    obtain ⟨e₀, he₀, he₀0⟩ := hframe reg (p 0)
    obtain ⟨e, -, he⟩ := exists_chain_of_step
      (fun k (a : EuclideanSpace ℝ (Fin n) → reg.R) => RegularFrame reg a ∧ a 0 = p k)
      (fun k a a' => FramedTube reg a a' (Λ k)) e₀ ⟨he₀, he₀0⟩ (fun k a ha => by
        obtain ⟨y, hy, hy'⟩ := hpU k
        obtain ⟨e', he', he'0, ht⟩ := hUstep y (p k) hy (p (k + 1)) hy' a ha.1 ha.2 η' hη'pos
        exact ⟨e', ⟨he', he'0⟩, ht⟩)
    obtain ⟨r₀, hr₀, hr₀'⟩ := hend (e 0) (he 0).1.1
    obtain ⟨r₁, hr₁, hr₁'⟩ := hend (e N) (he N).1.1
    refine ⟨N, e, Λ, min r₀ r₁, hNpos, lt_min hr₀ hr₁, fun k _ => (he k).2, ?_, fun v hv => ?_⟩
    · have hnn : ∀ k ∈ Finset.range N,
          0 ≤ (1 + δ) * dist (reg.ι (p k)) (reg.ι (p (k + 1))) + η' :=
        fun _ _ => add_nonneg (mul_nonneg (by linarith) dist_nonneg) hη'pos.le
      rw [← ENNReal.ofReal_sum_of_nonneg hnn]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← hDdef]
      nlinarith [mul_nonneg hδpos.le (sub_nonneg.2 hD)]
    · have hv₀ := hr₀' v (ball_subset_ball (min_le_left _ _) hv)
      have hv₁ := hr₁' v (ball_subset_ball (min_le_right _ _) hv)
      rw [(he 0).1.2] at hv₀
      rw [(he N).1.2] at hv₁
      simp only [p, hu0, huN] at hv₀ hv₁
      exact ⟨hv₀, hv₁⟩

/-- **(Tu-chain) over (Tu-const) and (Tu-step).** -/
theorem regularCurveFramedChain_of_constTube_step (hconst : RegularFrameConstTubeStatement)
    (hstep : RegularFrameStepStatement) : RegularCurveFramedChainStatement :=
  regularCurveFramedChain_of_children regularFrameExists hconst hstep

end RicciFlow.Bamler.Structure
