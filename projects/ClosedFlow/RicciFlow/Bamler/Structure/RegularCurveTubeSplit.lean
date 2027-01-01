/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeRadialSweepTubeSplit

/-! # Box 2.18, (Tu-tube): the tube around a curve in `ℛ_X`, split over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 (route J457); clause 3
of Definition 2.15 (l.690–700). The target is (Tu-tube) `RegularCurveTubeStatement`
(`ConeRadialSweepTubeSplit.lean`, frozen).

The split separates the geometry (charts, polygon, junctions) from the bookkeeping of gluing
finitely many pieces. A *framed tube* `FramedTube reg e₀ e₁ Λ` is a family `σ_v`, `|v| < r`,
from the frame `e₀ v` to the frame `e₁ v` with all the clauses of (Tu-tube) (variation `≤ Λ`,
uniformly Lipschitz, in a compact set, tube bound). Since the end of one piece is exactly the
frame at which the next one starts, pieces concatenate without any matching argument: this
removes the parameter-matching problem from the glue. The chart transitions live inside the
pieces (the frame `e_{k+1}` is the linear frame of chart `k` at the vertex `p_{k+1}`, read in
chart `k + 1` as a `C¹` map with invertible derivative at `0`).

* (Tu-chain, child) `RegularCurveFramedChainStatement`: the geometric content, (Tu-1)–(Tu-4)
  of the docstring of `RegularCurveTubeStatement`: a finite chain of framed tubes of total
  variation bound `≤ ℓ + η` whose end frames are `η`-close to `γ 0`, `γ 1`.
* (Tu-concat, PROVED here) `framedTubeConcat`: two framed tubes with a common middle frame
  concatenate (reparametrise by `2s`, `2s - 1`; variations add).
* (Tu-tube over Tu-chain, PROVED here) `regularCurveTube_of_chain`.
* (Chain, PROVED here) `framedTube_chain`: induction over the chain.
* (Glue, PROVED here) `regularCurveTube_of_children`: restrict to `B = B(0, min r r')`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric Manifold
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Framed tubes -/

/-- **A framed tube from `e₀` to `e₁` of variation `≤ Λ`.** There are `r > 0`, curves
`σ_v : [0, 1] → ℛ_X` for `v ∈ B(0, r) ⊂ ℝⁿ`, a compact `Q ⊆ ℛ_X`, `L ≥ 0` and `C < ∞` with
`σ_v(0) = e₀(v)`, `σ_v(1) = e₁(v)`, `σ_v` continuous, `Var(ι ∘ σ_v) ≤ Λ`, `σ_v([0, 1]) ⊆ Q`,
`ι ∘ σ_v` `L`-Lipschitz, and `vol{v ∈ B(0, r) : σ_v(s) ∈ A} ≤ C vol_g A` for all
`s ∈ [0, 1]`, `A ⊆ ℛ_X`. -/
def FramedTube {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (e₀ e₁ : EuclideanSpace ℝ (Fin n) → reg.R) (Λ : ℝ≥0∞) : Prop :=
  ∃ (r : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ → reg.R) (Q : Set reg.R) (L : ℝ) (C : ℝ≥0∞),
    0 < r ∧ IsCompact Q ∧ 0 ≤ L ∧ C ≠ ⊤ ∧
    (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, σ v 0 = e₀ v ∧ σ v 1 = e₁ v ∧
      ContinuousOn (σ v) (Icc 0 1) ∧ eVariationOn (reg.ι ∘ σ v) (Icc 0 1) ≤ Λ) ∧
    (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ s ∈ Icc (0 : ℝ) 1, σ v s ∈ Q) ∧
    (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      dist (reg.ι (σ v s₁)) (reg.ι (σ v s₂)) ≤ L * |s₁ - s₂|) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ A : Set reg.R,
      volume {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r ∧ σ v s ∈ A} ≤
        C * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A)

/-! ## Children -/

/-- **Child (Tu-concat): framed tubes concatenate.** If `σ¹` is a framed tube from `e₀` to `e₁`
of variation `≤ Λ₁` (radius `r₁`) and `σ²` one from `e₁` to `e₂` of variation `≤ Λ₂` (radius
`r₂`), then `σ_v(s) = σ¹_v(2s)` for `s ≤ 1/2`, `σ²_v(2s - 1)` for `s ≥ 1/2` is a framed tube from
`e₀` to `e₂` of variation `≤ Λ₁ + Λ₂`.
*Why true:* radius `min r₁ r₂`; continuity at `1/2` from `σ¹_v(1) = e₁ v = σ²_v(0)`; variation
by `eVariationOn.Icc_add_Icc` at `1/2` and invariance under the monotone affine
reparametrisations (`eVariationOn.comp_eq_of_monotoneOn`); Lipschitz constant `2 max L₁ L₂`
(through `1/2` when `s₁ ≤ 1/2 ≤ s₂`); `Q = Q₁ ∪ Q₂`; tube constant `C₁ + C₂` (each set
`{v : σ_v(s) ∈ A}` is contained in the corresponding set for `σ¹` or `σ²` on the larger ball).
Generic, no geometry. Proved below (`framedTubeConcat`). -/
def FramedTubeConcatStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (e₀ e₁ e₂ : EuclideanSpace ℝ (Fin n) → reg.R) (Λ₁ Λ₂ : ℝ≥0∞),
    FramedTube reg e₀ e₁ Λ₁ → FramedTube reg e₁ e₂ Λ₂ → FramedTube reg e₀ e₂ (Λ₁ + Λ₂)

/-- **Child (Tu-chain): a finite chain of framed tubes along `γ`.** Let `γ : [0, 1] → ℛ_X` be
continuous with `Var(ι ∘ γ) ≤ ℓ`, and `η > 0`. There are `N ≥ 1`, frames `e_k : ℝⁿ → ℛ_X`
(`k ≤ N`), bounds `Λ_k` and `r > 0` with: framed tubes from `e_k` to `e_{k+1}` of variation
`≤ Λ_k` for `k < N`, `∑_{k<N} Λ_k ≤ ℓ + η`, and `d(γ 0, e_0 v), d(γ 1, e_N v) < η` for `|v| < r`.
*Source:* behind l.770 (route J457); clause 3 of Definition 2.15 (`d = d_g` on `ℛ_X`).
*Why true:* if `Var(ι ∘ γ) = 0` (in particular if `ℓ < 0`), `γ` is constant on `[0, 1]`; take
`N = 1`, `e_0 = e_1 = (v ↦ φ⁻¹(φ(γ 0) + v))` for a chart `φ` at `γ 0`, the constant family, and
`Λ_0 = 0`; the tube bound is (Tu-3) below (for `n = 0` it is `vol_g{γ 0} > 0`, clause 4, since
`ι` is an open embedding of a discrete `ℛ_X`). Otherwise `0 ≤ ℓ`, and:
(Tu-1) `γ([0, 1])` is compact in `ℛ_X`; cover it by finitely many chart balls `φ_k` on which
`(1 + δ)⁻¹ |dx|_{g(p)} ≤ |dx|_g ≤ (1 + δ) |dx|_{g(p)}` (uniform continuity of `g` in the chart),
with a Lebesgue number; take a partition `0 = s₀ < … < s_N = 1` fine for it.
(Tu-2) Vertices `p_k = γ(s_k)`; piece `k` runs in chart `k` along the chart segment from
`φ_k(p_k)` to `φ_k(p_{k+1})`; its `g`-length is `≤ (1 + δ)² d(p_k, p_{k+1})` since short
curves from `p_k` stay in the chart ball (`d = d_g`, clause 3), and
`∑ d(p_k, p_{k+1}) ≤ Var(ι ∘ γ) ≤ ℓ`.
(Tu-3) `vol_g = ρ dx` in a chart, `ρ ≥ c > 0` on compact chart pieces, so a chart translate
`v ↦ φ_k⁻¹(x + A v)` (`A` invertible) has tube constant `|det A|⁻¹ / c`.
(Tu-4) Frames: `e_k(v) = φ_{k-1}⁻¹(φ_{k-1}(p_k) + A_{k-1} v)` (linear in chart `k - 1`), read in
chart `k` as `φ_k(p_k) + ψ_k(v)`, `ψ_k ∈ C¹`, `ψ_k(0) = 0`, `A_k := Dψ_k(0)` invertible. Piece
`k` is `v ↦ φ_k⁻¹(x_k(s) + (1 - θ(s)) ψ_k(v) + θ(s) A_k v)` with `θ` rising from `0` to `1` on a
short initial window and `x_k` the chart segment; the `v`-derivative is `A_k + O(|v|)`, so for
`|v| < r_k` small the map is injective with Jacobian `≥ |det A_k| / 2` (tube bound by change of
variables and (Tu-3)), and the window costs length `O(r_k)`. Choosing `δ` and then the `r_k`
small gives `∑ Λ_k ≤ ℓ + η` and the end conditions. Lipschitz: bounded `s`-speed on compact
pieces; `Q`: image of a compact parameter set.
*Size:* 300–400 lines; split next along (Tu-1)–(Tu-4) (the Euclidean core of (Tu-4), the
near-identity interpolation, is a separate generic lemma). -/
def RegularCurveFramedChainStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (γ : ℝ → reg.R) (ℓ η : ℝ),
    ContinuousOn γ (Icc 0 1) → eVariationOn (reg.ι ∘ γ) (Icc 0 1) ≤ ENNReal.ofReal ℓ → 0 < η →
    ∃ (N : ℕ) (e : ℕ → EuclideanSpace ℝ (Fin n) → reg.R) (Λ : ℕ → ℝ≥0∞) (r : ℝ),
      0 < N ∧ 0 < r ∧ (∀ k < N, FramedTube reg (e k) (e (k + 1)) (Λ k)) ∧
      ∑ k ∈ Finset.range N, Λ k ≤ ENNReal.ofReal (ℓ + η) ∧
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
        dist (reg.ι (γ 0)) (reg.ι (e 0 v)) < η ∧ dist (reg.ι (γ 1)) (reg.ι (e N v)) < η

/-! ## (Tu-concat) -/

/-- **(Tu-concat) proved.** Run `σ¹_v(2s)` on `[0, 1/2]` and `σ²_v(2s - 1)` on `[1/2, 1]`
(they agree at `1/2`, both being `e₁ v`), on the ball of radius `min r₁ r₂`; `Q = Q₁ ∪ Q₂`,
Lipschitz constant `2 max L₁ L₂`, tube constant `C₁ + C₂`, variation additive at `1/2`. -/
theorem framedTubeConcat : FramedTubeConcatStatement := by
  intro n X _ reg e₀ e₁ e₂ Λ₁ Λ₂ h₁ h₂
  obtain ⟨r₁, σ₁, Q₁, L₁, C₁, hr₁, hQ₁, hL₁, hC₁, hσ₁, hσQ₁, hσL₁, hvol₁⟩ := h₁
  obtain ⟨r₂, σ₂, Q₂, L₂, C₂, hr₂, hQ₂, hL₂, hC₂, hσ₂, hσQ₂, hσL₂, hvol₂⟩ := h₂
  have hb₁ : ball (0 : EuclideanSpace ℝ (Fin n)) (min r₁ r₂) ⊆ ball 0 r₁ :=
    ball_subset_ball (min_le_left _ _)
  have hb₂ : ball (0 : EuclideanSpace ℝ (Fin n)) (min r₁ r₂) ⊆ ball 0 r₂ :=
    ball_subset_ball (min_le_right _ _)
  let σ : EuclideanSpace ℝ (Fin n) → ℝ → reg.R := fun v s =>
    if s ≤ 1 / 2 then σ₁ v (2 * s) else σ₂ v (2 * s - 1)
  have hlo : ∀ v s, s ≤ 1 / 2 → σ v s = σ₁ v (2 * s) := fun v s hs => ite_eq_left hs
  have hhi : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (min r₁ r₂), ∀ s, 1 / 2 ≤ s →
      σ v s = σ₂ v (2 * s - 1) := by
    intro v hv s hs
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [hlo v _ le_rfl, h1, sub_self, (hσ₁ v (hb₁ hv)).2.1, (hσ₂ v (hb₂ hv)).1]
    · exact ite_eq_right (not_le.2 hs')
  have hM : 0 ≤ max L₁ L₂ := le_max_of_le_left hL₁
  refine ⟨min r₁ r₂, σ, Q₁ ∪ Q₂, 2 * max L₁ L₂, C₁ + C₂, lt_min hr₁ hr₂, hQ₁.union hQ₂,
    mul_nonneg zero_le_two hM, ENNReal.add_ne_top.2 ⟨hC₁, hC₂⟩, fun v hv => ?_,
    fun v hv s hs => ?_, fun v hv s₁ hs₁ s₂ hs₂ => ?_, fun s hs A => ?_⟩
  · obtain ⟨h₁0, -, h₁c, h₁V⟩ := hσ₁ v (hb₁ hv)
    obtain ⟨-, h₂1, h₂c, h₂V⟩ := hσ₂ v (hb₂ hv)
    have heq₁ : EqOn (σ v) (σ₁ v ∘ fun s => 2 * s) (Icc 0 (1 / 2)) := fun s hs => hlo v s hs.2
    have heq₂ : EqOn (σ v) (σ₂ v ∘ fun s => 2 * s - 1) (Icc (1 / 2) 1) :=
      fun s hs => hhi v hv s hs.1
    have hm₁ : MapsTo (fun s : ℝ => 2 * s) (Icc 0 (1 / 2)) (Icc 0 1) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hm₂ : MapsTo (fun s : ℝ => 2 * s - 1) (Icc (1 / 2) 1) (Icc 0 1) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsplit : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    refine ⟨by rw [hlo v 0 (by norm_num), mul_zero, h₁0], by
      rw [hhi v hv 1 (by norm_num), h1, h₂1], ?_, ?_⟩
    · rw [hsplit]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (h₁c.comp (by fun_prop) hm₁).congr heq₁
      · exact (h₂c.comp (by fun_prop) hm₂).congr heq₂
    · have hadd := eVariationOn.Icc_add_Icc (reg.ι ∘ σ v) (s := univ) (a := 0) (b := 1 / 2)
        (c := 1) (by norm_num) (by norm_num) (mem_univ _)
      simp only [univ_inter] at hadd
      rw [← hadd]
      refine add_le_add ?_ ?_
      · calc eVariationOn (reg.ι ∘ σ v) (Icc 0 (1 / 2))
            = eVariationOn ((reg.ι ∘ σ₁ v) ∘ fun s => 2 * s) (Icc 0 (1 / 2)) :=
              eVariationOn.eq_of_eqOn fun s hs => congrArg reg.ι (heq₁ hs)
          _ ≤ eVariationOn (reg.ι ∘ σ₁ v) (Icc 0 1) :=
              eVariationOn.comp_le_of_monotoneOn _ _
                (fun a _ b _ hab => mul_le_mul_of_nonneg_left hab (by norm_num)) hm₁
          _ ≤ Λ₁ := h₁V
      · calc eVariationOn (reg.ι ∘ σ v) (Icc (1 / 2) 1)
            = eVariationOn ((reg.ι ∘ σ₂ v) ∘ fun s => 2 * s - 1) (Icc (1 / 2) 1) :=
              eVariationOn.eq_of_eqOn fun s hs => congrArg reg.ι (heq₂ hs)
          _ ≤ eVariationOn (reg.ι ∘ σ₂ v) (Icc 0 1) :=
              eVariationOn.comp_le_of_monotoneOn _ _
                (fun a _ b _ hab =>
                  sub_le_sub_right (mul_le_mul_of_nonneg_left hab (by norm_num)) 1) hm₂
          _ ≤ Λ₂ := h₂V
  · by_cases h : s ≤ 1 / 2
    · rw [hlo v s h]
      exact Or.inl (hσQ₁ v (hb₁ hv) _ ⟨by linarith [hs.1], by linarith⟩)
    · rw [hhi v hv s (not_le.1 h).le]
      exact Or.inr (hσQ₂ v (hb₂ hv) _ ⟨by linarith, by linarith [hs.2]⟩)
  · have L1 := le_max_left L₁ L₂
    have L2 := le_max_right L₁ L₂
    have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        dist (reg.ι (σ v a)) (reg.ι (σ v b)) ≤ 2 * max L₁ L₂ * (b - a) := by
      intro a ha b hb hab
      by_cases hb' : b ≤ 1 / 2
      · rw [hlo v a (hab.trans hb'), hlo v b hb']
        have h := hσL₁ v (hb₁ hv) (2 * a) ⟨by linarith [ha.1], by linarith⟩ (2 * b)
          ⟨by linarith [ha.1], by linarith⟩
        rw [abs_of_nonpos (by linarith)] at h
        have : L₁ * -(2 * a - 2 * b) ≤ max L₁ L₂ * -(2 * a - 2 * b) :=
          mul_le_mul_of_nonneg_right L1 (by linarith)
        linarith
      · by_cases ha' : 1 / 2 ≤ a
        · rw [hhi v hv a ha', hhi v hv b (by linarith)]
          have h := hσL₂ v (hb₂ hv) (2 * a - 1) ⟨by linarith, by linarith [hb.2]⟩ (2 * b - 1)
            ⟨by linarith, by linarith [hb.2]⟩
          rw [abs_of_nonpos (by linarith)] at h
          have : L₂ * -(2 * a - 1 - (2 * b - 1)) ≤ max L₁ L₂ * -(2 * a - 1 - (2 * b - 1)) :=
            mul_le_mul_of_nonneg_right L2 (by linarith)
          linarith
        · push Not at hb' ha'
          rw [hlo v a ha'.le, hhi v hv b hb'.le]
          have h1 := hσL₁ v (hb₁ hv) (2 * a) ⟨by linarith [ha.1], by linarith⟩ 1
            ⟨zero_le_one, le_rfl⟩
          have h2 := hσL₂ v (hb₂ hv) 0 ⟨le_rfl, zero_le_one⟩ (2 * b - 1)
            ⟨by linarith, by linarith [hb.2]⟩
          rw [(hσ₁ v (hb₁ hv)).2.1, ← (hσ₂ v (hb₂ hv)).1, abs_of_nonpos (by linarith)] at h1
          rw [abs_of_nonpos (by linarith)] at h2
          have htri := dist_triangle (reg.ι (σ₁ v (2 * a))) (reg.ι (σ₂ v 0))
            (reg.ι (σ₂ v (2 * b - 1)))
          have e1 : L₁ * -(2 * a - 1) ≤ max L₁ L₂ * -(2 * a - 1) :=
            mul_le_mul_of_nonneg_right L1 (by linarith)
          have e2 : L₂ * -(0 - (2 * b - 1)) ≤ max L₁ L₂ * -(0 - (2 * b - 1)) :=
            mul_le_mul_of_nonneg_right L2 (by linarith)
          linarith
    rcases le_total s₁ s₂ with h | h
    · rw [abs_of_nonpos (by linarith)]
      linarith [key s₁ hs₁ s₂ hs₂ h]
    · rw [dist_comm, abs_of_nonneg (by linarith)]
      linarith [key s₂ hs₂ s₁ hs₁ h]
  · by_cases h : s ≤ 1 / 2
    · calc volume {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (min r₁ r₂) ∧ σ v s ∈ A}
          ≤ volume {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ∧ σ₁ v (2 * s) ∈ A} := by
            refine measure_mono ?_
            intro v hv
            exact ⟨hb₁ hv.1, by rw [← hlo v s h]; exact hv.2⟩
        _ ≤ C₁ * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A :=
            hvol₁ _ ⟨by linarith [hs.1], by linarith⟩ A
        _ ≤ (C₁ + C₂) * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A := by
            rw [add_mul]; exact le_self_add
    · calc volume {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (min r₁ r₂) ∧ σ v s ∈ A}
          ≤ volume {v | v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ ∧ σ₂ v (2 * s - 1) ∈ A} := by
            refine measure_mono ?_
            intro v hv
            exact ⟨hb₂ hv.1, by rw [← hhi v hv.1 s (not_le.1 h).le]; exact hv.2⟩
        _ ≤ C₂ * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A :=
            hvol₂ _ ⟨by linarith, by linarith [hs.2]⟩ A
        _ ≤ (C₁ + C₂) * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A := by
            rw [add_mul]; exact le_add_self

/-! ## Chain and glue -/

/-- **(Chain) proved.** A chain of `N ≥ 1` framed tubes concatenates (by induction, using
(Tu-concat)) to a framed tube from the first frame to the last, of variation `≤ ∑ Λ_k`. -/
theorem framedTube_chain (hconcat : FramedTubeConcatStatement) {n : ℕ} {X : Type}
    [MetricSpace X] (reg : SingularSpaceData n X) (e : ℕ → EuclideanSpace ℝ (Fin n) → reg.R)
    (Λ : ℕ → ℝ≥0∞) : ∀ N : ℕ, 0 < N → (∀ k < N, FramedTube reg (e k) (e (k + 1)) (Λ k)) →
      FramedTube reg (e 0) (e N) (∑ k ∈ Finset.range N, Λ k) := by
  intro N
  induction N with
  | zero => exact fun h => absurd h (lt_irrefl 0)
  | succ m ih =>
    intro _ h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using h 0 Nat.zero_lt_one
    · rw [Finset.sum_range_succ]
      exact hconcat reg _ _ _ _ _ (ih hm fun k hk => h k (by omega)) (h m (by omega))

/-- **(Tu-tube) from (Tu-chain) and (Tu-concat).** Concatenate the chain into one framed tube
from `e_0` to `e_N` and restrict it to `B = B(0, min r r')`, which has positive volume; the end
frames are `η`-close to `γ 0`, `γ 1` and the variation bound is `∑ Λ_k ≤ ℓ + η`. -/
theorem regularCurveTube_of_children (hchain : RegularCurveFramedChainStatement)
    (hconcat : FramedTubeConcatStatement) : RegularCurveTubeStatement := by
  intro n X _ reg γ ℓ η hγ hvar hη
  obtain ⟨N, e, Λ, r, hN, hr, hpieces, hsum, hend⟩ := hchain reg γ ℓ η hγ hvar hη
  obtain ⟨r', σ, Q, L, C, hr', hQ, hL, hC, hσ, hσQ, hσL, hσvol⟩ :=
    framedTube_chain hconcat reg e Λ N hN hpieces
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (min r r') ⊆ ball 0 r' :=
    ball_subset_ball (min_le_right _ _)
  refine ⟨σ, ball 0 (min r r'), Q, L, C, (measure_ball_pos volume _ (lt_min hr hr')).ne', hQ,
    hL, hC, fun v hv => ?_, fun v hv => hσQ v (hsub hv), fun v hv => hσL v (hsub hv),
    fun s hs A => ?_⟩
  · obtain ⟨h0, h1, hc, hV⟩ := hσ v (hsub hv)
    obtain ⟨d0, d1⟩ := hend v (ball_subset_ball (min_le_left r r') hv)
    rw [h0, h1]
    exact ⟨hc, d0, d1, hV.trans hsum⟩
  · refine le_trans (measure_mono ?_) (hσvol s hs A)
    exact fun v hv => ⟨hsub hv.1, hv.2⟩

/-- **(Tu-tube) over (Tu-chain) alone.** -/
theorem regularCurveTube_of_chain (hchain : RegularCurveFramedChainStatement) :
    RegularCurveTubeStatement :=
  regularCurveTube_of_children hchain framedTubeConcat

end RicciFlow.Bamler.Structure
