/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218FlatOfScalarZeroSplit

/-! # Child (F-1o) of box 2.18(e) `hflat`, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46, first sentence
(l.1144–1146), in the chart form `IsIsolatedOrbifold4`.

`IsolatedOrbifoldAlmostFlatStatement` (`Box218FlatOfScalarZeroSplit.lean`, frozen) is closed here
over four children about the orbifold chart `(Γ, h, r, π)` at a singular point `p`:

* (Fo-1) `OrbifoldLinearNormalisationStatement`: a `Γ`-invariant metric `h` gives a linear
  `T` (`= h(0)^{1/2}`) commuting with `Γ` with `|T v|² = h(0)(v, v)`;
* (Fo-2) `OrbifoldChartQuotientDistStatement`: `d(π a, π b) = min_γ d_h(a, γ b)` near `0`;
* (Fo-3) `RiemannianNearOriginComparisonStatement`: `d_h(a, b) = (1 ± ε) |T a - T b|` near `0`;
* (Fo-4) `OrbifoldChartCoverStatement`: `π(B(0, t))` is a neighbourhood of `p` for `t > 0`;

and the metric assembly (Fo-G) `quotientChartAlmostFlat`, proved here: with `π' = π ∘ T⁻¹`,
distortion `≤ 2 ε' ρ` and density error `≤ 3 ε' ρ` at scale `ρ`, `ε' = min(ε/4, 1/2)`.

*Linear normalisation.* `IsIsolatedOrbifold4` already takes `Γ ⊂ O(4)`. Then `γ` preserves
`h₀ = h(0)` and is Euclidean-orthogonal, so `γ` commutes with the `h₀`-operator `H` and with
`T = H^{1/2}`; hence `T Γ T⁻¹ = Γ` and the same `Γ` works for the frozen statement.

*Model.* `ℝ⁴/Γ` at `[0]`, `h` Euclidean, `π` the quotient map, `T = 1`: every child holds with
error `0` (`r₁ = s = ∞`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric DifferentialGeometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-- **An orbifold chart of `X` at `p`** (the second clause of `IsIsolatedOrbifold4`, verbatim
after `IsFreeFiniteO4 Γ`): a `Γ`-invariant smooth metric `h` on `ℝ⁴`, a radius `r > 0` and a map
`π`, continuous on `B(0, r)` with open image, `π 0 = p`, fibres the `Γ`-orbits, and a local
isometry from `h` away from `0`. -/
def IsOrbifoldChart4 {X : Type} [MetricSpace X] (p : X) (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴))
    (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ) (π : 𝔼⁴ → X) : Prop :=
  0 < r ∧
    (∀ γ ∈ Γ, ∀ x v w, h.inner (γ x) (γ v) (γ w) = h.inner x v w) ∧
    ContinuousOn π (ball 0 r) ∧ IsOpen (π '' ball 0 r) ∧ π 0 = p ∧
    (∀ a ∈ ball (0 : 𝔼⁴) r, ∀ b ∈ ball (0 : 𝔼⁴) r, π a = π b ↔ ∃ γ ∈ Γ, b = γ a) ∧
    ∀ a ∈ ball (0 : 𝔼⁴) r, a ≠ 0 → ∃ U ∈ 𝓝 a,
      ∀ b ∈ U, ∀ c ∈ U, edist (π b) (π c) = riemannianEDistOf h b c

/-! ## Children -/

/-- **Child (Fo-1): linear normalisation.** A smooth metric `h` on `ℝ⁴` invariant under
`Γ ⊂ O(4)` has a linear automorphism `T` of `ℝ⁴` commuting with every `γ ∈ Γ` with
`|T v|² = h(0)(v, v)`.
*Why true:* `γ 0 = 0`, so `γ` preserves `h₀ = h(0)`; let `H` be the positive-definite operator
with `⟪H v, w⟫ = h₀(v, w)`. Then `γᵀ H γ = H` and `γᵀ = γ⁻¹` give `H γ = γ H`, so `γ` commutes
with `T = H^{1/2}` (a polynomial in `H`), and `|T v|² = ⟪T² v, v⟫ = h₀(v, v)`.
*Model:* `h` Euclidean, `T = 1`.
*Size:* 60–120 lines (CFC square root, `Commute` with it). -/
def OrbifoldLinearNormalisationStatement : Prop :=
  ∀ (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴),
    (∀ γ ∈ Γ, ∀ x v w, h.inner (γ x) (γ v) (γ w) = h.inner x v w) →
      ∃ T : 𝔼⁴ ≃L[ℝ] 𝔼⁴, (∀ γ ∈ Γ, ∀ v, T (γ v) = γ (T v)) ∧
        ∀ v : 𝔼⁴, ‖T v‖ ^ 2 = h.inner 0 v v

/-- **Child (Fo-2): the quotient distance formula near the singular point.** For an orbifold
chart `(Γ, h, r, π)` at a singular point `p` of an isolated 4-orbifold singular space, there is
`r₁ > 0` with `d(π a, π b) = min_{γ ∈ Γ} d_h(a, γ b)` for `a, b ∈ B(0, r₁)`.
*Why true:* (`≤`) for `γ ∈ Γ`, `π b = π (γ b)`; an `h`-curve from `a` to `γ b` of length
`≤ d_h(a, γ b) + δ`, pushed off `0` (`4 ≥ 2`) and staying in `B(0, r)` for `r₁` small, is mapped
by the local isometry to an `X`-curve of the same length. (`≥`) `X` is a length space and
`d|_{ℛ_X} = d_{g_X}` (`SingularSpaceStructure.edist_eq`); a `g_X`-curve in `ℛ_X` from `π a` to
`π b` of length `≤ d(π a, π b) + δ` stays in `π(B(0, r)) ∖ {p}` (isolatedness, `r₁` small), over
which `π : B(0, r) ∖ 0 → π(B(0, r)) ∖ p` is a covering (free finite `Γ`, fibres the orbits, local
isometry); its lift from `a` ends at some `γ b` and has the same length, so
`d_h(a, γ b) ≤ d(π a, π b) + δ`. Points `a = 0` or `b = 0` follow by continuity.
*Model:* `ℝ⁴/Γ` with `h` Euclidean: `d([a], [b]) = min_γ |a - γ b|`.
*Size:* 300–500 lines (covering, path lifting, length comparison; split first). -/
def OrbifoldChartQuotientDistStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X),
    IsIsolatedOrbifold4 X (range reg.ι) → ∀ p : X, p ∉ range reg.ι →
    ∀ (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ)
      (π : 𝔼⁴ → X), IsFreeFiniteO4 Γ → IsOrbifoldChart4 p Γ h r π →
      ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ a ∈ ball (0 : 𝔼⁴) r₁, ∀ b ∈ ball (0 : 𝔼⁴) r₁,
        dist (π a) (π b) = ⨅ γ : Γ, (riemannianEDistOf h a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)).toReal

/-- **Child (Fo-3): a smooth metric is `(1 ± ε)`-Euclidean near a point.** If
`|T v|² = h(0)(v, v)`, then for every `ε > 0` there is `ρ₀ > 0` with
`|d_h(a, b) - |T a - T b|| ≤ ε |T a - T b|` for `a, b ∈ B(0, ρ₀)`.
*Why true:* `h` is continuous, so `(1 - ε)² h₀ ≤ h ≤ (1 + ε)² h₀` on `B(0, K ρ₀)`. The segment
gives `≤`. A `C¹` path from `a` to `b` either stays in `B(0, K ρ₀)`, with `h`-length
`≥ (1 - ε) |T a - T b|` (the `h₀`-length of a path is at least `|T a - T b|`), or leaves it, with
`h`-length `≥ (1 - ε) (K - 1) ρ₀ / ‖T⁻¹‖ ≥ 2 ‖T‖ ρ₀ ≥ |T a - T b|` for `K` large.
*Model:* `h` Euclidean, `T = 1`, error `0`.
*Size:* 150–250 lines. -/
def RiemannianNearOriginComparisonStatement : Prop :=
  ∀ (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (T : 𝔼⁴ ≃L[ℝ] 𝔼⁴),
    (∀ v : 𝔼⁴, ‖T v‖ ^ 2 = h.inner 0 v v) → ∀ ε : ℝ, 0 < ε → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ a ∈ ball (0 : 𝔼⁴) ρ₀, ∀ b ∈ ball (0 : 𝔼⁴) ρ₀,
        |(riemannianEDistOf h a b).toReal - dist (T a) (T b)| ≤ ε * dist (T a) (T b)

/-- **Child (Fo-4): the chart covers small balls about `p`.** For an orbifold chart
`(Γ, h, r, π)` at a singular point `p` of an isolated 4-orbifold singular space and every
`t > 0`, `π(B(0, t))` contains a ball `B(p, s)`.
*Why true:* `π` is an open map on `B(0, r)`: away from `0` it is an isometric embedding of small
`h`-balls into the 4-manifold `ℛ_X` (isolatedness, `SingularSpaceStructure.isOpenEmbedding`),
hence open by invariance of domain, or by the covering argument of (Fo-2): a point `y` with
`d(p, y) < s` is joined to `p` by a curve of length `< 2 s`, which lifts from `0` to a curve of
`h`-length `< 2 s`, ending in `B(0, t)` for `s` small.
*Model:* `ℝ⁴/Γ`: `π(B(0, t)) = B([0], t)`.
*Size:* 80–200 lines (shares the covering with (Fo-2)). -/
def OrbifoldChartCoverStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X),
    IsIsolatedOrbifold4 X (range reg.ι) → ∀ p : X, p ∉ range reg.ι →
    ∀ (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ)
      (π : 𝔼⁴ → X), IsFreeFiniteO4 Γ → IsOrbifoldChart4 p Γ h r π →
      ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ ∀ y ∈ ball p s, ∃ a ∈ ball (0 : 𝔼⁴) t, π a = y

/-! ## The metric assembly (Fo-G) -/

/-- Infima over a finite nonempty index set differ by at most a uniform bound on the terms. -/
theorem finite_iInf_abs_sub_le {ι : Type*} [Finite ι] [Nonempty ι] (f g : ι → ℝ) (δ : ℝ)
    (h : ∀ i, |f i - g i| ≤ δ) : |iInf f - iInf g| ≤ δ := by
  have hf : BddBelow (range f) := (Set.finite_range f).bddBelow
  have hg : BddBelow (range g) := (Set.finite_range g).bddBelow
  have h₁ : iInf f - δ ≤ iInf g := le_ciInf fun i => by
    have := ciInf_le hf i
    have := (abs_sub_le_iff.mp (h i)).1
    linarith
  have h₂ : iInf g - δ ≤ iInf f := le_ciInf fun i => by
    have := ciInf_le hg i
    have := (abs_sub_le_iff.mp (h i)).2
    linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **(Fo-G) Metric assembly.** Let `π : ℝ⁴ → X` with `π 0 = p`, a finite `Γ ⊂ O(4)`, a
function `D` and a linear `T` commuting with `Γ`, such that `d(π a, π b) = min_γ D(a, γ b)` on
`B(0, r₁)`, `π(B(0, t)) ⊇ B(p, s(t))` for every `t > 0`, and `D(a, b) = (1 ± ε) |T a - T b|` on
`B(0, ρ(ε))`. Then `X` is almost `ℝ⁴/Γ` at small scales about `p`, with charts `π ∘ T⁻¹`. -/
theorem quotientChartAlmostFlat {X : Type} [MetricSpace X] (p : X)
    (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) [Finite Γ] (π : 𝔼⁴ → X) (D : 𝔼⁴ → 𝔼⁴ → ℝ)
    (T : 𝔼⁴ ≃L[ℝ] 𝔼⁴) (r₁ : ℝ) (hπ0 : π 0 = p) (hr₁ : 0 < r₁)
    (hT : ∀ γ ∈ Γ, ∀ v, T (γ v) = γ (T v))
    (hdist : ∀ a ∈ ball (0 : 𝔼⁴) r₁, ∀ b ∈ ball (0 : 𝔼⁴) r₁,
      dist (π a) (π b) = ⨅ γ : Γ, D a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b))
    (hcover : ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ ∀ y ∈ ball p s, ∃ a ∈ ball (0 : 𝔼⁴) t, π a = y)
    (hcomp : ∀ ε : ℝ, 0 < ε → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ a ∈ ball (0 : 𝔼⁴) ρ₀,
      ∀ b ∈ ball (0 : 𝔼⁴) ρ₀, |D a b - dist (T a) (T b)| ≤ ε * dist (T a) (T b)) :
    IsInfinitesimallyFlat4 p Γ := by
  have : Nonempty Γ := ⟨1⟩
  have hT0 : ∀ (γ : Γ) (v : 𝔼⁴), T ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) v) = (γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) (T v) :=
    fun γ v => hT γ γ.2 v
  intro ε hε
  obtain ⟨ε', hε'pos, hε'4, hε'2⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε / 4 ∧ ε' ≤ 1 / 2 :=
    ⟨min (ε / 4) (1 / 2), lt_min (by positivity) (by norm_num), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨ρ₃, hρ₃, hc⟩ := hcomp ε' hε'pos
  have htpos : 0 < min r₁ ρ₃ := lt_min hr₁ hρ₃
  obtain ⟨s, hs, hsc⟩ := hcover (min r₁ ρ₃) htpos
  have hL : 0 < ‖(T.symm : 𝔼⁴ →L[ℝ] 𝔼⁴)‖ + 1 := by positivity
  refine ⟨min s (min r₁ ρ₃ / (‖(T.symm : 𝔼⁴ →L[ℝ] 𝔼⁴)‖ + 1)), lt_min hs (div_pos htpos hL),
    fun ρ hρ hρle => ?_⟩
  have hρs : ρ ≤ s := hρle.trans (min_le_left _ _)
  have hρt : ρ * (‖(T.symm : 𝔼⁴ →L[ℝ] 𝔼⁴)‖ + 1) ≤ min r₁ ρ₃ :=
    (le_div_iff₀ hL).1 (hρle.trans (min_le_right _ _))
  have hinv : ∀ a' : 𝔼⁴, ‖a'‖ < ρ → ‖T.symm a'‖ < min r₁ ρ₃ := by
    intro a' ha'
    calc ‖T.symm a'‖ ≤ ‖(T.symm : 𝔼⁴ →L[ℝ] 𝔼⁴)‖ * ‖a'‖ := (T.symm : 𝔼⁴ →L[ℝ] 𝔼⁴).le_opNorm a'
      _ ≤ (‖(T.symm : 𝔼⁴ →L[ℝ] 𝔼⁴)‖ + 1) * ‖a'‖ := by gcongr; linarith
      _ < (‖(T.symm : 𝔼⁴ →L[ℝ] 𝔼⁴)‖ + 1) * ρ := by gcongr
      _ ≤ min r₁ ρ₃ := by linarith
  refine ⟨π ∘ T.symm, by simp [hπ0], ?_, ?_⟩
  · -- density: `y = π a`, and `π' ((1 - ε') T a)` is within `3 ε' ρ` of it
    intro y hy
    obtain ⟨a, ha, rfl⟩ := hsc y (mem_ball.2 ((mem_ball.1 hy).trans_le hρs))
    have hat : ‖a‖ < min r₁ ρ₃ := mem_ball_zero_iff.1 ha
    have hat1 : ‖a‖ < r₁ := hat.trans_le (min_le_left _ _)
    have hat3 : ‖a‖ < ρ₃ := hat.trans_le (min_le_right _ _)
    have hc0 : 0 < 1 - ε' := by linarith
    have hca : ‖(1 - ε') • a‖ ≤ ‖a‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hlow : (1 - ε') * ‖T a‖ < ρ := by
      have hd0 := hdist 0 (mem_ball_self hr₁) a (mem_ball_zero_iff.2 hat1)
      rw [hπ0] at hd0
      have hinf : (1 - ε') * ‖T a‖ ≤ ⨅ γ : Γ, D 0 ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) a) := le_ciInf fun γ => by
        have hγa : ‖(γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) a‖ < ρ₃ := by rwa [LinearIsometryEquiv.norm_map]
        have key := hc 0 (mem_ball_self hρ₃) _ (mem_ball_zero_iff.2 hγa)
        rw [hT0, map_zero, dist_zero_left, LinearIsometryEquiv.norm_map] at key
        have := (abs_le.1 key).1
        linarith
      have := mem_ball.1 hy
      rw [dist_comm, hd0] at this
      linarith
    refine ⟨(1 - ε') • T a, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le]
      exact hlow
    · simp only [Function.comp_apply, map_smul, ContinuousLinearEquiv.symm_apply_apply]
      rw [hdist _ (mem_ball_zero_iff.2 (hca.trans_lt hat1)) a (mem_ball_zero_iff.2 hat1)]
      have h1a : ((1 : Γ) : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) a = a := by simp
      have hle : (⨅ γ : Γ, D ((1 - ε') • a) ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) a)) ≤ D ((1 - ε') • a) a := by
        have := ciInf_le (Set.finite_range
          (fun γ : Γ => D ((1 - ε') • a) ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) a))).bddBelow 1
        simpa only [h1a] using this
      have key := hc _ (mem_ball_zero_iff.2 (hca.trans_lt hat3)) a (mem_ball_zero_iff.2 hat3)
      have hdT : dist (T ((1 - ε') • a)) (T a) = ε' * ‖T a‖ := by
        rw [map_smul, dist_eq_norm, show (1 - ε') • T a - T a = (-ε') • T a by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε'pos]
      rw [hdT] at key
      have hup := (abs_le.1 key).2
      have hTa2 : ‖T a‖ ≤ 2 * ρ := by nlinarith [norm_nonneg (T a)]
      have h1 : ε' * ‖T a‖ ≤ ε' * (2 * ρ) := mul_le_mul_of_nonneg_left hTa2 hε'pos.le
      have h2 : ε' * (ε' * ‖T a‖) ≤ 1 / 2 * (ε' * (2 * ρ)) :=
        mul_le_mul hε'2 h1 (by positivity) (by norm_num)
      have h3 : ε' * ρ ≤ ε / 4 * ρ := mul_le_mul_of_nonneg_right hε'4 hρ.le
      have h4 : 0 ≤ ε * ρ := by positivity
      linarith
  · -- distortion: termwise `|D(a, γ b) - |a' - γ b'|| ≤ 2 ε' ρ`
    intro a' ha' b' hb'
    rw [mem_ball_zero_iff] at ha' hb'
    have ha := hinv a' ha'
    have hb := hinv b' hb'
    simp only [Function.comp_apply]
    rw [hdist _ (mem_ball_zero_iff.2 (ha.trans_le (min_le_left _ _))) _
      (mem_ball_zero_iff.2 (hb.trans_le (min_le_left _ _)))]
    have hγ : ∀ γ : Γ, |D (T.symm a') ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) (T.symm b')) -
        dist a' ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b')| ≤ 2 * ε' * ρ := by
      intro γ
      have hγb : ‖(γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) (T.symm b')‖ < min r₁ ρ₃ := by
        rwa [LinearIsometryEquiv.norm_map]
      have key := hc _ (mem_ball_zero_iff.2 (ha.trans_le (min_le_right _ _))) _
        (mem_ball_zero_iff.2 (hγb.trans_le (min_le_right _ _)))
      simp only [hT0, ContinuousLinearEquiv.apply_symm_apply] at key
      have hd : dist a' ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b') ≤ 2 * ρ := by
        calc dist a' ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b') ≤ ‖a'‖ + ‖(γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b'‖ := by
              rw [dist_eq_norm]; exact norm_sub_le _ _
          _ ≤ 2 * ρ := by rw [LinearIsometryEquiv.norm_map]; linarith
      calc _ ≤ ε' * dist a' ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b') := key
        _ ≤ ε' * (2 * ρ) := by gcongr
        _ = 2 * ε' * ρ := by ring
    refine (finite_iInf_abs_sub_le _ _ _ hγ).trans ?_
    have := mul_le_mul_of_nonneg_right hε'4 hρ.le
    nlinarith

/-! ## Glue -/

/-- **(F-1o) `IsolatedOrbifoldAlmostFlatStatement`** over (Fo-1) linear normalisation, (Fo-2) the
quotient distance formula, (Fo-3) the near-origin metric comparison and (Fo-4) the covering: take
the chart `(Γ, h, r, π)` at `p`, `T = h(0)^{1/2}` (Fo-1), and assemble with `π ∘ T⁻¹` (Fo-G). -/
theorem isolatedOrbifoldAlmostFlat_of_children (hlin : OrbifoldLinearNormalisationStatement)
    (hdist : OrbifoldChartQuotientDistStatement)
    (hcomp : RiemannianNearOriginComparisonStatement) (hcover : OrbifoldChartCoverStatement) :
    IsolatedOrbifoldAlmostFlatStatement := by
  intro X _ reg hiso p hp
  obtain ⟨Γ, hΓ, h, r, π, hchart⟩ := hiso.2 p hp
  have hch : IsOrbifoldChart4 p Γ h r π := hchart
  obtain ⟨T, hTΓ, hTh⟩ := hlin Γ h hch.2.1
  obtain ⟨r₁, hr₁, hd⟩ := hdist X reg hiso p hp Γ h r π hΓ hch
  have : Finite Γ := hΓ.1
  exact ⟨Γ, hΓ, quotientChartAlmostFlat p Γ π _ T r₁ hch.2.2.2.2.1 hr₁ hTΓ hd
    (hcover X reg hiso p hp Γ h r π hΓ hch) (hcomp h T hTh)⟩

end RicciFlow.Bamler.Structure
