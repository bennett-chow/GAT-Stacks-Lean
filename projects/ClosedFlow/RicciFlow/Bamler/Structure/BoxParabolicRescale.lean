/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxFiniteWindowShared

/-! # Finite `T_∞ ≤ 1`: one shared parabolic rescaling for the 2.16′ and 2.18 rescale residues

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the setting of Subsection 2.3 (l.640–671,
`T_∞ ∈ (0, ∞]`, (2.13) at `τ₀`), Theorems 2.16 and 2.18 (l.711–762), and the parabolic rescaling
of metric flows (Bamler II, Lemma 3.4; `𝔽`-convergence commutes with it).

`LimitRow.tolerance ∈ (0, 1)` forces windows longer than `1`, so the window residues
`Box216StarWindowStatement` / `Box218SolitonWindowStatement` need `1 < T_∞`. The rescaling
residues `Box216StarRescaleStatement` / `Box218SolitonRescaleStatement` reduce `T_∞ < ∞` to
`1 < T_∞ < ∞`. Both reductions are one parabolic rescaling: with the time factor
`c = λ² = 2 / T_∞`, a limit setting with `T_∞` becomes one with `T'_∞ = c T_∞ = 2`.

## The shared statement

`NoncollapsedRFLimitParabolicRescaleStatement n`: for `c > 0`, the rescaled setting
`L' : NoncollapsedRFLimit n Y₀ (c τ₀) (c T_∞)` exists and transports the four quantities the
two boxes read: Ricci-flatness of `ℛ`, the final Nash entropy `𝒩_{x_∞}`, the static
identification `Box216Star` (back from `L'` to `L`), and the metric soliton property (back from
`L'` to `L`).

## Closers (this file)

* `box216StarRescale_of_parabolicRescale`: `Box216StarRescaleStatement` ⇐ shared.
* `box218SolitonRescale_of_parabolicRescale`: `Box218SolitonRescaleStatement` ⇐ shared.
* `box216FiniteStar_of_shared_parabolic`, `box218SolitonFinite_of_shared_parabolic`: `hFinStar`
  and `hfin` ⇐ the shared window bridge + the window residue + shared rescaling.
* `noncollapsedRFLimitParabolicRescale_of_children`: shared ⇐ (R1) existence of the rescaled
  setting with a parabolic identification of the limits + (R2) transport of the four
  quantities through such an identification.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The shared rescaling statement -/

/-- **Shared: parabolic rescaling of a noncollapsed limit setting.** For `c = λ² > 0` there is a
limit setting `L'` with lifespans `c T_∞`, scale `c τ₀` and the same `Y₀`, such that
(i) `Ric = 0` on `ℛ` of `L` gives `Ric = 0` on `ℛ` of `L'`; (ii) `𝒩'_{x_∞}(c τ) = 𝒩_{x_∞}(τ)`
for `τ ∈ (0, T_∞)`; (iii) a `Box216Star L'` gives a `Box216Star L`; (iv) if `(𝒳'_{<0}, μ'_∞)`
is a metric soliton then so is `(𝒳_{<0}, μ_∞)`.

In TeX: $g'_{i,t} = c\, g_{i, t/c}$ on $(-cT_i, 0)$, $K'_i(x,t;y,s) = c^{-n/2} K_i(x,t/c;y,s/c)$,
$\mu'_{i,t} = \mu_{i,t/c}$; then $\mathcal N'_{(\mu'_i)}(c\tau) = \mathcal N_{(\mu_i)}(\tau)$,
$T'_i = cT_i \to cT_\infty$, and the limit is $(\mathcal X^{*})^{\sqrt c, 0}$ with $\mu'_{\infty,t}
= \mu_{\infty, t/c}$.

*Why true:* the rows rescale as above: `∂_t g' = -2 Ric(g')` (`Ric` is scale invariant), `K'` is
the heat kernel of `g'` (`dg'_s = c^{n/2} dg_{s/c}`), `μ'_i` is a conjugate heat flow with
`Var(μ'_{i,t}) = c Var(μ_{i,t/c}) → 0`, and (2.13) holds at `c τ₀` with the same `Y₀` (the Nash
entropy is scale invariant: `-log K' - (n/2) log(4π c τ) = -log K - (n/2) log(4π τ)`). The limit
pair is `L.limit.parabolicRescale √c 0` (times `(-c T_∞, 0)`), still fully defined, future
continuous and `H_n`-concentrated; the correspondence is `C.parabolicRescale` and `𝔽`-distances
scale by `√c` on rescaled compact intervals (Bamler II), so the rows converge. The regular charts
of the rescaled flow are those of `L` with `g'_s = c g_{s/c}`, which gives (i) and, through the
regular-part heat kernel `K' = c^{-n/2} K`, (ii). (iii): from `(X', d', Sm', ℛ*', g')` take
`X = (X', c^{-1/2} d')`, `φ_t = φ'_{ct}`, model measures at `τ` those of `Sm'` at `c τ`,
`ℛ*_X = ℛ*'`, `g_X = c⁻¹ g'`. (iv): `φ_t = φ'_{ct}` with `X = (X', c^{-1/2} d')` (the factor
`√|t|` is compatible) and the same model measures (`log(s/t)` is scale invariant).
*Size:* (R1) construction of the rescaled rows, kernels, conjugate flows and the convergence,
400–700 lines; (R2) the four transports, 300–500 lines. -/
def NoncollapsedRFLimitParabolicRescaleStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (c : ℝ), 0 < c →
    ∃ L' : NoncollapsedRFLimit n Y₀ (c * τ₀) (ENNReal.ofReal c * Tinf),
      (L.regSpacetime.IsRicciFlat → L'.regSpacetime.IsRicciFlat) ∧
      (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L'.limitNash (c * τ) = L.limitNash τ) ∧
      (Box216Star L' → Nonempty (Box216Star L)) ∧
      (IsMetricSoliton L'.flow L'.limit.conjugate → IsMetricSoliton L.flow L.limit.conjugate)

/-! ## Closers -/

/-- `0 < T_∞.toReal` for `T_∞ < ∞`. -/
theorem NoncollapsedRFLimit.toReal_Tinf_pos {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (hT : Tinf ≠ ⊤) : 0 < Tinf.toReal :=
  ENNReal.toReal_pos L.Tinf_pos.ne' hT

/-- With `c = 2 / T_∞`, the rescaled lifespan is `2`. -/
theorem ofReal_two_div_mul {Tinf : ℝ≥0∞} (hT : Tinf ≠ ⊤) (hpos : 0 < Tinf.toReal) :
    ENNReal.ofReal (2 / Tinf.toReal) * Tinf = ENNReal.ofReal 2 := by
  calc ENNReal.ofReal (2 / Tinf.toReal) * Tinf
      = ENNReal.ofReal (2 / Tinf.toReal) * ENNReal.ofReal Tinf.toReal := by
        rw [ENNReal.ofReal_toReal hT]
    _ = ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hpos.ne']

/-- `T'_∞ = 2` satisfies the window hypotheses `T'_∞ ≠ ⊤` and `1 < T'_∞`. -/
theorem ofReal_two_window : ENNReal.ofReal 2 ≠ ⊤ ∧ 1 < (ENNReal.ofReal 2).toReal :=
  ⟨ENNReal.ofReal_ne_top, by rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num⟩

/-- **`Box216StarRescaleStatement` from the shared rescaling**: rescale by `c = 2 / T_∞` to
`T'_∞ = 2`, apply the `1 < T_∞` case to `L'` (Ricci-flatness transported by (i)), and bring the
static identification back by (iii). -/
theorem box216StarRescale_of_parabolicRescale
    (hpar : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitParabolicRescaleStatement n) :
    Box216StarRescaleStatement := by
  intro hbig n _ Y₀ τ₀ Tinf L hT hRic
  have hpos := L.toReal_Tinf_pos hT
  obtain ⟨L', hRic', -, hstar, -⟩ :=
    hpar n Y₀ τ₀ Tinf L (2 / Tinf.toReal) (by positivity)
  have hT' := ofReal_two_div_mul hT hpos
  obtain ⟨S⟩ := hbig L' (by rw [hT']; exact ofReal_two_window.1)
    (by rw [hT']; exact ofReal_two_window.2) (hRic' hRic)
  exact hstar S

/-- **`Box218SolitonRescaleStatement` from the shared rescaling**: rescale by `c = 2 / T_∞`;
`𝒩'_{x_∞}(τ') = 𝒩_{x_∞}(τ' / c) = W` for `τ' ∈ (0, 2)` by (ii); apply the `1 < T_∞` case to
`L'` and bring the soliton back by (iv). -/
theorem box218SolitonRescale_of_parabolicRescale
    (hpar : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitParabolicRescaleStatement n) :
    Box218SolitonRescaleStatement := by
  intro hbig n _ Y₀ τ₀ Tinf L W hT hW
  have hpos := L.toReal_Tinf_pos hT
  have hc0 : 0 < 2 / Tinf.toReal := by positivity
  obtain ⟨L', -, hN, -, hsol⟩ := hpar n Y₀ τ₀ Tinf L (2 / Tinf.toReal) hc0
  have hT' := ofReal_two_div_mul hT hpos
  refine hsol (hbig L' W (by rw [hT']; exact ofReal_two_window.1)
    (by rw [hT']; exact ofReal_two_window.2) ?_)
  intro τ hτ hτT
  rw [hT'] at hτT
  have hτ2 : τ < 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hτT
  have hτc : τ / (2 / Tinf.toReal) < Tinf.toReal := by
    rw [div_div_eq_mul_div, div_lt_iff₀ two_pos]
    nlinarith
  have hτc' : ENNReal.ofReal (τ / (2 / Tinf.toReal)) < Tinf := by
    calc ENNReal.ofReal (τ / (2 / Tinf.toReal)) < ENNReal.ofReal Tinf.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hτc
      _ = Tinf := ENNReal.ofReal_toReal hT
  calc L'.limitNash τ = L'.limitNash (2 / Tinf.toReal * (τ / (2 / Tinf.toReal))) := by
        rw [mul_div_cancel₀ τ hc0.ne']
    _ = L.limitNash (τ / (2 / Tinf.toReal)) := hN _ (div_pos hτ hc0) hτc'
    _ = W := hW _ (div_pos hτ hc0) hτc'

/-- **`hFinStar` from the shared window bridge, the window residue and the shared rescaling.** -/
theorem box216FiniteStar_of_shared_parabolic
    (hsh : ∀ (n : ℕ) [NeZero n], BoxFiniteWindowSharedStatement n)
    (hwin : Box216StarWindowStatement)
    (hpar : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitParabolicRescaleStatement n) :
    Box216FiniteStarStatement :=
  box216FiniteStar_of_shared hsh hwin (box216StarRescale_of_parabolicRescale hpar)

/-- **`hfin` (2.18, 2.18(e)) from the shared window bridge, the window residue and the shared
rescaling.** -/
theorem box218SolitonFinite_of_shared_parabolic
    (hsh : ∀ (n : ℕ) [NeZero n], BoxFiniteWindowSharedStatement n)
    (hwin : Box218SolitonWindowStatement)
    (hpar : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitParabolicRescaleStatement n) :
    Box218SolitonFiniteStatement :=
  box218SolitonFinite_of_shared hsh hwin (box218SolitonRescale_of_parabolicRescale hpar)

/-! ## Children of the shared rescaling -/

/-- **A parabolic identification of `L'` with `L` at scale `λ`**: the times of `L'` lie in those
of `L.limit.parabolicRescale λ 0` (`(-λ² T_∞, 0)`), and a flow isometry over `L'.limit.times`
from `𝒳'_{<0}` to the rescaled `𝒳_{<0}` carries `μ'_∞` to the rescaled `μ_∞`. -/
structure ParabolicRescaleIdentification {n : ℕ} [NeZero n] {Y₀ τ₀ Y₀' τ₀' : ℝ}
    {Tinf Tinf' : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (L' : NoncollapsedRFLimit n Y₀' τ₀' Tinf') (lam : ℝ≥0) [NeZero lam] where
  /-- `(-T'_∞, 0) ⊆ (-λ² T_∞, 0)`. -/
  subset_rescale : L'.limit.times ⊆ (L.limit.parabolicRescale lam 0).times
  /-- The flow isometry over `L'.limit.times`. -/
  iso : FlowIsometryOver L'.flow (L.limit.parabolicRescale lam 0).flow subset_rfl subset_rescale
  /-- It carries `μ'_∞` to the rescaled `μ_∞`. -/
  map_probability : ∀ t : L'.limit.times,
    ((L'.limit.conjugate.probability t : Measure (L'.flow.Slice t)).map (iso.slice t)) =
      ((L.limit.parabolicRescale lam 0).conjugate.probability ⟨t, subset_rescale t.2⟩ :
        Measure ((L.limit.parabolicRescale lam 0).flow.Slice ⟨t, subset_rescale t.2⟩))

/-- **Child (R1): the rescaled setting exists.** For `λ > 0` there is a limit setting `L'` with
lifespans `λ² T_∞`, scale `λ² τ₀` and the same `Y₀`, parabolically identified with `L`.
*Why true:* rows `g'_{i,t} = λ² g_{i, λ⁻² t}` on `(-λ² T_i, 0)`, kernels
`K'_i = λ^{-n} K_i(·, λ⁻² ·; ·, λ⁻² ·)`, conjugate flows `μ'_{i,t} = μ_{i, λ⁻² t}`; Ricci flow
equation, heat kernel property, `Var → 0`, (2.13) at `λ² τ₀` (scale invariance of `𝒩`) and
`T'_i → λ² T_∞` are direct. The limit pair is `L.limit.parabolicRescale λ 0` transported to the
equal time set `limitTimes (λ² T_∞)`, the correspondence `C.parabolicRescale λ`; `𝔽`-distances
of rescaled pairs over rescaled compact intervals are `λ` times the original ones (Bamler II),
so convergence on compacts within the rescaled correspondence holds over `J' = λ² J`. The
identification is the identity. *Size:* 400–700 lines (the row rescaling is new). -/
def NoncollapsedRFLimitRescaleExistsStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (lam : ℝ≥0) [NeZero lam],
    ∃ L' : NoncollapsedRFLimit n Y₀ ((lam : ℝ) ^ 2 * τ₀)
        (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf),
      Nonempty (ParabolicRescaleIdentification L L' lam)

/-- **Child (R2): transport through a parabolic identification** (lifespans `λ² T_∞`, so the
time sets agree and the identification is a flow isometry onto the whole rescaled flow).
*Why true:* (i) regular charts of the rescaled flow are those of `L` with `g'_s = λ² g_{λ⁻² s}`,
flow isometries carry regular charts (`RegularChart.mapFlowIsometry`), and every chart of `L'`
is compatible (isometric transitions) with one of these; `Ric(λ² g) = Ric(g)`. (ii) The
regular-part heat kernel rescales by `λ^{-n}` (`dg' = λⁿ dg`), `μ'_∞` is the rescaled `μ_∞`
(`map_probability`), so the integrand `-log K - (n/2) log(4π τ)` is unchanged at `λ² τ`. In a
regular chart of dimension `m` the density rescales by `λ^{-m}`, so (ii) uses `m = n` on a
`μ_∞`-full part of `ℛ` (Bamler II, Thm 9.12: the regular part of a limit of `n`-dimensional
flows is `n`-dimensional).
(iii) From `Box216Star L'` with `(X', d')`, take `X = ScaledMetric λ⁻¹ X'`,
`φ_t = φ'_{λ² t} ∘ ι.slice`, model measures of `Sm'` at `λ² τ`, `ℛ*_X = ℛ*'`, `g_X = λ⁻² g'`;
(b), (c) transport through the regular charts as in (i). (iv) The same `X`, `φ_t` and model
measures form a soliton model (`√|λ² t| = λ √|t|`, `log(s/t)` is scale invariant).
*Size:* 300–500 lines. -/
def NoncollapsedRFLimitRescaleTransportStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ Y₀' τ₀' : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (lam : ℝ≥0)
    [NeZero lam] (L' : NoncollapsedRFLimit n Y₀' τ₀' (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf)),
    ParabolicRescaleIdentification L L' lam →
      (L.regSpacetime.IsRicciFlat → L'.regSpacetime.IsRicciFlat) ∧
      (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
        L'.limitNash ((lam : ℝ) ^ 2 * τ) = L.limitNash τ) ∧
      (Box216Star L' → Nonempty (Box216Star L)) ∧
      (IsMetricSoliton L'.flow L'.limit.conjugate → IsMetricSoliton L.flow L.limit.conjugate)

/-- **The shared rescaling over its children (R1), (R2)**, with `λ = √c`. -/
theorem noncollapsedRFLimitParabolicRescale_of_children {n : ℕ} [NeZero n]
    (h1 : NoncollapsedRFLimitRescaleExistsStatement n)
    (h2 : NoncollapsedRFLimitRescaleTransportStatement n) :
    NoncollapsedRFLimitParabolicRescaleStatement n := by
  intro Y₀ τ₀ Tinf L c hc
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ≥0, (lam : ℝ) ^ 2 = c :=
    ⟨⟨Real.sqrt c, Real.sqrt_nonneg c⟩, Real.sq_sqrt hc.le⟩
  have : NeZero lam := ⟨by rintro rfl; norm_num at hlam; linarith⟩
  subst hlam
  obtain ⟨L', ⟨ι⟩⟩ := h1 Y₀ τ₀ Tinf L lam
  exact ⟨L', h2 _ _ _ _ Tinf L lam L' ι⟩

/-- **`hFinStar` and `hfin` from the shared window bridge, the two window residues and the
rescaling children (R1), (R2).** -/
theorem boxFiniteStarSoliton_of_shared_rescaleChildren
    (hsh : ∀ (n : ℕ) [NeZero n], BoxFiniteWindowSharedStatement n)
    (h216W : Box216StarWindowStatement) (h218W : Box218SolitonWindowStatement)
    (h1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (h2 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleTransportStatement n) :
    Box216FiniteStarStatement ∧ Box218SolitonFiniteStatement := by
  have hpar : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitParabolicRescaleStatement n :=
    fun n _ => noncollapsedRFLimitParabolicRescale_of_children (h1 n) (h2 n)
  exact ⟨box216FiniteStar_of_shared_parabolic hsh h216W hpar,
    box218SolitonFinite_of_shared_parabolic hsh h218W hpar⟩

end RicciFlow.Bamler.Structure
