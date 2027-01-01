/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar

/-! # Theorem 15.69, case (a) ⇒ case (b), over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), first paragraph of the proof (l.5607); the converse of
`Prop_NN_almost_constant_selfsimilar` (l.2337–2352); Theorem `Thm_NN_pass_to_limit` (l.616–620,
"a direct consequence of `Thm_NN_in_limit`", l.7370) at the pole.

The frozen node is `Thm1569SelfsimilarConstantStatement` (`Thm1569SelfSimilar.lean`). The proof
is: for every `τ > 0`,
`𝒩_{x∞}(τ) = lim 𝒩_{p_{φ i}, T_{φ i}}(τ) = lim 𝒩_{p_{φ i}, T_{φ i}}(r²) = 𝒩_{x∞}(r²) = W`,
the outer equalities by the pole convergence, the middle one by the row oscillation.

* `Thm1569RowNashOscillationStatement E` (**child, row side**): along limit rows that are
  `(εᵢ, r)`-selfsimilar at their poles with `εᵢ → 0`, `𝒩ᵢ(τ) - 𝒩ᵢ(r²) → 0` for every `τ > 0`.
* `Thm1569PoleNashConvergenceStatement E` (**child, limit side**): along an `𝔽`-limit of limit
  rows, the row entropies at the poles converge to `𝒩_{x₀}(τ)` for every `τ > 0`.
* `thm1569SelfsimilarConstant_of_children`: the frozen node over the two children;
  `Thm1569RowNashAnchorStatement E` (uniform floor for `𝒩ᵢ(r²)`) gives the row child
  (`thm1569RowNashOscillation_of_anchor`), so `thm1569SelfsimilarConstant_of_leaves` closes the
  node over the anchor and the pole child.

## Why the pole child is new

The existing forms of `Thm_NN_in_limit` (a) on limit rows,
`LimitRowWindowEntropyConvergenceStatement` (`LimitRowWindowNash.lean`) and
`NashTransferEntropyConvergenceStatement`
(`NashTransferCore.lean`), live on the windows `limitRowWindow Z φ R M a`, whose times are
`Ioo a 0`: the pole `x₀` at time `0` is not a window point, so they cannot be applied at `x₀`.
The pole child is `Thm_NN_pass_to_limit` at the pole; it holds at every scale because
`Cor_RRstar_RR` (l.5264, Assumption 15.6 at `Δ = 1`, `canonicalSplittingRegularity_one`) gives
`𝒮* = 𝒮` for the original sequence and `ν_{x₀;s}(𝒮_s) = 0` for every `s` (l.608), so
`eq_dnu_SS_0_condition` holds at every `τ`. No monotonicity of `𝒩_{x₀}` in the limit is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (row side): almost constancy of the row Nash entropies.** Source: converse of
`Prop_NN_almost_constant_selfsimilar` (l.2346–2352). If limit rows `Z i` are
`(εᵢ, r)`-selfsimilar at their poles `(pᵢ, Tᵢ)` with `εᵢ → 0` and fixed `r > 0`, then for every
`τ > 0`, `𝒩_{pᵢ,Tᵢ}(τ) - 𝒩_{pᵢ,Tᵢ}(r²) → 0`.

*Why true.* For large `i`, `τ, r² ∈ [e r², e⁻¹ r²]` for a fixed `e > 0` and
`IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le` bounds the difference by
`2εᵢ(1 + Y'/e)` once `𝒩ᵢ(r²) ≥ -Y'` uniformly. The anchor: `LimitRow.entropy` gives
`𝒩ᵢ(1) ≥ -Y`; if `r ≤ 1`, `pointedNashEntropy_antitoneOn_scale` gives `𝒩ᵢ(r²) ≥ -Y`; if
`r > 1`, `d/dσ (σ𝒩ᵢ(σ)) = 𝒲ᵢ(σ)` and the scalar error bound `|𝒲ᵢ(σ) - 𝒩ᵢ(r²)| ≤ εᵢ` on the
band `[εᵢ r², εᵢ⁻¹ r²] ⊇ [1, r²]` give `𝒩ᵢ(r²) ≥ 𝒩ᵢ(1) - (r² - 1)εᵢ ≥ -Y - r²`. Junk values
for small `i` (when `Tᵢ - τ` is not a row time) do not matter. -/
def Thm1569RowNashOscillationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (r : ℝ), 0 < r →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
    (∀ i, IsAlmostSelfsimilar (Z i).S (Z i).K (Z i).T (ε i) r (Z i).p) →
    ∀ τ : ℝ, 0 < τ →
      Tendsto (fun i =>
          pointedNashEntropy (Z i).S.base.metric (Z i).K ((Z i).T - τ) (Z i).T (Z i).p -
            pointedNashEntropy (Z i).S.base.metric (Z i).K ((Z i).T - r ^ 2) (Z i).T (Z i).p)
        atTop (𝓝 0)

variable (E) in
/-- **Child (row side, anchor): a uniform floor for `𝒩ᵢ(r²)`.** Same rows as
`Thm1569RowNashOscillationStatement`; there is `Y' ≥ 0` with `𝒩_{pᵢ,Tᵢ}(r²) ≥ -Y'` for large `i`.

*Why true.* `LimitRow.entropy` gives `𝒩ᵢ(1) ≥ -Y`. If `r ≤ 1`, `pointedNashEntropy_antitoneOn_scale`
gives `𝒩ᵢ(r²) ≥ -Y`. If `r > 1`: for large `i`, `[1, r²] ⊆ [εᵢ r², εᵢ⁻¹ r²]`, where the scalar error
bound of `IsAlmostSelfsimilar` gives `𝒲ᵢ(σ) ≥ 𝒩ᵢ(r²) - εᵢ` (`𝒲ᵢ(σ)` the `ν`-average of Perelman's
bracket at time `Tᵢ - σ`); with `d/dσ (σ𝒩ᵢ(σ)) = 𝒲ᵢ(σ)`,
`r²𝒩ᵢ(r²) - 𝒩ᵢ(1) ≥ (r² - 1)(𝒩ᵢ(r²) - εᵢ)`, so `𝒩ᵢ(r²) ≥ -Y - r²` once `εᵢ ≤ 1`. -/
def Thm1569RowNashAnchorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (r : ℝ), 0 < r →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
    (∀ i, IsAlmostSelfsimilar (Z i).S (Z i).K (Z i).T (ε i) r (Z i).p) →
    ∃ Y' : ℝ, 0 ≤ Y' ∧ ∀ᶠ i in atTop,
      -Y' ≤ pointedNashEntropy (Z i).S.base.metric (Z i).K ((Z i).T - r ^ 2) (Z i).T (Z i).p

/-- **The row oscillation from the anchor.** For `τ > 0` take `e = min (1/2) (min (τ/r²) (r²/τ))`,
so `τ, r² ∈ [e r², e⁻¹ r²]`; eventually `εᵢ ≤ e` and
`IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le` bounds the difference by
`2εᵢ(1 + Y'/e) → 0`. -/
theorem thm1569RowNashOscillation_of_anchor
    (hanc : Thm1569RowNashAnchorStatement.{u} E) :
    Thm1569RowNashOscillationStatement.{u} E := by
  intro _ Y Z r hr ε hε hss τ hτ
  obtain ⟨Y', hY', hfloor⟩ := hanc Y Z r hr ε hε hss
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set e : ℝ := min (1 / 2) (min (τ / r ^ 2) (r ^ 2 / τ)) with he
  have he0 : 0 < e := lt_min (by norm_num) (lt_min (div_pos hτ hr2) (div_pos hr2 hτ))
  have he1 : e ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have heτ : e ≤ τ / r ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have heτ' : e ≤ r ^ 2 / τ := (min_le_right _ _).trans (min_le_right _ _)
  have hlo : e * r ^ 2 ≤ τ := by
    have := mul_le_mul_of_nonneg_right heτ hr2.le
    rwa [div_mul_cancel₀ _ hr2.ne'] at this
  have hhi : τ ≤ e⁻¹ * r ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ he0]
    have := mul_le_mul_of_nonneg_left heτ' hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at this
  have hrlo : e * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left hr2.le he1
  have hrhi : r ^ 2 ≤ e⁻¹ * r ^ 2 := le_mul_of_one_le_left hr2.le (one_le_inv₀ he0 |>.2 he1)
  refine squeeze_zero_norm' ?_ (show Tendsto (fun i => 2 * ε i * (1 + Y' / e)) atTop (𝓝 0) by
    simpa using ((hε.const_mul 2).mul_const (1 + Y' / e)))
  filter_upwards [hfloor, hε.eventually (ge_mem_nhds he0)] with i hi hεi
  have h := hss i
  have hord := splitting_time_order (T := (Z i).T) h.epsilon_pos h.epsilon_lt_one h.radius_pos
  have hK := (Z i).kernel _ _ (hord.1.trans hord.2) h.time_domain
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn (Z i).flow.metric_local_extension
    h.time_domain
  have hflow : Ioo (splittingStart (Z i).T (ε i) r) (Z i).T ⊆ (Z i).D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans h.time_domain)).trans
      (Z i).regular
  rw [Real.norm_eq_abs]
  exact h.pointedNashEntropy_oscillation_le (Z i).isSolutionOn hK hg le_rfl le_rfl hflow
    h.time_domain hεi hY' hi ⟨hlo, hhi⟩ ⟨hrlo, hrhi⟩

variable (E) in
/-- **Child (limit side): the pole entropies converge at every scale.** Source:
`Thm_NN_pass_to_limit` (l.616–620) at the pole, i.e. `Thm_NN_in_limit` (a) (l.5251, proof
l.5276–5302) with `Cor_RRstar_RR` (l.5264). Along an `𝔽`-limit `(φ, R, C)` of limit rows with
tolerances `→ 0` and the standing window assumptions, with `x₀` the point of `R` at time `0`, for
every `τ > 0` the row entropies `𝒩_{p_{φ i}, T_{φ i}}(τ)` (untranslated time) converge to
`𝒩_{x₀}(τ)` (`limitPointedNash`).

*Why true.* The slab pairs are the support pairs of the conjugate kernels based at the poles
(`LimitRow.slabPair`, pole time `0` after translation, `LimitRow.pointedNashEntropy_shift`), and
`IsLimitRowSlabLimit` with `R.HasSingletonSlice 0` says that the poles converge to `x₀` within
`C`. `[-τ, 0] ⊆ (-∞, 0]`, and for large `i` `[Tᵢ - τ, Tᵢ]` is a row time interval (tolerances
`→ 0`). The null condition `ν_{x₀;-τ}(𝒮*_{-τ}) = 0` holds at every `τ`: `𝒮* = 𝒮` for the given
sequence (`Cor_RRstar_RR`, Assumption 15.6 at `Δ = 1`) and `ν_{x₀;s}(𝒮_s) = 0` (l.608). The
proof of (a) (uniform floor from `Lem_conv_P_star`, `f ≥ -C`, `∫ e^{-f/2} ≤ C`, smooth convergence
on `ℛ*`) then applies at `x₀`. -/
def Thm1569PoleNashConvergenceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ τ : ℝ, 0 < τ →
        Tendsto (fun i => pointedNashEntropy (Z (φ i)).S.base.metric (Z (φ i)).K
            ((Z (φ i)).T - τ) (Z (φ i)).T (Z (φ i)).p)
          atTop (𝓝 (limitPointedNash R.flow (Module.finrank ℝ E) x₀ τ))

/-- **Theorem 15.69, case (a) ⇒ case (b), over the two children.** For `τ > 0` the row
entropies at the poles converge to `𝒩_{x₀}(τ)` and, by the row oscillation, also to
`𝒩_{x₀}(r²) = W`. -/
theorem thm1569SelfsimilarConstant_of_children
    (hosc : Thm1569RowNashOscillationStatement.{u} E)
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E) :
    Thm1569SelfsimilarConstantStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hA τ hτ
  obtain ⟨r, hr, ε, hε, hss, rfl⟩ := hA
  have h1 := hpole Y Z hlim φ R C hZ hW x₀ hx₀ τ hτ
  have h2 := hpole Y Z hlim φ R C hZ hW x₀ hx₀ (r ^ 2) (pow_pos hr 2)
  have h3 := (hosc Y Z r hr ε hε hss τ hτ).comp hZ.1.tendsto_atTop
  have h4 := h3.add h2
  rw [zero_add] at h4
  refine tendsto_nhds_unique h1 (Tendsto.congr (fun i => ?_) h4)
  simp only [Function.comp_apply]
  ring

/-- **Theorem 15.69, case (a) ⇒ case (b), over the two open leaves** (anchor and pole
convergence). -/
theorem thm1569SelfsimilarConstant_of_leaves
    (hanc : Thm1569RowNashAnchorStatement.{u} E)
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E) :
    Thm1569SelfsimilarConstantStatement.{u} E :=
  thm1569SelfsimilarConstant_of_children (thm1569RowNashOscillation_of_anchor hanc) hpole

end RicciFlow.Bamler.Structure
