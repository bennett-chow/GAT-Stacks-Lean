/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowPrimeChart

/-! # Claim `Cl_rrm_RRstar_conv` (a) for restriction-branch rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_rrm_RRstar_conv` (a)
(TeX l.4764, proof l.4774–4777), with `Lem_conv_P_star` and `Prop_NN_variation_bound`;
Bamler II, Definition 9.20.

* `NashSupportRowUniformNashFloorStatement E` (**child**, `Lem_conv_P_star` with
  `Prop_NN_variation_bound` and Bamler I, Corollary 5.11): along row points converging within
  the correspondence, the rows' pointed Nash entropies at the row points are bounded below
  uniformly in `k` and in all small scales.
* `rowRadiusFloorSmooth'_of_children`: `RowRadiusFloorSmoothStatement' E` over that child. The
  charts are `NashSupportRow'.exists_rowRegularChart` (proved), and Definition 9.20 is
  `isSmoothAt_of_eventually_chart_bounds`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child: a uniform Nash floor at the row points** (Bamler III `Lem_conv_P_star`, l.4476,
with `Prop_NN_variation_bound`; Bamler I, Corollary 5.11 and Theorem 5.9). In the standing
assumptions, for restriction-branch rows with pole times bounded above and row points
`x_k → x_∞` within the correspondence, there are `δ > 0` and `B` such that for every
`r ∈ (0, √δ]`, eventually `𝒩_{x_k, t_k}(r²) ≥ -B`.

*Why true.* Fix a limit time `s₃ < t(x_∞)` (left-openness). The rows' distinguished measures
at `s₃` are the conjugate heat kernels `ν_{p_k; s₃}` of the poles (`realize`), and they
converge within the correspondence to the limit measure (`Setting.converges`, which includes
the conjugate flows); with `x_k → x_∞` and `H_n`-concentration this bounds
`d_{W_1}^{s₃}(ν_{x_k; s₃}, ν_{p_k; s₃}) ≤ A` uniformly, i.e. `x_k ∈ P*(p_k; A, -(top_k - s₃))`.
The waiting times `top_k - s₃` lie in `[t(x_∞) - s₃ - 1, T - s₃]` for large `k` because the
pole times are bounded by `T`. The pole bound `𝒩_{p_k}(τ₀) ≥ -Y₀` and
`pointedNashEntropy_ge_of_original_parabolicNeighborhood` then give
`𝒩_{x_k}(r²) ≥ -B(n, Y₀, A, T - s₃, δ)` for `r² ≤ δ ≤ τ₀`, `δ` below the margin `t(x_∞) - s₃`.
Without the bound on the pole times the waiting time is unbounded and no uniform `B` exists in
general. -/
def NashSupportRowUniformNashFloorStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ X : ∀ o, (P o).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, ∀ r : ℝ, 0 < r → r ^ 2 ≤ δ → ∀ᶠ k in atTop,
        -B ≤ pointedNashEntropy (ρ k).metric (ρ k).kernel
          (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k)))

/-- **Claim `Cl_rrm_RRstar_conv` (a), primed, closed over the uniform Nash floor.** Choose a
limit time `s₁ < t(x)` and a later limit time `s`; eventually `[s₁, s]` consists of row times.
A scale `r` with `n r < c`, `r² ≤ δ` and `[t(x) - r², t(x) + r²] ⊂ (s₁, s)` gives, for large
`k`, the regular charts of `NashSupportRow'.exists_rowRegularChart` with uniform bounds, hence
`x ∈ R*` (`isSmoothAt_of_eventually_chart_bounds`). -/
theorem rowRadiusFloorSmooth'_of_children
    (hfloor : NashSupportRowUniformNashFloorStatement.{u} E) :
    RowRadiusFloorSmoothStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X htop hconv c hc hev
  obtain ⟨δ, hδ, B, hB⟩ := hfloor P C W hS τ₀ Y₀ hτ₀ ρ hTop X hconv
  obtain ⟨s, hs, hlt⟩ := htop
  have htI : ((X none).time : ℝ) ∈ I none := (P none).subset (X none).time.2
  obtain ⟨s₁, hs₁, hs₁t⟩ := hS.leftOpen none _ htI
  have hIcc : Icc s₁ s ⊆ I none := (hS.ordConnected none).out hs₁ hs
  have hrows : ∀ᶠ k in atTop, Icc s₁ s ⊆ I (some k) :=
    (hS.converges s₁ s hIcc).2.1.mono fun _ hk => hk.1
  set t : ℝ := ((X none).time : ℝ) with ht
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast NeZero.pos (Module.finrank ℝ E)
  set a : ℝ := min δ (min ((t - s₁) / 2) ((s - t) / 2)) with ha
  have hapos : 0 < a := lt_min hδ (lt_min (by linarith) (by linarith))
  set r : ℝ := min (min 1 a) (c / (2 * Module.finrank ℝ E)) with hr_def
  have hr : 0 < r := lt_min (lt_min one_pos hapos) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hra : r ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hrc : r ≤ c / (2 * Module.finrank ℝ E) := min_le_right _ _
  have hr2 : r ^ 2 ≤ a := by nlinarith
  have hr2δ : r ^ 2 ≤ δ := hr2.trans (min_le_left _ _)
  have hr2l : r ^ 2 ≤ (t - s₁) / 2 := hr2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr2r : r ^ 2 ≤ (s - t) / 2 := hr2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnr : (Module.finrank ℝ E : ℝ) * r < c := by
    have h1 : (Module.finrank ℝ E : ℝ) * r ≤ (Module.finrank ℝ E : ℝ) *
        (c / (2 * Module.finrank ℝ E)) := mul_le_mul_of_nonneg_left hrc hn.le
    have h2 : (Module.finrank ℝ E : ℝ) * (c / (2 * Module.finrank ℝ E)) = c / 2 := by
      field_simp
    linarith
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hα : 0 < noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
      (r / 2) ^ Module.finrank ℝ E := by
    have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
    positivity
  refine isSmoothAt_of_eventually_chart_bounds X hconv ⟨s, hs, hlt⟩ hr hα ?_
  filter_upwards [hev, hrows, hB r hr hr2δ,
    htime.eventually (eventually_gt_nhds (by linarith : s₁ + r ^ 2 < t)),
    htime.eventually (eventually_lt_nhds (by linarith : t < s - r ^ 2))]
    with k hk hkI hkN hk₁ hk₂
  have hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * r) < (ρ k).radius (X (some k)) :=
    ((ENNReal.ofReal_lt_ofReal_iff hc).2 hnr).trans_le hk
  exact (ρ k).exists_rowRegularChart (X (some k)) r B s₁ s hr (hs₁t.trans hlt)
    (hkI.trans (hS.fullyDefined (some k))) hcurv
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) hkN

/-- **Theorem 15.45(b), primed, over Theorem 15.45(a) (primed) and the uniform Nash floor.** -/
theorem thm1545b'_of_nashFloor (ha : NashTransferEntropyConvergenceStatement'.{u} E)
    (hfloor : NashSupportRowUniformNashFloorStatement.{u} E) : Thm1545bStatement'.{u} E :=
  thm1545b'_of_children ha (rowRadiusFloorSmooth'_of_children hfloor)

end RicciFlow.Bamler.Structure
