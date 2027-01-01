/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Actual signed scalar stability under uniform damping -/
noncomputable section
open Set Filter
open scoped Topology
namespace ODEComparison

private theorem upper_exp_barrier {a b u : ℝ → ℝ} {T t α β M : ℝ}
    (hβ : 0 < β) (hM : 0 ≤ M) (hT : T ≤ t)
    (hu : ContinuousOn u (Icc T t)) (hinit : u T ≤ M)
    (hd : ∀ s ∈ Ico T t, HasDerivAt u (-a s * u s + b s) s)
    (ha : ∀ s ∈ Ico T t, α ≤ a s)
    (hb : ∀ s ∈ Ico T t, b s < α * β) :
    u t ≤ M * Real.exp (-α * (t - T)) + β := by
  let B : ℝ → ℝ := fun s => M * Real.exp (-α * (s - T)) + β
  have hB (s : ℝ) : HasDerivAt B (-α * (M * Real.exp (-α * (s - T)))) s := by
    have h := ((((hasDerivAt_id s).sub_const T).const_mul (-α)).exp.const_mul M).add_const β
    change HasDerivAt B (M * (Real.exp (-α * (s - T)) * (-α * 1))) s at h
    convert h using 1
    ring
  apply image_le_of_deriv_right_lt_deriv_boundary hu
    (fun s hs => (hd s hs).hasDerivWithinAt) (B := B)
    (by simpa [B] using hinit.trans (le_add_of_nonneg_right hβ.le))
    hB ?_ ⟨hT, le_rfl⟩
  intro s hs heq
  have hp : 0 ≤ M * Real.exp (-α * (s - T)) := mul_nonneg hM (Real.exp_pos _).le
  have hpos : 0 ≤ B s := by dsimp [B]; linarith
  have hcomp := mul_le_mul_of_nonneg_right (ha s hs) hpos
  rw [heq]
  dsimp [B] at hcomp ⊢
  linarith [hb s hs]

/-- Both signs of an actual forced solution have an exponentially decaying
initial term and the chosen strict forcing barrier. -/
theorem abs_le_exp_add_of_forcing_lt {a b u : ℝ → ℝ} {T t α β : ℝ}
    (hβ : 0 < β) (hT : T ≤ t)
    (hu : ContinuousOn u (Icc T t))
    (hd : ∀ s ∈ Ico T t, HasDerivAt u (-a s * u s + b s) s)
    (ha : ∀ s ∈ Ico T t, α ≤ a s)
    (hb : ∀ s ∈ Ico T t, |b s| < α * β) :
    |u t| ≤ |u T| * Real.exp (-α * (t - T)) + β := by
  apply abs_le.mpr
  constructor
  · have hdneg (s : ℝ) (hs : s ∈ Ico T t) :
        HasDerivAt (fun z => -u z) (-a s * (-u s) + -b s) s := by
      convert (hd s hs).neg using 1
      ring
    have h := upper_exp_barrier hβ (abs_nonneg (u T)) hT hu.neg
      (neg_le_abs (u T)) hdneg ha (fun s hs => (neg_le_abs (b s)).trans_lt (hb s hs))
    change -u t ≤ _ at h
    linarith
  · exact upper_exp_barrier hβ (abs_nonneg (u T)) hT hu (le_abs_self (u T))
      hd ha (fun s hs => (le_abs_self (b s)).trans_lt (hb s hs))

/-- Uniform damping and a forcing tending to zero force both signs of the
actual solution to zero; no coefficient continuity is assumed. -/
theorem tendsto_zero_of_uniform_damping {a b u : ℝ → ℝ} {T α : ℝ} (hα : 0 < α)
    (hd : ∀ s ∈ Ici T, HasDerivAt u (-a s * u s + b s) s)
    (ha : ∀ s ∈ Ici T, α ≤ a s)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hβ : 0 < ε / 2 := half_pos hε
  have hsmall : ∀ᶠ s in atTop, |b s| < α * (ε / 2) := by
    have h := hb.norm.eventually (gt_mem_nhds (by simpa using mul_pos hα hβ))
    simpa only [Real.norm_eq_abs] using h
  obtain ⟨S, hS⟩ := eventually_atTop.mp hsmall
  let U := max T S
  have hU : T ≤ U := le_max_left _ _
  have hexp : Tendsto (fun t : ℝ => |u U| * Real.exp (-α * (t - U))) atTop (𝓝 0) := by
    have htime : Tendsto (fun t : ℝ => t - U) atTop atTop := by
      simpa only [id_eq, sub_eq_add_neg] using
        (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_add
          (tendsto_const_nhds (x := -U))
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (htime.const_mul_atTop hα)
    simpa only [Function.comp_apply, neg_mul, mul_zero] using he.const_mul |u U|
  have htail : ∀ᶠ t in atTop, |u U| * Real.exp (-α * (t - U)) < ε / 2 :=
    hexp.eventually (gt_mem_nhds hβ)
  obtain ⟨V, hV⟩ := eventually_atTop.mp htail
  refine ⟨max U V, ?_⟩
  intro t ht
  have hUt : U ≤ t := (le_max_left U V).trans ht
  have hbound := abs_le_exp_add_of_forcing_lt hβ hUt
    (fun s hs => (hd s (hU.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => hd s (hU.trans hs.1))
    (fun s hs => ha s (hU.trans hs.1))
    (fun s hs => hS s ((le_max_right T S).trans hs.1))
  rw [dist_zero_right, Real.norm_eq_abs]
  exact hbound.trans_lt (by linarith [hV t ((le_max_right U V).trans ht)])

end ODEComparison
