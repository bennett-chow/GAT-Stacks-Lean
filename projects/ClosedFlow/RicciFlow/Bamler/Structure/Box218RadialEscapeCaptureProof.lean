/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RadialEscapeNullSplit
import RicciFlow.Bamler.Structure.Box218RadialEscapeDichotomyProof

/-! # Box 2.18, (Dn-2b): capture of a band escape curve by the homothety flow

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, behind l.770. This file proves
the child (Dn-2b) `Box218RadialEscapeCaptureStatement` (`Box218RadialEscapeNullSplit.lean`)
outright (`box218RadialEscapeCapture`).

*Proof.* Let `β` be the band escape curve of `V = -(√F)⁻¹ ∇f` (`radialUnitField`, `F = f - c`)
on `[0, t₀)` with limit `s ∉ range ι`, and `R = r(a') = 2√F(a')`, so `η ≤ R - t₀` and `R ≤ ρ`.
Along `β`, `F(β t) = (R - t)² / 4` (`RadialEscape.radial_eq_of_isMIntegralCurveOn_Ico`) and
`d(ι β t, ι β u) ≤ u - t` for `0 < t ≤ u < t₀`
(`RadialEscape.riemannianEDistOf_le_of_isMIntegralCurveOn_Ico` and clause 3), hence
`d(ι β t, s) ≤ t₀ - t` on `[0, t₀)` (limit in `u`, then continuity at `t = 0`). Put
`φ(τ) = R(1 - e^{-τ})`, `τ₀ = log(R / (R - t₀))`, so `φ(τ₀) = t₀`, `0 < τ₀ ≤ log(ρ/η)`, and
`γ = β ∘ φ`. By the chain rule (`isMIntegralCurveOn_comp_timeChange`),
`γ' = φ'(τ) V = R e^{-τ} · (-(R e^{-τ} / 2)⁻¹ ∇f) = -2∇f`, since `√F(γ τ) = (R - φ τ) / 2`.
Finally `d(ι γ τ, s) ≤ t₀ - φ τ = R(e^{-τ} - e^{-τ₀}) ≤ R(τ₀ - τ) ≤ ρ(τ₀ - τ)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

namespace RadialCapture

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Chain rule for integral curves under a time change.** If `γ` is an integral curve of `v`
on `s`, `φ` maps `u` into `s` with derivative `φ'` within `u`, and `φ' τ • v (γ (φ τ))` is
`w (γ (φ τ))` on `u`, then `γ ∘ φ` is an integral curve of `w` on `u`. -/
theorem isMIntegralCurveOn_comp_timeChange {γ : ℝ → M}
    {v w : (x : M) → TangentSpace (𝓡 n) x} {s u : Set ℝ}
    (hγ : IsMIntegralCurveOn (I := 𝓡 n) γ v s) {φ φ' : ℝ → ℝ}
    (hφ : ∀ τ ∈ u, HasDerivWithinAt φ (φ' τ) u τ) (hmaps : MapsTo φ u s)
    (hw : ∀ τ ∈ u, φ' τ • v (γ (φ τ)) = w (γ (φ τ))) :
    IsMIntegralCurveOn (I := 𝓡 n) (γ ∘ φ) w u := by
  intro τ hτ
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ u τ ((1 : ℝ →L[ℝ] ℝ).smulRight (φ' τ)) :=
    (hφ τ hτ).hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := (hγ (φ τ) (hmaps hτ)).comp τ h1 hmaps
  have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (w (γ (φ τ))) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ (φ τ)))).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (φ' τ)) := by
    rw [ContinuousLinearMap.smulRight_comp_smulRight, ← hw τ hτ]
    simp
  rw [Function.comp_apply, heq]
  exact h2

end RadialCapture

open RadialDescent RadialEscape RadialCapture

/-- **(Dn-2b)** `Box218RadialEscapeCaptureStatement`: a band escape curve of `V = -∇r`,
reparametrised by `t = r(a')(1 - e^{-τ})`, is an integral curve of `W = -2∇f` on `[0, τ₀)`,
`τ₀ = log(r(a') / (r(a') - t₀)) ≤ log(ρ/η)`, approaching its singular limit at rate `ρ`. -/
theorem box218RadialEscapeCapture : Box218RadialEscapeCaptureStatement := by
  intro n X _ reg f c hE Q ρ η hη a' hband
  obtain ⟨-, hRρ, t₀, ht₀, ht₀R, β, hβ0, hβ, s, hs, hlim⟩ := hband
  have hrad := radial_eq_of_isMIntegralCurveOn_Ico reg.g f c hE hβ0 (by linarith) hβ
  set R := 2 * Real.sqrt (f a' - c) with hR
  have hRt0 : 0 < R - t₀ := by linarith
  have hR0 : 0 < R := by linarith
  have hρ0 : 0 < ρ := by linarith
  -- unit speed and the limit bound along `β`
  have hpos : ∀ t ∈ Ico 0 t₀, 0 < f (β t) - c := fun t ht => by
    rw [hrad t ht]
    have : 0 < R - t := by linarith [ht.2]
    positivity
  have hlip := riemannianEDistOf_le_of_isMIntegralCurveOn_Ico reg.g f c hE hβ hpos
  have hdist : ∀ t u : ℝ, 0 < t → t ≤ u → u < t₀ →
      dist (reg.ι (β t)) (reg.ι (β u)) ≤ u - t := by
    intro t u ht htu hu
    have h := hlip t u ht htu hu
    rw [← reg.singular.edist_eq, edist_dist] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h
  have hds : ∀ t ∈ Ioo 0 t₀, dist (reg.ι (β t)) s ≤ t₀ - t := by
    intro t ht
    have h1 : Tendsto (fun u => dist (reg.ι (β t)) (reg.ι (β u))) (𝓝[<] t₀)
        (𝓝 (dist (reg.ι (β t)) s)) := tendsto_const_nhds.dist hlim
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
    linarith [hdist t u ht.1 hu.1.le hu.2, hu.2]
  have hds0 : ∀ t ∈ Ico 0 t₀, dist (reg.ι (β t)) s ≤ t₀ - t := by
    intro t ht
    rcases ht.1.lt_or_eq with h | h
    · exact hds t ⟨h, ht.2⟩
    subst h
    have hcw : ContinuousWithinAt β (Ico 0 t₀) 0 := hβ.continuousWithinAt ⟨le_rfl, ht₀⟩
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 t₀] 0 :=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht₀) Ioo_subset_Ico_self)
    have hc : Tendsto (fun u => dist (reg.ι (β u)) s) (𝓝[>] 0)
        (𝓝 (dist (reg.ι (β 0)) s)) :=
      ((reg.singular.isOpenEmbedding.continuous.tendsto (β 0)).comp
        (hcw.tendsto.mono_left hle)).dist tendsto_const_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀] with u hu
    linarith [hds u hu, hu.1]
  -- the time change `φ(τ) = R (1 - e^{-τ})` and `τ₀ = log (R / (R - t₀))`
  set τ₀ := Real.log (R / (R - t₀)) with hτ₀
  have hexpτ₀ : Real.exp (-τ₀) = (R - t₀) / R := by
    rw [Real.exp_neg, hτ₀, Real.exp_log (div_pos hR0 hRt0), inv_div]
  have ht₀eq : t₀ = R * (1 - Real.exp (-τ₀)) := by
    rw [hexpτ₀, mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hR0.ne']
    ring
  have hτ₀pos : 0 < τ₀ := Real.log_pos ((one_lt_div hRt0).2 (by linarith))
  have hτ₀le : τ₀ ≤ Real.log (ρ / η) := by
    refine Real.log_le_log (div_pos hR0 hRt0) ?_
    rw [div_le_div_iff₀ hRt0 hη]
    nlinarith [mul_le_mul_of_nonneg_right hRρ hη.le,
      mul_le_mul_of_nonneg_left (show η ≤ R - t₀ by linarith) hρ0.le]
  have hφd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => R * (1 - Real.exp (-τ)))
      (R * Real.exp (-τ)) τ := by
    intro τ
    exact (((hasDerivAt_neg' τ).exp.const_sub 1).const_mul R).congr_deriv (by ring)
  have hmaps : MapsTo (fun τ : ℝ => R * (1 - Real.exp (-τ))) (Ico 0 τ₀) (Ico 0 t₀) := by
    intro τ hτ
    have h1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hτ.1])
    have h2 : Real.exp (-τ₀) < Real.exp (-τ) := Real.exp_lt_exp.2 (by linarith [hτ.2])
    refine ⟨mul_nonneg hR0.le (by linarith), ?_⟩
    rw [ht₀eq]
    exact mul_lt_mul_of_pos_left (by linarith) hR0
  refine ⟨τ₀, hτ₀pos, hτ₀le, s, hs, ?_, β ∘ fun τ : ℝ => R * (1 - Real.exp (-τ)), ?_, ?_, ?_⟩
  · -- `d(ι a', s) ≤ t₀ ≤ ρ`
    have h := hds0 0 ⟨le_rfl, ht₀⟩
    rw [hβ0] at h
    linarith
  · change β (R * (1 - Real.exp (-0))) = a'
    rw [neg_zero, Real.exp_zero, sub_self, mul_zero, hβ0]
  · -- the chain rule and `R e^{-τ} V = -2∇f` along `γ`
    refine isMIntegralCurveOn_comp_timeChange hβ (φ' := fun τ => R * Real.exp (-τ))
      (fun τ _ => (hφd τ).hasDerivWithinAt) hmaps ?_
    intro τ hτ
    have hm := hmaps hτ
    have hsq : Real.sqrt (f (β (R * (1 - Real.exp (-τ)))) - c) = R * Real.exp (-τ) / 2 := by
      rw [hrad _ hm, show (R - R * (1 - Real.exp (-τ))) ^ 2 / 4 = (R * Real.exp (-τ) / 2) ^ 2 by
        ring]
      exact Real.sqrt_sq (by positivity)
    have hne : R * Real.exp (-τ) ≠ 0 := by positivity
    unfold radialUnitField coneRadialHomothetyField
    rw [smul_smul, hsq]
    congr 1
    rw [mul_neg, inv_div, mul_div_assoc', mul_div_cancel_left₀ _ hne]
  · -- `d(ι γ τ, s) ≤ R (e^{-τ} - e^{-τ₀}) ≤ ρ (τ₀ - τ)`
    intro τ hτ
    have h := hds0 _ (hmaps hτ)
    have hd : 0 ≤ τ₀ - τ := by linarith [hτ.2]
    have e1 : Real.exp (-τ₀) = Real.exp (-τ) * Real.exp (-(τ₀ - τ)) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : -(τ₀ - τ) + 1 ≤ Real.exp (-(τ₀ - τ)) := Real.add_one_le_exp _
    have e3 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hτ.1])
    have e4 : 0 < Real.exp (-τ) := Real.exp_pos _
    have hstep : Real.exp (-τ) - Real.exp (-τ₀) ≤ τ₀ - τ := by
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left e2 e4.le, mul_le_mul_of_nonneg_right e3 hd]
    calc dist (reg.ι ((β ∘ fun τ : ℝ => R * (1 - Real.exp (-τ))) τ)) s
        ≤ t₀ - R * (1 - Real.exp (-τ)) := h
      _ = R * (Real.exp (-τ) - Real.exp (-τ₀)) := by rw [ht₀eq]; ring
      _ ≤ R * (τ₀ - τ) := mul_le_mul_of_nonneg_left hstep hR0.le
      _ ≤ ρ * (τ₀ - τ) := mul_le_mul_of_nonneg_right hRρ hd

end RicciFlow.Bamler.Structure
