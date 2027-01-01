/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastChartSliceGradientChartC1GenProof
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # (b-i-2-Gen): integral curves of the chart slice field are action orbits

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

`pastSliceActionChartCurveGen'` proves the frozen child (b-i-2-Gen)
`PastSliceActionChartCurveStatementGen'` (`PastSliceActionContinuityGenProof.lean:378`, job J110).
With (b-i-1-Gen) `pastChartSliceFlowGen'` (J147, J170) this closes (S3′-b-Gen)
`pastSliceActionContinuityGen'` and (S3′-b) at `n = 4` `pastSliceActionContinuity'`.

*Proof.* Write `A(s) = Ψ_τ(s w, c(b, τ))` and `P(s) = c(γ(s), τ)` for `s ∈ S`.

1. The chart slice field `X = Σₐ wₐ ∇^{g_τ}(y∞ₐ ∘ c_τ)` is a smooth section
   (`gradientFun_contMDiffAt`, slice smoothness of `PastChartIdentitiesGen'`), so integral curves
   of `X` are locally unique (`isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless`).
2. Local orbits: for `σ ∈ S`, `Ψ_τ(r w, P(σ)) = P(σ + r)` for `r` near `0`. The `integralCurve`
   field of `PastSliceActionCoreGen` at `γ(σ)` gives an integral curve `γ'` through `γ(σ)` with
   `Ψ_τ(r w, P(σ)) = c(γ'(r), τ)` near `0`, and `γ' = γ(σ + ·)` near `0` by step 1.
3. Continuation without continuity: the sets `u = {σ | A = P near σ}` and
   `v = {σ | A ≠ P near σ}` are open and disjoint, and `S ⊆ u ∪ v`. If `A(σ) = P(σ)`, then by the
   action law and step 2, `A(σ + r) = Ψ_τ(r w, A(σ)) = Ψ_τ(r w, P(σ)) = P(σ + r)` near `r = 0`.
   If `A(σ) ≠ P(σ)` and `A(σ + r) = P(σ + r)` for a small `r`, then
   `Ψ_τ(r w, A(σ)) = Ψ_τ(r w, P(σ))`, and applying `Ψ_τ(-r w, ·)` gives `A(σ) = P(σ)`.
   As `0 ∈ u` (`zero`) and `S` is preconnected, `S ⊆ u`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Manifold
open DifferentialGeometry.Geometry.Operator (gradientFun gradientFun_contMDiffAt)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

section ChartCurve

variable {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ} {yinf : Fin k → F.SpaceTime → ℝ}

/-- **The chart slice field is a `C¹` section of the tangent bundle** when the chart slices of
`y∞` are smooth. -/
theorem pastChartSliceFieldGen_contMDiffAt (c : F.RegularChart) {τ : ℝ} (hτ : τ ∈ c.times)
    (w : EuclideanSpace ℝ (Fin k))
    (hf : ∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ⟩)))
    (p : c.Carrier) :
    ContMDiffAt (𝓡 c.dim) (𝓡 c.dim).tangent 1
      (fun x => (⟨x, pastChartSliceFieldGen F yinf c hτ w x⟩ :
        TangentBundle (𝓡 c.dim) c.Carrier)) p := by
  have h : ∀ a ∈ (Finset.univ : Finset (Fin k)),
      ContMDiffAt (𝓡 c.dim) ((𝓡 c.dim).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))) 1
        (fun x => (⟨x, w a • gradientFun (c.metric τ)
          (fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ⟩))) x⟩ :
            TangentBundle (𝓡 c.dim) c.Carrier)) p := fun a _ =>
    ContMDiffAt.const_smul_section (a := w a)
      ((gradientFun_contMDiffAt (c.metric τ) ((hf a).contMDiffAt)).of_le (by simp))
  exact ContMDiffAt.sum_section h

end ChartCurve

/-- **(b-i-2-Gen) proved: integral curves of the chart slice field are action orbits** (Bamler III
Theorem 15.50, line 5343; line 7131). -/
theorem pastSliceActionChartCurveGen' : PastSliceActionChartCurveStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines Ψ hΨ c τ hτ hlt b w γ S hSo hSc h0S hγ0 hγ
  set x₀ : R.flow.SpaceTime := c.toSpaceTime (b, ⟨τ, hτ.1⟩) with hx₀def
  set X := pastChartSliceFieldGen R.flow yinf c hτ.1 w with hXdef
  set A : ℝ → R.flow.SpaceTime := fun s => pastSliceActionPointGen Ψ (s • w) x₀ with hAdef
  set P : ℝ → R.flow.SpaceTime := fun s => c.toSpaceTime (γ s, ⟨τ, hτ.1⟩) with hPdef
  have hmemc : ∀ q : c.Carrier, c.toSpaceTime (q, ⟨τ, hτ.1⟩) ∈ pastRegularPart R.flow :=
    fun q => ⟨⟨c, hτ.2, ⟨(q, ⟨τ, hτ.1⟩), rfl⟩⟩, hlt⟩
  have hx₀ : x₀ ∈ pastRegularPart R.flow := hmemc b
  have hA : ∀ s, A s ∈ pastRegularPart R.flow := fun s => hΨ.mem_past hx₀ _
  -- cancellation by the action law
  have hcancel : ∀ x ∈ pastRegularPart R.flow, ∀ r : ℝ,
      pastSliceActionPointGen Ψ ((-r) • w) (pastSliceActionPointGen Ψ (r • w) x) = x := by
    intro x hx r
    rw [← hΨ.point_add hx, neg_smul, neg_add_cancel, hΨ.point_zero hx]
  -- (1) the field is a `C¹` section
  have hv : ∀ p : c.Carrier, ContMDiffAt (𝓡 c.dim) (𝓡 c.dim).tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 c.dim) c.Carrier)) p :=
    pastChartSliceFieldGen_contMDiffAt c hτ.1 w (fun a => hids.2.2 c τ hτ.1 hlt a)
  -- (2) local orbits
  have hloc : ∀ σ ∈ S, ∀ᶠ r in 𝓝 (0 : ℝ),
      pastSliceActionPointGen Ψ (r • w) (P σ) = P (σ + r) := by
    intro σ hσ
    obtain ⟨γ', hγ'0, hγ', hev⟩ := hΨ.integralCurve c τ hτ hlt (γ σ) w
    have hδ : IsMIntegralCurveAt (γ ∘ (· + σ)) X 0 := by
      have h := (hγ.isMIntegralCurveAt (hSo.mem_nhds hσ)).comp_add σ
      rwa [sub_self] at h
    have heq : γ' =ᶠ[𝓝 0] γ ∘ (· + σ) :=
      isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (by rw [hγ'0]; exact hv _)
        hγ' hδ (by simp only [hγ'0, Function.comp_apply, zero_add])
    filter_upwards [hev, heq] with r h1 h2
    simp only [hPdef, Function.comp_apply] at h1 h2 ⊢
    rw [h1, h2, add_comm]
  -- (3) continuation
  set U : Set ℝ := {σ | ∀ᶠ r in 𝓝 σ, A r = P r} with hUdef
  set V : Set ℝ := {σ | ∀ᶠ r in 𝓝 σ, A r ≠ P r} with hVdef
  have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hVo : IsOpen V := isOpen_setOfPred_eventually_nhds
  have hUV : Disjoint U V := by
    refine Set.disjoint_left.2 fun σ h1 h2 => ?_
    obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
    exact hr2 hr1
  have hsub : ∀ σ : ℝ, Tendsto (fun r : ℝ => r - σ) (𝓝 σ) (𝓝 0) := by
    intro σ
    have h := (continuous_id.sub continuous_const).tendsto (x := σ) (f := fun r : ℝ => r - σ)
    simpa using h
  have hAadd : ∀ σ r : ℝ, A r = pastSliceActionPointGen Ψ ((r - σ) • w) (A σ) := by
    intro σ r
    simp only [hAdef]
    rw [← hΨ.point_add hx₀, ← add_smul, sub_add_cancel]
  have hSUV : S ⊆ U ∪ V := by
    intro σ hσ
    by_cases hAP : A σ = P σ
    · left
      filter_upwards [(hsub σ).eventually (hloc σ hσ)] with r hr
      have hr' : pastSliceActionPointGen Ψ ((r - σ) • w) (P σ) = P r := by
        simpa only [add_sub_cancel] using hr
      rw [hAadd σ r, hAP, hr']
    · right
      filter_upwards [(hsub σ).eventually (hloc σ hσ)] with r hr hAPr
      have hr' : pastSliceActionPointGen Ψ ((r - σ) • w) (P σ) = P r := by
        simpa only [add_sub_cancel] using hr
      apply hAP
      have h := congrArg (pastSliceActionPointGen Ψ ((-(r - σ)) • w)) (hAadd σ r)
      rw [hcancel _ (hA σ)] at h
      rw [← h, hAPr, ← hr', hcancel _ (hmemc (γ σ))]
  have h0U : (0 : ℝ) ∈ S ∩ U := by
    refine ⟨h0S, ?_⟩
    filter_upwards [(hsub 0).eventually (hloc 0 h0S)] with r hr
    have hr' : pastSliceActionPointGen Ψ ((r - 0) • w) (P 0) = P r := by
      simpa only [sub_zero, zero_add] using hr
    have hA0 : A 0 = P 0 := by
      simp only [hAdef, hPdef, zero_smul, hγ0]
      exact hΨ.point_zero hx₀
    rw [hAadd 0 r, hA0, hr']
  have hSU : S ⊆ U := hSc.subset_left_of_subset_union hUo hVo hUV hSUV ⟨0, h0U⟩
  intro s hs
  exact (hSU hs).self_of_nhds

/-- **(S3′-b-Gen) proved: the past slice action is jointly continuous**, with `k` coordinates. -/
theorem pastSliceActionContinuityGen' : PastSliceActionContinuityStatementGen'.{u} :=
  pastSliceActionContinuityGen'_of_chartCurve pastSliceActionChartCurveGen'

/-- **(S3′-b) at `n = 4` proved: the past slice action is jointly continuous**. -/
theorem pastSliceActionContinuity' : PastSliceActionContinuityStatement'.{u} :=
  pastSliceActionContinuity'_of_chartCurve pastSliceActionChartCurveGen'

end RicciFlow.Bamler.Structure
