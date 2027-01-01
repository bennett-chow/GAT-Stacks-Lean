/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569CutoffAlongFlowLineDerivProof
import RicciFlow.Bamler.Structure.Thm1569FlowLinePotentialConstProof
import RicciFlow.Bamler.Structure.SpacetimeLipschitzSmoothingProof

/-! # (A): the chain rule for the cutoff along a flow line of `∂_𝔱 - ∇f` (Theorem 15.69)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, (b3) of Lemma 15.27 (TeX l.4952), used at
l.5559–5560 and transplanted to `∂_𝔱 - ∇f` at l.5722–5724. This file proves
`Thm1569CutoffFlowLineChainRuleStatement` (`Thm1569CutoffAlongFlowLineDerivProof.lean`).

At `t ∈ W'` take a regular chart `c` through `β t` (interior chart time `t < 0`) and the chart
lift `b` of the flow line. (b3) in the atlas chart `c.toRegularPartChart` gives a smooth local
extension `w(y, s)` of `η_r ∘ c`; near `t`, `η_r ∘ β = w(b s, s)`, so by
`hasDerivAt_timeSpace_comp` `h'(t) = ∂_s w(b t, t) + dw_t(-∇f)`. Then `|∂_s w| ≤ C₀/r²`, and a
bump extension `g` of `w(·, t)` has `|∇g| ≤ C₀/r`, so `|dw_t(∇f)| ≤ (C₀/r) |∇f| ≤ (C₀/r) G`
(`abs_mvfderiv_le_of_funDerivNorm_le`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **(A) `Thm1569CutoffFlowLineChainRuleStatement`**: `η_r ∘ β` is differentiable along a flow
line `β` of `∂_𝔱 - ∇f`, with `|(η_r ∘ β)'| ≤ C₀⁺/r² + (C₀⁺/r) G` when `|∇f| ≤ G` at `β t`. -/
theorem thm1569CutoffFlowLineChainRule : Thm1569CutoffFlowLineChainRuleStatement.{u} := by
  intro R hT hI hIn hcompat Δ C₀ Rad η hcut f r hr W' β hW'o hW'0 hfl t ht
  have ht0 : t < 0 := hW'0 ht
  obtain ⟨hβt, hreg, hlift⟩ := hfl t ht
  obtain ⟨c, hcN, ⟨p, t'⟩, hp⟩ := hreg
  have hts : (t' : ℝ) = t := by rw [← hβt, ← hp]; rfl
  have hcn : c.times ∈ 𝓝 t := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT ht0), ← hβt]
    exact hcN
  have hint : t ∈ interior c.times := mem_interior_iff_mem_nhds.2 hcn
  have ht' : (⟨t, interior_subset hint⟩ : c.times) = t' := Subtype.ext hts.symm
  have hpβ : c.toSpaceTime (p, ⟨t, interior_subset hint⟩) = β t := by rw [ht']; exact hp
  obtain ⟨b, hb0, hev, hbd⟩ := hlift c hint p hpβ
  subst hb0
  obtain ⟨-, -, -, hsm, -, -⟩ := hcut.2.2 r hr
  have hφ : c.toRegularPartChart ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas := ⟨c, rfl⟩
  have hto : t ∈ c.openTimes := thm1569_mem_openTimes hint
  obtain ⟨⟨w, Wn, hWn, hw, hweq⟩, hgrad, htime⟩ := hsm _ hφ (b t, ⟨t, hto⟩)
  have hWn' : Wn ∈ 𝓝 (b t, t) := hWn
  have hw' : ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun z : c.Carrier × ℝ => w z) Wn :=
    hw
  -- the chain rule in the chart
  have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ)
      (fun z : ℝ × c.Carrier => w (z.2, z.1)) (t, b t) := by
    have hsw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × c.Carrier => (z.2, z.1)) := contMDiff_snd.prodMk contMDiff_fst
    exact ((hw'.contMDiffAt hWn').comp (t, b t) hsw.contMDiffAt).mdifferentiableAt (by simp)
  have ha : HasDerivAt (fun s => w (b t, s)) (deriv (fun s => w (b t, s)) t) t :=
    (differentiableAt_timeLine hWn' hw').hasDerivAt
  have hchain := hasDerivAt_timeSpace_comp (F := fun s (y : c.Carrier) => w (y, s)) hF hbd ha
  -- `η_r ∘ β = w (b s, s)` near `t`
  have hbc : ContinuousAt (fun s => (b s, s)) t := hbd.continuousAt.prodMk continuousAt_id
  have heq : thm1569CutoffAlong R.flow η r β =ᶠ[𝓝 t] fun s => w (b s, s) := by
    filter_upwards [hW'o.mem_nhds ht, isOpen_interior.mem_nhds hint, hev,
      hbc.preimage_mem_nhds hWn'] with s hsW hsi hsev hsWn
    have hso : s ∈ c.openTimes := thm1569_mem_openTimes hsi
    have hβs : β s ∈ R.flow.regularPart := (hfl s hsW).2.1
    have h1 : w (b s, s) = η r (c.toRegularPartChart (b s, ⟨s, hso⟩)) :=
      hweq (b s, ⟨s, hso⟩) hsWn
    rw [thm1569CutoffAlong, dite_eq_left_of_eq_true (eq_true hβs), h1]
    congr 1
    exact Subtype.ext (hsev (interior_subset hsi)).symm
  have hderiv := hchain.congr_of_eventuallyEq heq
  refine ⟨hderiv.differentiableAt, fun G hG0 hGbd => ?_⟩
  rw [hderiv.deriv]
  -- the time part
  have hA : |deriv (fun s => w (b t, s)) t| ≤ C₀ / r ^ 2 := htime w Wn hWn hw hweq
  -- the space part: a bump extension of `w (·, t)` and Cauchy–Schwarz
  obtain ⟨U, hU, -, hsl⟩ := exists_slice_contMDiffOn hWn' hw'
  obtain ⟨g, hg, hgeq⟩ := exists_contMDiff_eventuallyEq_of_contMDiffOn hU hsl
  have hgη : g =ᶠ[𝓝 (b t)] fun y => η r (c.toRegularPartChart (y, ⟨t, hto⟩)) := by
    have hℓ : ContinuousAt (fun y : c.Carrier => (y, t)) (b t) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hgeq, hℓ.preimage_mem_nhds hWn'] with y hy hyW
    rw [hy]
    exact hweq (y, ⟨t, hto⟩) hyW
  have hgr : _root_.Bamler.StdParabolic.funDerivNorm (c.metric t) 1 g (b t) ≤ C₀ / r :=
    hgrad g hg hgη
  have hB := abs_mvfderiv_le_of_funDerivNorm_le (c.metric t) hg hgr
    (gradientFun (c.metric t) (fun q => f (c.toSpaceTime (q, ⟨t, interior_subset hint⟩))) (b t))
  rw [mvfderiv_congr_of_eventuallyEq hgeq] at hB
  have hXG := (Real.sqrt_le_sqrt (hGbd c hint (b t) hpβ)).trans_eq (Real.sqrt_sq hG0)
  have hC : C₀ / r ^ 2 ≤ max C₀ 0 / r ^ 2 :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hC' : C₀ / r ≤ max C₀ 0 / r := div_le_div_of_nonneg_right (le_max_left _ _) hr.le
  have hM : 0 ≤ max C₀ 0 / r := div_nonneg (le_max_right _ _) hr.le
  have hB' : |mvfderiv (𝓡 c.dim) (fun y : c.Carrier => w (y, t)) (b t)
      (-gradientFun (c.metric t) (fun q => f (c.toSpaceTime (q, ⟨t, interior_subset hint⟩)))
        (b t))| ≤ max C₀ 0 / r * G := by
    rw [map_neg, abs_neg]
    refine hB.trans ((mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_left hXG hM
  exact (abs_add_le _ _).trans (add_le_add (hA.trans hC) hB')

end RicciFlow.Bamler.Structure
