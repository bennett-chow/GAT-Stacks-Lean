/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Cancellation of the two kernel derivatives under simultaneous translation -/
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- If translating the later argument has the opposite derivative to
translating the earlier argument, simultaneous translation preserves the
kernel. Joint continuity of the common velocity suffices for the chain rule. -/
theorem closedLine_diagonal_translation_eq {J : Set ℝ} (hJ : IsOpen J) (hj : IsPreconnected J)
    (K D : ℝ → ℝ → ℝ) (hD : ContinuousOn (uncurry D) (J ×ˢ J))
    (hlater : ∀ a ∈ J, ∀ b ∈ J, HasDerivAt (fun r => K r b) (-D a b) a)
    (hearlier : ∀ a ∈ J, ∀ b ∈ J, HasDerivAt (K a) (D a b) b) :
    ∀ a ∈ J, ∀ b ∈ J, K a a = K b b := by
  have rate (r : ℝ) (hr : r ∈ J) : HasDerivAt (fun q => K q q) 0 r := by
    let p : ℝ × ℝ := (r, r)
    let lin := toSpanSingletonLIE ℝ ℝ
    let L (a b : ℝ) := lin (-D a b)
    let R (a b : ℝ) := lin (D a b)
    have H : J ×ˢ J ∈ 𝓝 p := (hJ.prod hJ).mem_nhds ⟨hr, hr⟩
    have hc := hD.continuousAt H
    have h := hasStrictFDerivAt_uncurry_coprod (u := p) (f := K) (f₁ := L) (f₂ := R)
      (Filter.Eventually.mono (p := fun z => z ∈ J ×ˢ J) H fun z hz =>
        (hlater z.1 hz.1 z.2 hz.2).hasFDerivAt)
      (Filter.Eventually.mono (p := fun z => z ∈ J ×ˢ J) H fun z hz =>
        (hearlier z.1 hz.1 z.2 hz.2).hasFDerivAt)
      (lin.continuous.continuousAt.comp hc.neg) (lin.continuous.continuousAt.comp hc)
    have diagonal : HasDerivAt (fun t : ℝ => (t, t)) (1, 1) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_id r)
    have diff := h.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, t)) r diagonal
    change HasDerivAt (fun q => K q q) ((L r r).coprod (R r r) (1, 1)) r at diff
    convert diff using 1
    simp [R, L, lin]
  intro a ha b hb
  exact hJ.is_const_of_deriv_eq_zero hj
    (fun r hr => (rate r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (rate r hr).deriv) ha hb

end RicciFlow.VolumeDichotomy
