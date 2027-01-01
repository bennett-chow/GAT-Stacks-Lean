/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.FlowInjectivity
import RicciFlow.Analysis.Integration.Primitive

/-!
# Compatibility of actual histories with different anchors

Actual ODE uniqueness identifies the full past curves when two trajectories
meet at a controlled point. The difference between their finite-history
integrals is exactly the integral between the two anchors. It vanishes when
that earlier forcing segment is zero. Merely satisfying the same transport
equation would not fix this additive constant.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace ParametricODE

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual histories along two solutions meeting at the current point differ
by exactly the forcing accumulated between their two fixed anchors. -/
theorem integral_along_solution_sub_eq {I J : Set ℝ} {V : Set X}
    (hI : IsOpen I) (hc : OrdConnected I) (hJ : IsOpen J) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V))
    {γ η : ℝ → X}
    (hγ : ∀ t ∈ I, HasDerivAt γ (v t (γ t)) t)
    (hη : ∀ t ∈ I, HasDerivAt η (v t (η t)) t)
    (hdom : ∀ t ∈ I, (t, γ t) ∈ J ×ˢ V)
    {f : ℝ × X → F} (hf : ContinuousOn (fun s => f (s, γ s)) I)
    {a b t : ℝ} (ha : a ∈ I) (hb : b ∈ I) (ht : t ∈ I) (he : γ t = η t) :
    (∫ s in a..t, f (s, γ s)) - (∫ s in b..t, f (s, η s)) =
      ∫ s in a..b, f (s, γ s) := by
  have hcurves := solution_eqOn_of_isOpen hI hc hJ hV hv ht hγ hη hdom he
  have hsame : (∫ s in b..t, f (s, η s)) = ∫ s in b..t, f (s, γ s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact congrArg (fun z => f (s, z)) (hcurves (hc.uIcc_subset hb ht hs)).symm
  rw [hsame]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono (hc.uIcc_subset ha hb)).intervalIntegrable)
    ((hf.mono (hc.uIcc_subset hb ht)).intervalIntegrable)
  exact sub_eq_of_eq_add hadd.symm

/-- A genuinely zero earlier forcing segment makes histories with different
anchors agree whenever their actual solutions meet. The zero-history premise
concerns the original forcing, not the desired equality of histories. -/
theorem integral_along_solution_eq_of_zero_between_anchors {I J : Set ℝ} {V : Set X}
    (hI : IsOpen I) (hc : OrdConnected I) (hJ : IsOpen J) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V))
    {γ η : ℝ → X}
    (hγ : ∀ t ∈ I, HasDerivAt γ (v t (γ t)) t)
    (hη : ∀ t ∈ I, HasDerivAt η (v t (η t)) t)
    (hdom : ∀ t ∈ I, (t, γ t) ∈ J ×ˢ V)
    {f : ℝ × X → F} (hf : ContinuousOn (fun s => f (s, γ s)) I)
    {a b t : ℝ} (ha : a ∈ I) (hb : b ∈ I) (ht : t ∈ I) (he : γ t = η t)
    (hzero : ∀ s ∈ uIcc a b, f (s, γ s) = 0) :
    (∫ s in a..t, f (s, γ s)) = ∫ s in b..t, f (s, η s) := by
  rw [← sub_eq_zero, integral_along_solution_sub_eq hI hc hJ hV hv hγ hη hdom hf ha hb ht he]
  calc
    _ = ∫ _ in a..b, (0 : F) := intervalIntegral.integral_congr hzero
    _ = 0 := intervalIntegral.integral_zero

end ParametricODE
