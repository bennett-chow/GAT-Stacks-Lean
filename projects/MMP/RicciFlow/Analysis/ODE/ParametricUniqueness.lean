/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness

/-! Qualified overlap and restart laws for actual nonautonomous ODE solutions. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.Analysis.ODE.Flow

namespace ParametricODE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two actual curves with equal data agree while the reference curve
remains in the smooth domain. -/
theorem solution_eqOn {J : Set ℝ} {V : Set X} (hJ : IsOpen J) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V))
    {f g : ℝ → X} {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v t (g t)) t)
    (hdom : ∀ t ∈ Ioo a b, (t, f t) ∈ J ×ˢ V) (hinit : f τ = g τ) :
    EqOn f g (Ioo a b) := by
  have h := orbit_unique_on (hJ.prod hV)
    (contDiffOn_const.prodMk hv) hτ
    (fun t ht => (hasDerivAt_id t).prodMk (hf t ht))
    (fun t ht => (hasDerivAt_id t).prodMk (hg t ht)) hdom
    (show (τ, f τ) = (τ, g τ) by rw [hinit])
  intro t ht
  exact congrArg Prod.snd (h ht)

/-- Restarting shifts the time argument of the field; all domain conditions remain explicit. -/
theorem solution_restart_eqOn {J : Set ℝ} {V : Set X} (hJ : IsOpen J) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V))
    {f g : ℝ → X} {a b τ : ℝ} (hzero : (0 : ℝ) ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v (τ + t) (f (τ + t))) (τ + t))
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v (τ + t) (g t)) t)
    (hdom : ∀ t ∈ Ioo a b, (τ + t, f (τ + t)) ∈ J ×ˢ V)
    (hinit : f τ = g 0) : EqOn (fun t => f (τ + t)) g (Ioo a b) := by
  have hs : IsOpen ((fun t : ℝ => τ + t) ⁻¹' J) :=
    hJ.preimage (continuous_const.add continuous_id)
  have hvshift : ContDiffOn ℝ 1 (fun q : ℝ × X => v (τ + q.1) q.2)
      (((fun t : ℝ => τ + t) ⁻¹' J) ×ˢ V) :=
    hv.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hq => ⟨hq.1, hq.2⟩)
  apply solution_eqOn (v := fun t x => v (τ + t) x) hs hV hvshift hzero ?_ hg hdom
  · simpa only [add_zero] using hinit
  · intro t ht
    simpa only [Function.comp_def, zero_add, one_smul] using
      (hf t ht).scomp t ((hasDerivAt_const t τ).add (hasDerivAt_id t))

/-- Actual overlap identities imply equality of every joint spatial jet on an open overlap. -/
theorem iteratedFDeriv_solution_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Set W} (hA : IsOpen A) {J : Set ℝ} {V : Set X}
    (hJ : IsOpen J) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V))
    {f g : W → ℝ → X} {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    (hf : ∀ w ∈ A, ∀ t ∈ Ioo a b, HasDerivAt (f w) (v t (f w t)) t)
    (hg : ∀ w ∈ A, ∀ t ∈ Ioo a b, HasDerivAt (g w) (v t (g w t)) t)
    (hdom : ∀ w ∈ A, ∀ t ∈ Ioo a b, (t, f w t) ∈ J ×ˢ V)
    (hinit : ∀ w ∈ A, f w τ = g w τ) (m : ℕ) {q : ℝ × W}
    (hq : q ∈ Ioo a b ×ˢ A) :
    iteratedFDeriv ℝ m (fun z : ℝ × W => f z.2 z.1) q =
      iteratedFDeriv ℝ m (fun z : ℝ × W => g z.2 z.1) q := by
  have he : (fun z : ℝ × W => f z.2 z.1) =ᶠ[𝓝 q]
      (fun z : ℝ × W => g z.2 z.1) := by
    filter_upwards [(isOpen_Ioo.prod hA).mem_nhds hq] with z hz
    exact solution_eqOn hJ hV hv hτ (hf z.2 hz.2) (hg z.2 hz.2)
      (hdom z.2 hz.2) (hinit z.2 hz.2) hz.1
  exact (he.iteratedFDeriv ℝ m).eq_of_nhds

end ParametricODE
