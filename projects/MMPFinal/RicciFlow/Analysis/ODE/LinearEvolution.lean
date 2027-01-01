/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.Flow.Interval
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Kernel constancy and invertibility for actual linear evolution

An operator family satisfying `W' = A ∘ W` has constant kernel on its actual
connected time interval. In finite dimension, an initially invertible
endomorphism remains invertible. The proofs use uniqueness of actual vector
solutions and do not assume an inverse evolution or a fundamental matrix.
-/

noncomputable section
open Set
open DifferentialGeometry.Analysis.ODE.Flow

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The kernel of an operator solution of `W' = A ∘ W` is constant on a
connected interval. Rectangular operators and interval endpoints are allowed. -/
theorem ker_eq_of_hasDerivWithinAt_eq_comp {I : Set ℝ} (hI : OrdConnected I)
    {A : ℝ → F →L[ℝ] F} (hA : ContinuousOn A I) {W : ℝ → E →L[ℝ] F}
    (hW : ∀ t ∈ I, HasDerivWithinAt W ((A t).comp (W t)) I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : (W s).ker = (W t).ker := by
  have hprop {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) {x : E} (hx : W a x = 0) :
      W b x = 0 := by
    have hpath : ∀ u ∈ I, HasDerivWithinAt (fun r => W r x) (A u (W u x)) I u := by
      intro u hu
      simpa using (hW u hu).clm_apply (hasDerivWithinAt_const u I x)
    have hzero : ∀ u ∈ I,
        HasDerivWithinAt (fun _ : ℝ => (0 : F)) (A u 0) I u := by
      intro u _
      simpa using hasDerivWithinAt_const u I (0 : F)
    exact linear_ode_unique_on_interval hI ha hA hpath hzero hx hb
  ext x
  exact ⟨hprop hs ht, hprop ht hs⟩

/-- A finite-dimensional operator solution of `W' = A ∘ W` that is invertible
at one time is invertible throughout its connected interval. -/
theorem isInvertible_of_hasDerivWithinAt_eq_comp [FiniteDimensional ℝ E]
    {I : Set ℝ} (hI : OrdConnected I) {A : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A I) {W : ℝ → E →L[ℝ] E}
    (hW : ∀ t ∈ I, HasDerivWithinAt W ((A t).comp (W t)) I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hinv : (W s).IsInvertible) :
    (W t).IsInvertible := by
  obtain ⟨B, hB⟩ := hinv
  have hker : (W t).ker = ⊥ := by
    rw [← ker_eq_of_hasDerivWithinAt_eq_comp hI hA hW hs ht, ← hB]
    exact LinearMap.ker_eq_bot.mpr B.injective
  have hi : Function.Injective (W t) := LinearMap.ker_eq_bot.mp hker
  have hb : Function.Bijective (W t) :=
    ⟨hi, (LinearMap.injective_iff_surjective (f := (W t).toLinearMap)).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective (W t).toLinearMap hb).toContinuousLinearEquiv, by ext; rfl⟩

end ContinuousLinearMap
