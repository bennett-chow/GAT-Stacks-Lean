/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ChainTrace
import RicciFlow.Analysis.Distribution.LeviTests

/-! # Restriction of the joint Levi expression to a curved disk -/

open Filter Complex
open scoped ContDiff Topology

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Combine the spatial complex structure with the complex parameter. -/
noncomputable def jointComplex (J : E →L[ℝ] E) : (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ) :=
  J.prodMap ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

variable {J : E →L[ℝ] E}

/-- A quarter turn followed by a quarter turn negates every component. -/
theorem jointComplex_sq (sq : ∀ v, J (J v) = -v) (v : E × ℝ × ℝ) :
    jointComplex J (jointComplex J v) = -v := by
  change (J (J v.1), -v.2.1, -v.2.2) = -v
  rw [sq]
  rfl

/-- The curve need only obey Cauchy–Riemann locally at the point of
evaluation. Its full second jet disappears from the result. -/
theorem diskLevi_curve {γ : ℂ → E × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (sq : ∀ v, J (J v) = -v) {z : ℂ}
    (cr : ∀ᶠ w in 𝓝 z, fderiv ℝ γ w I = jointComplex J (fderiv ℝ γ w 1))
    {F : E × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ F) :
    let v := fderiv ℝ γ z 1
    let y := γ z
    diskLevi (F ∘ γ) z = leviTest J F v.1 v.2.1 v.2.2 y.1 y.2.1 y.2.2 := by
  let v := fderiv ℝ γ z 1
  let y := γ z
  have line (d : ℂ) :
      deriv (deriv (fun t : ℝ => (F ∘ γ) (z + t * d))) 0 =
        fderiv ℝ (fderiv ℝ (F ∘ γ)) z d d := line_second_eq_hessian (hf.comp hγ) _ _
  have one := line 1
  simp only [mul_one] at one
  have harm := harmonic_of_cauchy_riemann hγ (jointComplex_sq sq) cr
  have rhs : leviTest J F v.1 v.2.1 v.2.2 y.1 y.2.1 y.2.2 =
      (fderiv ℝ (fderiv ℝ F) y v v +
        fderiv ℝ (fderiv ℝ F) y (jointComplex J v) (jointComplex J v)) / 4 := by
    rw [← line_second_eq_hessian hf, ← line_second_eq_hessian hf]
    rfl
  change diskLevi (F ∘ γ) z = leviTest J F v.1 v.2.1 v.2.2 y.1 y.2.1 y.2.2
  rw [rhs, diskLevi, one, line I, second_composite hγ hf, second_composite hγ hf,
    harm, cr.self_of_nhds, map_neg]
  unfold y v
  ring

end Real
