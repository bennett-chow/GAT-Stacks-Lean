/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Complex.Basic

/-!
# Two-forms on a surface are closed

Source: DG Stacks, *Complex Geometry · Metrics, curvature and area on a Riemann surface*
(`complex-geometry/kahler-geometry/riemann-surfaces.html`, passage after `#top-degree-area`).

In a holomorphic chart `z = x + iy` a Hermitian metric is `g = a(dx² + dy²)` with fundamental form
`ω = a dx ∧ dy`. The page says: "Its exterior derivative is a three-form and therefore zero.
Thus every Hermitian metric on a Riemann surface is Kähler."

We check the linear-algebra fact and its consequence for Mathlib's exterior derivative
`extDeriv` (`Mathlib.Analysis.Calculus.DifferentialForm.Basic`), which needs no smoothness:

* `alternating_eq_zero`: on a finite-dimensional real space of dimension `< n`, every continuous
  alternating `n`-linear map is zero, because `n` vectors there are linearly dependent.
* `extDeriv_eq_zero`, `extDerivWithin_eq_zero`: on a space of dimension `≤ n`, the exterior
  derivative of every `n`-form vanishes at every point (and within every set).
* `chart_two_form_closed`: in a chart of a Riemann surface, `ℂ` as a real plane, every two-form
  `ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ` has `dω = 0`; in particular `a dx ∧ dy`, so in a chart the
  fundamental form of every Hermitian metric is closed (see the next paragraph for what is not
  formalized).

Not proved here: the identification `ω = a dx ∧ dy` (proposed separately, `#top-degree-area`) and
the global manifold statement; the page's argument is chartwise, and closedness is local. No
smoothness of `ω` is assumed: `extDeriv` uses `fderiv`, but its value is an `(n + 1)`-form on a
space of dimension `≤ n`, hence zero whatever `fderiv` returns.
-/

namespace RicciFlow.Complex.SurfaceFormsClosed

/-- **Too many vectors.** On a real space of dimension `< n`, every continuous alternating
`n`-linear map vanishes. -/
theorem alternating_eq_zero :
    ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ),
      Module.finrank ℝ E < n → ∀ f : E [⋀^Fin n]→L[ℝ] F, f = 0 := by
  intro E F _ _ _ _ _ n hn f
  ext v
  have hdep : ¬LinearIndependent ℝ v := by
    intro hv
    have := hv.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  exact f.toAlternatingMap.map_linearDependent v hdep

/-- **The exterior derivative of a top-degree form vanishes.** -/
theorem extDeriv_eq_zero :
    ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ),
      Module.finrank ℝ E ≤ n → ∀ (ω : E → E [⋀^Fin n]→L[ℝ] F) (x : E), extDeriv ω x = 0 := by
  intro E F _ _ _ _ _ n hn ω x
  exact alternating_eq_zero (n + 1) (Nat.lt_succ_of_le hn) _

/-- **The same within a set.** -/
theorem extDerivWithin_eq_zero :
    ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ),
      Module.finrank ℝ E ≤ n →
        ∀ (ω : E → E [⋀^Fin n]→L[ℝ] F) (s : Set E) (x : E), extDerivWithin ω s x = 0 := by
  intro E F _ _ _ _ _ n hn ω s x
  exact alternating_eq_zero (n + 1) (Nat.lt_succ_of_le hn) _

/-- **Every two-form on `ℂ`, viewed as a real plane, is closed**, so in any holomorphic chart.
This is the chartwise step behind the page's "every Hermitian metric on a Riemann surface is
Kähler"; the manifold statement and `ω = a dx ∧ dy` are not formalized here. -/
theorem chart_two_form_closed :
    ∀ (ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (z : ℂ), extDeriv ω z = 0 := by
  intro ω z
  exact extDeriv_eq_zero 2 (by rw [Complex.finrank_real_complex]) ω z

end RicciFlow.Complex.SurfaceFormsClosed
