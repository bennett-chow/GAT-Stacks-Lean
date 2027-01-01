/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# When does a submanifold of a regular cover project injectively?

Source page: `lower-dimensional-geometric-topology/four-manifolds/descent.html` ("Can we project the
solid torus?"), the items `#project` and `#project-proof` (the test for an embedded projection),
`#collar` (the radial reparametrization) and `#intersections` (the equivariant count).

For a finite regular cover `p : Ẽ → E` with deck group `D`, the fibers of `p` are the `D`-orbits
and `D` acts freely. The page's test: for `F ⊂ Ẽ`, `p|F` is injective exactly when
`F ∩ gF = ∅` for every `g ≠ 1`. Here `p` is modeled by the quotient map to
`MulAction.orbitRel.Quotient`, for any group action:
* disjoint translates always give injectivity (`injOn_of_disjoint`; no freeness needed);
* for a free action, injectivity gives disjoint translates (`disjoint_of_injOn`).
The step from injectivity to an embedding (a continuous injection of a compact space into a
Hausdorff space), the identification of the fibers of a regular cover with the deck orbits, and the
smoothness statements are not proved here.

`#collar`: `r ↦ rⁿ` has derivative `0` at `0` for `n ≥ 2` (`collar_deriv`).

`#intersections`: for a cyclic cover of order `n`, the equivariant count
`λ = Σₖ (Ã · tᵏB̃) tᵏ` has coefficients `c : ZMod n → ℤ`. Changing the lift of `B` cyclically
shifts them, and the ordinary count `A · B = Σₖ c(k)` (the value at `t = 1`) is unchanged by the
shift (`shift_count`). The geometric meaning of the coefficients is not formalized.
-/

namespace RicciFlow.Topology.CoverProjection

/-- **Disjoint translates give an injective projection.** If `F` meets none of its translates
`gF`, `g ≠ 1`, then the quotient map is injective on `F`: two points of `F` in one orbit are
`x = g y`, so `x ∈ F ∩ gF`, which forces `g = 1` and `x = y`. -/
theorem injOn_of_disjoint : ∀ {G X : Type*} [Group G] [MulAction G X] (F : Set X),
    (∀ g : G, g ≠ 1 → Disjoint F ((fun x => g • x) '' F)) →
      Set.InjOn (Quotient.mk (MulAction.orbitRel G X)) F := by
  intro G X _ _ F hF x hx y hy hxy
  have hrel : MulAction.orbitRel G X x y := Quotient.exact hxy
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hrel
  by_cases h1 : g = 1
  · subst h1
    simpa using hg.symm
  · exfalso
    have hd := hF g h1
    exact Set.disjoint_left.mp hd hx ⟨y, hy, hg⟩

/-- **Conversely, for a free action.** If the action is free and the quotient map is injective on
`F`, then `F ∩ gF = ∅` for `g ≠ 1`: a point `g y ∈ F` with `y ∈ F` has the same image as `y`,
so `g y = y`, and freeness gives `g = 1`. Freeness is needed (see the checks file). -/
theorem disjoint_of_injOn : ∀ {G X : Type*} [Group G] [MulAction G X],
    (∀ (g : G) (x : X), g • x = x → g = 1) → ∀ F : Set X,
      Set.InjOn (Quotient.mk (MulAction.orbitRel G X)) F →
        ∀ g : G, g ≠ 1 → Disjoint F ((fun x => g • x) '' F) := by
  intro G X _ _ hfree F hinj g hg
  rw [Set.disjoint_left]
  rintro x hx ⟨y, hy, rfl⟩
  have hxy : y = g • y := hinj hy hx (Quotient.sound ⟨g⁻¹, inv_smul_smul g y⟩)
  exact hg (hfree g y hxy.symm)

/-- **Shifting the lift keeps the ordinary count.** For coefficients `c : ZMod n → ℤ` and any
shift `j`, `Σₖ c(k + j) = Σₖ c(k)`. -/
theorem shift_count : ∀ (n : ℕ) [NeZero n] (c : ZMod n → ℤ) (j : ZMod n),
    ∑ k, c (k + j) = ∑ k, c k := by
  intro n _ c j
  exact Fintype.sum_equiv (Equiv.addRight j) _ _ (fun k => rfl)

/-- **The collar reparametrization.** For `n ≥ 2`, `d/dr (rⁿ) = n rⁿ⁻¹` vanishes at `r = 0`. -/
theorem collar_deriv : ∀ n : ℕ, 2 ≤ n → deriv (fun r : ℝ => r ^ n) 0 = 0 := by
  intro n hn
  rw [deriv_pow_field]
  simp
  omega

end RicciFlow.Topology.CoverProjection
