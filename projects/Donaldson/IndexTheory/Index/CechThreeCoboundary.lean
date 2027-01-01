import IndexTheory.Index.CechSingularColumns
import Mathlib.Tactic.Linter

/-!
# S00a, G4: integral Čech 3-cocycles are coboundaries when `H³(M; ℤ) = 0`

Let `U : ι → Set M` be an open cover of a topological space `M` whose nonempty intersections of
at most three members are contractible. If the integral singular cohomology `H³(M; ℤ)` vanishes,
then every integral Čech 3-cocycle `n` of `U` (alternating sums over nonempty quintuple
intersections vanish) is a Čech coboundary on the nonempty quadruple intersections
(`cech_three_coboundary`). The index type `ι` is arbitrary.

The proof is the zig-zag in the Čech–singular double complex of `CechSingularDouble`:
rows are exact by the contracting homotopy (`exists_eq_cechD`, `exists_eq_small`), the small
complex is exact in degree `3` (`exists_eq_simplexCoboundary_small`, using `H³(M; ℤ) = 0`), and
the columns over intersections of at most three members are exact in degrees `2`, `1`
(`exists_eq_vertD`) and `0` (`exists_eq_const`).
-/

noncomputable section

open CategoryTheory DifferentialGeometry.Topology Set

namespace IndexTheory.Index.CechSingular

universe u v

variable {M : Type u} [TopologicalSpace M] {ι : Type v}

/-- **G4.** If `H³(M; ℤ) = 0` and the nonempty intersections of at most three members of an open
cover are contractible, then every integral Čech 3-cocycle of the cover is a Čech coboundary on the
nonempty quadruple intersections. -/
theorem cech_three_coboundary (U : ι → Set M)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hH3 : Subsingleton (integralSingularCohomology 3 M))
    (hcontr : ∀ p (σ : Fin (p + 1) → ι), p ≤ 2 → (cov U σ).Nonempty →
      ContractibleSpace ↥(cov U σ))
    (n : (Fin 4 → ι) → ℤ)
    (hn : ∀ τ : Fin 5 → ι, (cov U τ).Nonempty →
      ∑ j : Fin 5, (-1 : ℤ) ^ (j : ℕ) * n (τ ∘ j.succAbove) = 0) :
    ∃ m : (Fin 3 → ι) → ℤ, ∀ σ : Fin 4 → ι, (cov U σ).Nonempty →
      n σ = ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) * m (σ ∘ j.succAbove) := by
  -- the starting cochain in bidegree `(3, 0)`
  let c3 : (Fin (2 + 2) → ι) → integralSingularSimplex 0 M → ℤ := fun σ _ => n σ
  -- row `(3, 0)`
  obtain ⟨b2, hb2⟩ := exists_eq_cechD U (p := 2) (q := 0) c3 fun τ s hs =>
    hn τ ((simplexImage_nonempty 0 s).mono hs)
  -- row `(2, 1)`
  obtain ⟨b1, hb1⟩ := exists_eq_cechD U (p := 1) (q := 1) (vertD b2) fun τ s hs => by
    rw [cechD_vertD, vertD_congr U (fun σ s hs => (hb2 σ s hs).symm) τ s hs]
    exact simplexCoboundary_const (n τ) s
  -- row `(1, 2)`
  obtain ⟨b0, hb0⟩ := exists_eq_cechD U (p := 0) (q := 2) (vertD b1) fun τ s hs => by
    rw [cechD_vertD, vertD_congr U (fun σ s hs => (hb1 σ s hs).symm) τ s hs, vertD_vertD]
    rfl
  -- augmentation row `(0, 3)`
  obtain ⟨z, hz⟩ := exists_eq_small U (q := 3) (vertD b0) fun τ s hs => by
    rw [cechD_vertD, vertD_congr U (fun σ s hs => (hb0 σ s hs).symm) τ s hs, vertD_vertD]
    rfl
  -- `z` is a small cocycle
  have hzc : ∀ s : integralSingularSimplex 4 M, (∃ i, simplexImage 4 s ⊆ U i) →
      simplexCoboundary 3 z s = 0 := by
    rintro s ⟨i, hi⟩
    have hs : simplexImage 4 s ⊆ cov U (fun _ : Fin (0 + 1) => i) :=
      (subset_cov_iff U _ _).2 fun _ => hi
    have h := vertD_congr U (c := vertD b0) (c' := smallRestrict z) hz _ s hs
    rw [vertD_vertD] at h
    exact h.symm
  -- small `H³ = 0`
  obtain ⟨y, hy⟩ := exists_eq_simplexCoboundary_small U hU hcover 2 hH3 z hzc
  -- column `(0, 2)`: `H²` of the members vanishes
  let e0 : (Fin (0 + 1) → ι) → integralSingularSimplex 2 M → ℤ := b0 - smallRestrict y
  obtain ⟨a0, ha0⟩ := exists_eq_vertD U (p := 0) (q := 1)
    (fun σ => cohomology_subsingleton_of_contractible _ (hcontr 0 σ (by norm_num)) 2
      (by norm_num)) e0
    fun σ s hs => by
      have hsmall : ∃ i, simplexImage 3 s ⊆ U i := ⟨σ 0, fun x hx => hs hx 0⟩
      simp only [e0, vertD_sub, vertD_smallRestrict, Pi.sub_apply]
      rw [hz σ s hs, hy s hsmall]
      exact sub_self _
  -- column `(1, 1)`: `H¹` of the double intersections vanishes
  let e1 : (Fin (1 + 1) → ι) → integralSingularSimplex 1 M → ℤ := b1 - cechD a0
  obtain ⟨a1, ha1⟩ := exists_eq_vertD U (p := 1) (q := 0)
    (fun σ => cohomology_subsingleton_of_contractible _ (hcontr 1 σ (by norm_num)) 1
      one_ne_zero) e1
    fun σ s hs => by
      simp only [e1, vertD_sub, ← cechD_vertD, Pi.sub_apply]
      rw [hb0 σ s hs, cechD_congr U (fun σ s hs => (ha0 σ s hs).symm) σ s hs]
      simp only [e0, cechD_sub, cechD_smallRestrict, Pi.sub_apply, Pi.zero_apply, sub_zero,
        sub_self]
  -- column `(2, 0)`: the triple intersections are path-connected
  let e2 : (Fin (2 + 1) → ι) → integralSingularSimplex 0 M → ℤ := b2 - cechD a1
  obtain ⟨m, hm⟩ := exists_eq_const U (p := 2)
    (fun σ hne => by
      have := hcontr 2 σ le_rfl hne
      infer_instance) e2
    fun σ s hs => by
      simp only [e2, vertD_sub, ← cechD_vertD, Pi.sub_apply]
      rw [hb1 σ s hs, cechD_congr U (fun σ s hs => (ha1 σ s hs).symm) σ s hs]
      simp only [e1, cechD_sub, cechD_cechD, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_self]
  -- evaluate at a vertex of each nonempty quadruple intersection
  refine ⟨m, fun σ hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  let s0 : integralSingularSimplex 0 M := TopCat.toSSetObj₀Equiv.symm x
  have hs0 : simplexImage 0 s0 ⊆ cov U σ :=
    (simplexImage_vertex x).trans (singleton_subset_iff.2 hx)
  have h1 : n σ = cechD b2 σ s0 := hb2 σ s0 hs0
  have h2 : cechD b2 σ s0 = cechD e2 σ s0 := by
    simp only [e2, cechD_sub, cechD_cechD, Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm _ s0 (hs0.trans (cov_comp_subset U σ _))]

end IndexTheory.Index.CechSingular

#lint- only unusedArguments simpNF checkType synTaut
