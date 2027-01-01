import IndexTheory.DeRham.SmoothSingularHomotopy
import Mathlib.Tactic.Linter

/-!
# Prequantization (S4): the integral prism

On a smoothly contractible manifold `N` (a smooth homotopy `F : ℝ × N → N` from a constant map
`F (0, ·) = c` to the identity `F (1, ·) = id`), a real smooth singular `1`-cochain `W` whose
coboundary takes integer values is, up to an integer-valued cochain, a coboundary:
`W - δP` is integer-valued with `P := prismOperator F 0 W`
(`exists_sub_smoothCoboundary_mem_intReal`). Indeed the prism identity gives
`W - δ(P W) = P(δW) + W(c)`, where `P(δW)` is a signed sum of values of `δW` and
`W(c) = δW(c)` on the constant simplices at `c`.

The statement for star-shaped open subsets of a normed space uses `starContraction`
(`exists_sub_smoothCoboundary_mem_intReal_of_starConvex`).
-/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace IndexTheory.Index.PrequantizationProof

open IndexTheory.DeRham

/-- The integers, as an additive subgroup of `ℝ`. -/
abbrev intReal : AddSubgroup ℝ := (Int.castAddHom ℝ).range

theorem intCast_mem_intReal (n : ℤ) : (n : ℝ) ∈ intReal := ⟨n, rfl⟩

theorem neg_one_pow_mul_mem_intReal {a : ℝ} (ha : a ∈ intReal) (n : ℕ) :
    (-1 : ℝ) ^ n * a ∈ intReal := by
  obtain ⟨m, rfl⟩ := ha
  exact ⟨(-1) ^ n * m, by simp⟩

section Prism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : ℝ × M → M} {c : M}

/-- The prism operator of an integer-valued cochain is integer-valued. -/
theorem prismOperator_mem_intReal (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F) (n : ℕ)
    {w : SmoothCochain I M (n + 1)} (hw : ∀ τ, w τ ∈ intReal) (σ : SmoothSimplex I M n) :
    prismOperator hF n w σ ∈ intReal := by
  rw [prismOperator_apply]
  exact AddSubgroup.sum_mem _ fun i _ => neg_one_pow_mul_mem_intReal (hw _) _

/-- **Integral prism in degree one.** On a smoothly contractible manifold, a `1`-cochain with
integer-valued coboundary differs from a coboundary by an integer-valued cochain. -/
theorem exists_sub_smoothCoboundary_mem_intReal (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c) (h1 : ∀ x, F (1, x) = x) (W : SmoothCochain I M 1)
    (hW : ∀ τ, smoothCoboundary 1 W τ ∈ intReal) :
    ∃ P : SmoothCochain I M 0, ∀ σ, W σ - smoothCoboundary 0 P σ ∈ intReal := by
  refine ⟨prismOperator hF 0 W, fun σ => ?_⟩
  have h := congrFun (smoothCoboundary_prismOperator_add hF 0 W) σ
  rw [smoothPullback_slice_of_eq_id hF h1, smoothPullback_slice_of_eq_const hF h0] at h
  simp only [Pi.add_apply, Pi.sub_apply] at h
  have hc : W (SmoothSimplex.const c 1) ∈ intReal := by
    have h2 := hW (SmoothSimplex.const c 2)
    rw [smoothCoboundary_apply] at h2
    simp only [SmoothSimplex.const_face] at h2
    convert h2 using 1
    simp [Fin.sum_univ_succ]
  have hp := prismOperator_mem_intReal hF 1 hW σ
  have heq : W σ - smoothCoboundary 0 (prismOperator hF 0 W) σ =
      prismOperator hF 1 (smoothCoboundary 1 W) σ + W (SmoothSimplex.const c 1) := by
    linarith
  rw [heq]
  exact add_mem hp hc

end Prism

section StarConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : TopologicalSpace.Opens E} {c : E}

/-- **Integral prism on a star-shaped open set.** -/
theorem exists_sub_smoothCoboundary_mem_intReal_of_starConvex
    (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U) (W : SmoothCochain 𝓘(ℝ, E) U 1)
    (hW : ∀ τ, smoothCoboundary 1 W τ ∈ intReal) :
    ∃ P : SmoothCochain 𝓘(ℝ, E) U 0, ∀ σ, W σ - smoothCoboundary 0 P σ ∈ intReal :=
  exists_sub_smoothCoboundary_mem_intReal (contMDiff_starContraction hU)
    (starContraction_zero hU hc) (starContraction_one hU) W hW

end StarConvex

end IndexTheory.Index.PrequantizationProof

#lint- only unusedArguments simpNF checkType synTaut
