/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # The Poincaré lemma for closed 1-forms on convex open sets

Source: DG Stacks, `differential-forms/#closed-exact-forms` (the book proves exact ⇒ closed;
this file supplies the converse in degree one).

Let `E` and `F` be real normed spaces, `F` complete, and let `U ⊆ E` be open and convex with a
base point `c ∈ U`. A 1-form on `E` with values in `F` is a map `ω : E → E [⋀^Fin 1]→L[ℝ] F`;
its exterior derivative is Mathlib's `extDerivWithin`, normalized by
`dω(x; u, w) = Dω(x)(u)(w) - Dω(x)(w)(u)`. The form is *closed* on `U` if `dω = 0` there.

**Theorem.** If `ω` is `C^{r+1}` on `U` and closed on `U`, then the radial integral
`f(x) = ∫₀¹ ω(c + t (x - c)) (x - c) dt`, viewed as a 0-form, is `C^{r+2}` on `U` and
satisfies `df = ω` on `U`. So a closed 1-form on a convex open set is exact.

The proof has two parts.
1. `fderiv_symm_of_extDerivWithin_eq_zero`: on an open set, `dω(x) = 0` says exactly that the
   derivative of `ω` is symmetric, `Dω(x)(u)(w) = Dω(x)(w)(u)`.
2. With that symmetry, Mathlib's convex Poincaré lemma
   (`Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric`, proved
   with the divergence theorem on a square) says that the curve integral of `ω` along the
   segment from `c` to `x` has derivative `ω(x)`. That curve integral is the radial integral.
-/

open Set

namespace RicciFlow.Analysis.PoincareLemma

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Closedness is symmetry of the derivative.** Let `ω` be a 1-form, differentiable at a
point `x` of an open set `U`. If `dω(x) = 0` (with `d` computed within `U`), then the
derivative of `ω` at `x` is symmetric:
the derivative in direction `u` of `y ↦ ω(y)(w)` equals the derivative in direction `w` of
`y ↦ ω(y)(u)`. Openness of `U` is used to replace the derivative within `U` by the
derivative at `x`; differentiability is used to expand `dω` by `extDeriv_apply`. -/
theorem fderiv_symm_of_extDerivWithin_eq_zero {ω : E → E [⋀^Fin 1]→L[ℝ] F} {U : Set E}
    {x : E} (hU : IsOpen U) (hx : x ∈ U) (hd : DifferentiableAt ℝ ω x)
    (h0 : extDerivWithin ω U x = 0) (u w : E) :
    fderiv ℝ ω x u (fun _ => w) = fderiv ℝ ω x w (fun _ => u) := by
  have hext : extDeriv ω x = 0 := by
    rw [← h0, extDerivWithin, extDeriv, fderivWithin_of_isOpen hU hx]
  have h2 : extDeriv ω x ![u, w] = 0 := by rw [hext]; rfl
  rw [extDeriv_apply hd, Fin.sum_univ_two] at h2
  have e0 : Fin.removeNth 0 ![u, w] = fun _ => w := by
    funext i; fin_cases i; rfl
  have e1 : Fin.removeNth 1 ![u, w] = fun _ => u := by
    funext i; fin_cases i; rfl
  rw [e0, e1, fderiv_continuousAlternatingMap_apply_const_apply hd,
    fderiv_continuousAlternatingMap_apply_const_apply hd] at h2
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h2)

/-- **Poincaré lemma for 1-forms on a convex open set.**

Let `U ⊆ E` be open and convex, `c ∈ U`, and let `ω` be a `C^{r+1}` 1-form on `U` (for some
`r : ℕ∞`) which is closed, `dω = 0` on `U`. Put
`f(x) = ∫₀¹ ω(c + t (x - c)) (x - c) dt`, the integral of `ω` along the segment from `c`
to `x`, regarded as a 0-form. Then `f` is `C^{r+2}` on `U` and `df = ω` on `U`.

Hypotheses: convexity and `c ∈ U` keep every segment `[c, x]` inside `U`, where `ω` is defined
and closed; closedness gives the symmetry of `Dω` needed for `df = ω`; openness lets
`extDerivWithin` agree with the ordinary derivative; completeness of `F` is needed for the
Bochner integral. -/
theorem exact_of_closed_convex [CompleteSpace F] {U : Set E} {c : E} {r : ℕ∞}
    {ω : E → E [⋀^Fin 1]→L[ℝ] F}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hc : c ∈ U)
    (hω : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) ω U)
    (hclosed : ∀ x ∈ U, extDerivWithin ω U x = 0) :
    ContDiffOn ℝ ((r : WithTop ℕ∞) + 2)
        (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
          (∫ t in (0 : ℝ)..1, ω (c + t • (x - c)) (fun _ => x - c))) U ∧
      ∀ x ∈ U,
        extDerivWithin
          (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
            (∫ t in (0 : ℝ)..1, ω (c + t • (x - c)) (fun _ => x - c))) U x = ω x := by
  -- `L` identifies linear maps `E →L F` with 1-forms; `ω'` is `ω` read as linear maps.
  set L := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1) with hL
  set ω' : E → E →L[ℝ] F := fun y => L.symm (ω y) with hω'
  have hω'apply : ∀ y v, ω' y v = ω y (fun _ => v) := by
    intro y v
    simp only [hω', hL]
    rfl
  have hω'cd : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) ω' U :=
    L.symm.contDiff.comp_contDiffOn hω
  have hωd : DifferentiableOn ℝ ω U := hω.differentiableOn (by simp)
  have hω'd : DifferentiableOn ℝ ω' U := hω'cd.differentiableOn (by simp)
  -- the radial integral is the curve integral of `ω'` along the segment
  set g : E → F := fun x => ∫ t in (0 : ℝ)..1, ω (c + t • (x - c)) (fun _ => x - c) with hg
  have hgcurve : g = fun x => ∫ᶜ y in .segment c x, ω' y := by
    funext x
    rw [curveIntegral_segment]
    simp only [hg, hω'apply, AffineMap.lineMap_apply_module', add_comm]
  -- the symmetry of `Dω'`
  have hsymm : ∀ a ∈ U, ∀ u ∈ tangentConeAt ℝ U a, ∀ w ∈ tangentConeAt ℝ U a,
      fderiv ℝ ω' a u w = fderiv ℝ ω' a w u := by
    intro a ha u _ w _
    have hda : DifferentiableAt ℝ ω a := hωd.differentiableAt (hUo.mem_nhds ha)
    have hD : fderiv ℝ ω' a = (L.symm : (E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] E →L[ℝ] F).comp
        (fderiv ℝ ω a) :=
      ((L.symm : (E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] E →L[ℝ] F).hasFDerivAt.comp a
        hda.hasFDerivAt).fderiv
    have key := fderiv_symm_of_extDerivWithin_eq_zero hUo ha hda (hclosed a ha) u w
    rw [hD]
    simpa [hL] using key
  have hprim : ∀ b ∈ U, HasFDerivAt g (ω' b) b := by
    intro b hb
    rw [hgcurve]
    refine (hUc.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (dω := fun a => fderiv ℝ ω' a) (fun x hx => ?_) hsymm hc hb).hasFDerivAt
      (hUo.mem_nhds hb)
    exact ((hω'd x hx).differentiableAt (hUo.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  -- regularity of `g`
  have hgcd : ContDiffOn ℝ ((r : WithTop ℕ∞) + 2) g U := by
    have h2 : ((r : WithTop ℕ∞) + 2) = ((r : WithTop ℕ∞) + 1) + 1 := by
      rw [add_assoc, one_add_one_eq_two]
    rw [h2, contDiffOn_succ_iff_fderiv_of_isOpen hUo]
    refine ⟨fun x hx => (hprim x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · exact hω'cd.congr fun x hx => (hprim x hx).fderiv
  set K := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0) with hK
  refine ⟨?_, fun x hx => ?_⟩
  · exact K.contDiff.comp_contDiffOn hgcd
  · rw [extDerivWithin_constOfIsEmpty g (hUo.uniqueDiffWithinAt hx),
      fderivWithin_of_isOpen hUo hx, (hprim x hx).fderiv]
    simp only [hω', hL]
    exact L.apply_symm_apply (ω x)

end RicciFlow.Analysis.PoincareLemma
