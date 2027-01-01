/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofAdjoint

/-! Whole-proof SOURCE; not yet compiled. The imaginary pairing is recovered from
canonical J on the first argument. Self-adjointness is proved for the actual graph,
not postulated for a new complex operator. -/
noncomputable section
open Set
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
open Lean Elab Term in
/-- Produce an ordinary explicit application from independent argument elaboration.
All terms remain subject to ordinary kernel verification; no target proposition is admitted. -/
elab "heat_form_app% " f:ident " [" xs:term,* "]" : term => do
  let fn ← elabTerm (← `(@$f)) none
  let args ← xs.getElems.mapM fun x => elabTerm x none
  let mut type ← Meta.inferType fn
  for a in args.extract 0 4 do
    let .forallE _ domain body _ := type | throwError "expected four explicit type arguments"
    unless ← Meta.isDefEq domain (← Meta.inferType a) do
      throwError "the actual type universe does not match the generic type parameter"
    type := body.instantiate1 a
  return mkAppN (← instantiateMVars fn) args

section Bilinear
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Skewness is derived from the same bilinear energy, invariance and H²=-1. -/
theorem bilinear_energy_skew (e : Z →L[ℝ] Z →L[ℝ] ℝ) (H : Z →L[ℝ] Z)
    (hsq : ∀ u, H (H u) = -u) (he : ∀ u v, e (H u) (H v) = e u v)
    (u v : Z) : e (H u) v = -e u (H v) := by
  have h := he u (H v)
  rw [hsq, (e (H u)).map_neg] at h
  linarith
end Bilinear

section Weak
variable {X Y Z W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance genericFormRealInner : InnerProductSpace ℝ Y :=
  InnerProductSpace.rclikeToReal ℂ Y

/-- The actual complex form graph follows from its normalized physical mass and energy.
The imaginary equation is derived using the original rotation and integrated skewness. -/
theorem generic_complexWeakGraph_iff
    (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (J : X →L[ℝ] X) (H : Z →L[ℝ] Z) (M : Z →L[ℝ] X) (P : W → Y)
    (e : Z → Z → ℝ) (en : W → W → ℂ)
    (hTJ : ∀ x, T (J x) = Complex.I • T x)
    (hM : ∀ u, P (V u) = T (M u))
    (hE : ∀ u v, en (V u) (V v) = (e u v : ℂ) + Complex.I * (e (H u) v : ℂ))
    (hMH : ∀ u, M (H u) = J (M u))
    (hskew : ∀ u v, e (H u) v = -e u (H v))
    (hJskew : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) (x h : X) :
    (∃ w : W, P w = T x ∧ ∀ v, en w v = ⟪T h, P v⟫_ℂ) ↔
      ∃ u : Z, M u = x ∧ ∀ v, e u v = ⟪h, M v⟫_ℝ := by
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨u, rfl⟩ := V.surjective w
    refine ⟨u, T.injective ((hM u).symm.trans hw), ?_⟩
    intro v
    have hr := congrArg Complex.re (he (V v))
    rw [hE, hM, normalized_inner_re] at hr
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using hr
  · rintro ⟨u, hu, he⟩
    refine ⟨V u, (hM u).trans (congrArg T hu), ?_⟩
    intro w
    obtain ⟨v, rfl⟩ := V.surjective w
    rw [hE, hM, normalized_inner T J hTJ]
    have hi : e (H u) v = ⟪J h, M v⟫_ℝ := by
      rw [hskew, he, hMH, hJskew]
    rw [he, hi]
/-- The complex variational equation is equivalent to its real part because the
same closed rotation recovers the imaginary test equation. -/
theorem generic_variational_iff
    (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (J : X →L[ℝ] X) (H : Z →L[ℝ] Z) (M : Z →L[ℝ] X) (P : W → Y)
    (e : Z → Z → ℝ) (en : W → W → ℂ)
    (hTJ : ∀ x, T (J x) = Complex.I • T x)
    (hM : ∀ u, P (V u) = T (M u))
    (hE : ∀ u v, en (V u) (V v) = (e u v : ℂ) + Complex.I * (e (H u) v : ℂ))
    (hMH : ∀ u, M (H u) = J (M u))
    (hskew : ∀ u v, e (H u) v = -e u (H v))
    (hJskew : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)
    (r : ℝ) (f : X) (u : Z) :
    (∀ w, en (V u) w + (r : ℂ) * ⟪T (M u), P w⟫_ℂ = ⟪T f, P w⟫_ℂ) ↔
      ∀ v, e u v + r * ⟪M u, M v⟫_ℝ = ⟪f, M v⟫_ℝ := by
  constructor
  · intro he v
    have hr := congrArg Complex.re (he (V v))
    rw [hE, hM] at hr
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
      normalized_inner_re] using hr
  · intro he w
    obtain ⟨v, rfl⟩ := V.surjective w
    rw [hE, hM, normalized_inner T J hTJ, normalized_inner T J hTJ]
    have hr := he v
    have hi : e (H u) v + r * ⟪J (M u), M v⟫_ℝ = ⟪J f, M v⟫_ℝ := by
      have hh := he (H v)
      rw [hskew, hJskew, hJskew, ← hMH]
      linarith
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
    · exact hr
    · exact hi
/-- Taking real parts of the same physical variational equation needs no extra
invariance premise. This is used to inherit actual real variational uniqueness. -/
theorem generic_variational_real
    (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W) (M : Z →L[ℝ] X) (P : W → Y)
    (e : Z → Z → ℝ) (en : W → W → ℂ)
    (hM : ∀ u, P (V u) = T (M u))
    (hE : ∀ u v, (en (V u) (V v)).re = e u v)
    (r : ℝ) (f : X) (u : Z)
    (hw : ∀ w, en (V u) w + (r : ℂ) * ⟪P (V u), P w⟫_ℂ = ⟪T f, P w⟫_ℂ) :
    ∀ v, e u v + r * ⟪M u, M v⟫_ℝ = ⟪f, M v⟫_ℝ := by
  intro v
  have hr := congrArg Complex.re (hw (V v))
  rw [hM, hM] at hr
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, normalized_inner_re, hE] using hr
end Weak
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
