/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofNormalization

/-! Whole-proof implementation SOURCE; no frontend has been allocated yet.
Normalize the actual physical maps on their existing real structures. In particular,
we do not replace the inherited real graph module by an unproved scalar restriction. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof

/-- Normalization of the two actual maps is algebraic. The unnormalized factor-two
pairing and mass identities are the existing upstream facts, not the target conclusions. -/
theorem generic_normalization
    {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (F : X →L[ℝ] Y) (K : Z →L[ℝ] W) (P : W →L[ℂ] Y) (M : Z →L[ℝ] X)
    (J : X →L[ℝ] X) (H : Z →L[ℝ] Z)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hW : ∀ (r : ℝ) (w : W), (r : ℂ) • w = r • w)
    (hFn : ∀ x, ‖F x‖ ^ 2 = 2 * ‖x‖ ^ 2) (hFs : Function.Surjective F)
    (hKn : ∀ u, ‖K u‖ ^ 2 = 2 * ‖u‖ ^ 2) (hKs : Function.Surjective K)
    (hFJ : ∀ x, F (J x) = Complex.I • F x)
    (hKJ : ∀ u, K (H u) = Complex.I • K u)
    (hPK : ∀ u, P (K u) = F (M u))
    (en : W → W → ℂ) (er : Z → Z → ℂ)
    (hl : ∀ c u v, en (c • u) v = star c * en u v)
    (hr : ∀ c u v, en u (c • v) = c * en u v)
    (he : ∀ u v, en (K u) (K v) = 2 * er u v) :
    ∃ (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W),
      (∀ x, T x = ((Real.sqrt 2)⁻¹ : ℝ) • F x) ∧
      (∀ u, V u = ((Real.sqrt 2)⁻¹ : ℝ) • K u) ∧
      (∀ x, T (J x) = Complex.I • T x) ∧
      (∀ u, V (H u) = Complex.I • V u) ∧
      (∀ u, P (V u) = T (M u)) ∧ ∀ u v, en (V u) (V v) = er u v := by
  let T := normalizedRealEquiv F hFn hFs
  let V := normalizedRealEquiv K hKn hKs
  let s : ℝ := (Real.sqrt 2)⁻¹
  have ht : ∀ x, T x = s • F x := fun _ => rfl
  have hv : ∀ u, V u = s • K u := fun _ => rfl
  refine ⟨T, V, ht, hv, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [ht, ht, hFJ, ← hY, ← hY, smul_comm]
  · intro u
    rw [hv, hv, hKJ, ← hW, ← hW, smul_comm]
  · intro u
    rw [hv, ← hW, P.map_smul, hPK, hY, ht]
  · intro u v
    rw [hv, hv, ← hW, ← hW, hl, hr, he]
    exact inverse_sqrt_two_pairing (er u v)
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
