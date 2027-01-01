/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientGram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Projection for the actual spacetime gradient pairing

The Gram matrix and mixed pairings use the same time band, kernel and metric.
The coefficient formula does not require orthonormality on that band. Smoothness
on the compact spatial manifold supplies the integrability needed to expand
the pairing; no linearity of a nonintegrable Bochner integral is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Matrix

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Expanding the actual pairing with a residual gives its Gram residual. -/
theorem integral_gradient_residual_eq_gram
    {ι : Type*} [Fintype ι] {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ι → ℝ → M → ℝ) (h : ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h)
      (Icc s d ×ˢ univ)) (c : ι → ℝ) (i : ι) :
    (∫ t in s..d, ∫ x, (g t).inner x
      (gradientFun (g t) (u i t) x)
      (gradientFun (g t) (h t - ∑ j, c j • u j t) x)
        ∂conjugateKernelMeasure g K T p t) =
      (∫ t in s..d, ∫ x, (g t).inner x
        (gradientFun (g t) (u i t) x) (gradientFun (g t) (h t) x)
          ∂conjugateKernelMeasure g K T p t) -
        (gradientGram g K T p s d u *ᵥ c) i := by
  classical
  let w : Option ι → ℝ → M → ℝ := fun j => j.elim h u
  let e : Option ι → ℝ := fun j => j.elim 1 (fun k => -c k)
  have hw (j : Option ι) :
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (w j))
        (Icc s d ×ˢ univ) := by
    cases j with
    | none => exact hh
    | some j => exact hu j
  have hleft (t : ℝ) : (∑ j, (Pi.single (some i) 1 : Option ι → ℝ) j • w j t) =
      u i t := by
    simp [Pi.single_apply, w]
  have hright (t : ℝ) : (∑ j, e j • w j t) = h t - ∑ j, c j • u j t := by
    simp [Fintype.sum_option, e, w, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have he := integral_gradient_pairing_sum_smul hK hg has hsd hdT hTb p w hw
    (Pi.single (some i) 1) e
  simp_rw [hleft, hright] at he
  rw [he, Finset.sum_eq_single (some i)]
  swap
  · intro j _ hji
    simp [hji]
  swap
  · simp
  simp only [Pi.single_eq_same, one_mul]
  simp only [Fintype.sum_option, e, Option.elim_none, Option.elim_some,
    neg_mul, Finset.sum_neg_distrib, one_mul, sub_eq_add_neg]
  change _ - ∑ j, c j * gradientGram g K T p s d u i j =
    _ - (gradientGram g K T p s d u *ᵥ c) i
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The inverse of the Gram matrix on this very band gives an exactly
orthogonal residual for the actual integrated gradient pairing. -/
theorem integral_gradient_inverse_gram_residual_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ι → ℝ → M → ℝ) (h : ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h)
      (Icc s d ×ˢ univ))
    (hG : IsUnit (gradientGram g K T p s d u).det) (i : ι) :
    let m : ι → ℝ := fun k => ∫ t in s..d, ∫ x, (g t).inner x
      (gradientFun (g t) (u k t) x) (gradientFun (g t) (h t) x)
        ∂conjugateKernelMeasure g K T p t
    let c := (gradientGram g K T p s d u)⁻¹ *ᵥ m
    (∫ t in s..d, ∫ x, (g t).inner x
      (gradientFun (g t) (u i t) x)
      (gradientFun (g t) (h t - ∑ j, c j • u j t) x)
        ∂conjugateKernelMeasure g K T p t) = 0 := by
  dsimp only
  rw [integral_gradient_residual_eq_gram hK hg has hsd hdT hTb p u h hu hh,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec, sub_self]

end RicciFlow.Analysis.Heat.Evolving
