/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.FiniteCombinations
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The actual spacetime gradient Gram matrix -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integrated gradient pairing of a family of actual test functions. -/
def gradientGram {ι : Type*} (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T : ℝ) (p : M) (s d : ℝ) (u : ι → ℝ → M → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ t in s..d, ∫ x, (g t).inner x
    (gradientFun (g t) (u i t) x) (gradientFun (g t) (u j t) x)
      ∂conjugateKernelMeasure g K T p t

/-- Symmetry requires no regularity, integrability or ordering premise. -/
theorem gradientGram_isHermitian {ι : Type*} (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (T : ℝ) (p : M) (s d : ℝ) (u : ι → ℝ → M → ℝ) :
    (gradientGram g K T p s d u).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, star_trivial, gradientGram]
  apply intervalIntegral.integral_congr
  intro t _
  apply integral_congr_ae
  filter_upwards with x
  exact (g t).symm x _ _

variable [I.Boundaryless]

/-- The exact coefficient Gram pairing equals the integrated pairing of
actual finite combinations. All slice and time integrability is derived. -/
theorem integral_gradient_pairing_sum_smul
    {ι : Type*} [Fintype ι] {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ι → ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ)) (c e : ι → ℝ) :
    (∫ t in s..d, ∫ x, (g t).inner x
      (gradientFun (g t) (∑ i, c i • u i t) x)
      (gradientFun (g t) (∑ j, e j • u j t) x) ∂conjugateKernelMeasure g K T p t) =
      ∑ i, ∑ j, c i * e j * gradientGram g K T p s d u i j := by
  classical
  let ν := fun t => conjugateKernelMeasure g K T p t
  let P := fun i j t x => (g t).inner x
    (gradientFun (g t) (u i t) x) (gradientFun (g t) (u j t) x)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hPc (i j : ι) : ContinuousOn (Function.uncurry (P i j)) (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hmetric (u i) (u j) (hu i) (hu j)
  have hsi (i j : ι) (t : ℝ) (ht : t ∈ Icc s d) : Integrable (P i j t) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    exact (continuousOn_univ.mp ((hPc i j).uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hti (i j : ι) : IntervalIntegrable (fun t => ∫ x, P i j t x ∂ν t) volume s d := by
    have hc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime (P i j) (hPc i j)
    exact ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hc)
  have hdiff (i : ι) (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      MDifferentiableAt I 𝓘(ℝ) (u i t) x := by
    have hh : ContMDiff I 𝓘(ℝ) ∞ (u i t) :=
      contMDiffOn_univ.mp ((hu i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨ht, mem_univ _⟩))
    exact hh.mdifferentiableAt (by simp)
  have hs (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, (g t).inner x (gradientFun (g t) (∑ i, c i • u i t) x)
        (gradientFun (g t) (∑ j, e j • u j t) x) ∂ν t) =
      ∑ i, ∑ j, c i * e j * (∫ x, P i j t x ∂ν t) := by
    calc
      _ = ∫ x, ∑ i, ∑ j, c i * e j * P i j t x ∂ν t := by
        apply integral_congr_ae
        filter_upwards with x
        exact gradient_pairing_sum_smul (g t) (fun i => hdiff i t ht x)
          (fun i => hdiff i t ht x) c e
      _ = _ := by
        rw [integral_finsetSum Finset.univ (fun i _ =>
          integrable_finsetSum Finset.univ (fun j _ => (hsi i j t ht).const_mul (c i * e j)))]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum Finset.univ
          (fun j _ => (hsi i j t ht).const_mul (c i * e j))]
        simp only [integral_const_mul]
  calc
    _ = ∫ t in s..d, ∑ i, ∑ j, c i * e j * (∫ x, P i j t x ∂ν t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hs t (by simpa only [uIcc_of_le hsd] using ht)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => by
        convert IntervalIntegrable.sum Finset.univ
          (fun j _ => (hti i j).const_mul (c i * e j)) using 1
        ext t
        simp only [Finset.sum_apply])]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hti i j).const_mul (c i * e j))]
      simp only [intervalIntegral.integral_const_mul, gradientGram, P, ν]

/-- The actual gradient Gram form is positive semidefinite. This includes
zero-energy test functions, arbitrary dimension and singleton time bands. -/
theorem gradientGram_posSemidef
    {ι : Type*} [Finite ι] {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ι → ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ)) : (gradientGram g K T p s d u).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gradientGram_isHermitian g K T p s d u)
  intro c
  have he := integral_gradient_pairing_sum_smul hK hg has hsd hdT hTb p u hu c c
  have hnonneg : 0 ≤ ∫ t in s..d, ∫ x, (g t).inner x
      (gradientFun (g t) (∑ i, c i • u i t) x)
      (gradientFun (g t) (∑ j, c j • u j t) x) ∂conjugateKernelMeasure g K T p t :=
    intervalIntegral.integral_nonneg hsd
      (fun t _ => integral_nonneg (fun x => metric_inner_self_nonneg (g t) x _))
  rw [he] at hnonneg
  convert hnonneg using 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end RicciFlow.Analysis.Heat.Evolving
