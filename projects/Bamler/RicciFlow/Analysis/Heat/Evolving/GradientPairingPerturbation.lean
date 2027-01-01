/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientPairingEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingPerturbation

/-! # Spacetime gradient Gram bounds under perturbation

The estimate is independent of the number of coordinates. It uses the
actual moving conjugate measure and derives all integrability.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem integral_le_four
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (f q₁ q₂ q₃ q₄ : ℝ → M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ))
    (h₁ : ContinuousOn (Function.uncurry q₁) (Icc s d ×ˢ univ))
    (h₂ : ContinuousOn (Function.uncurry q₂) (Icc s d ×ˢ univ))
    (h₃ : ContinuousOn (Function.uncurry q₃) (Icc s d ×ˢ univ))
    (h₄ : ContinuousOn (Function.uncurry q₄) (Icc s d ×ˢ univ))
    (hbound : ∀ t ∈ Icc s d, ∀ x, f t x ≤ q₁ t x + q₂ t x + q₃ t x + q₄ t x) :
    let J := fun q => ∫ t in s..d, ∫ x, q t x ∂conjugateKernelMeasure g K T p t
    J f ≤ J q₁ + J q₂ + J q₃ + J q₄ := by
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p f
    (fun t x => q₁ t x + q₂ t x) (fun t x => q₃ t x + q₄ t x)
    hf (h₁.add h₂) (h₃.add h₄) 1 (fun t ht x => by
      simpa only [one_mul, add_assoc] using hbound t ht x)
  have h12 := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => q₁ t x + q₂ t x) q₁ q₂ (h₁.add h₂) h₁ h₂ 1
      (fun _ _ _ => by simp only [one_mul, le_refl])
  have h34 := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => q₃ t x + q₄ t x) q₃ q₄ (h₃.add h₄) h₃ h₄ 1
      (fun _ _ _ => by simp only [one_mul, le_refl])
  simp only [one_mul] at hb h12 h34
  exact (hb.trans (add_le_add h12 h34)).trans_eq (by ring)

private theorem pairing_le_budgets
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T A B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (hA : (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x
      ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hB : (∫ t in s..d, ∫ x, normGradSqFun (g t) (v t) x
      ∂conjugateKernelMeasure g K T p t) ≤ B) :
    (∫ t in s..d, ∫ x, |(g t).inner x (gradientFun (g t) (u t) x)
      (gradientFun (g t) (v t) x)| ∂conjugateKernelMeasure g K T p t) ≤
      Real.sqrt A * Real.sqrt B :=
  (integral_abs_gradient_pairing_le_sqrt_energies hK hg has hsd hdT hTb p u v hu hv).trans
    (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Spacetime gradient approximation with squared error at most eta
changes a Gram entry by at most two mixed square-root errors and eta.
The original functions have energy at most A and Gram defect at most
delta. The reference value c may be any real number. -/
theorem integral_gradient_pairing_defect_le_of_approximation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T A δ η : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (u v U V : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (hU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry U) (Icc s d ×ˢ univ))
    (hV : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry V) (Icc s d ×ˢ univ))
    (c : ℝ)
    (hdef : (∫ t in s..d, ∫ x, |(g t).inner x (gradientFun (g t) (u t) x)
      (gradientFun (g t) (v t) x) - c| ∂conjugateKernelMeasure g K T p t) ≤ δ)
    (huA : (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x
      ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hvA : (∫ t in s..d, ∫ x, normGradSqFun (g t) (v t) x
      ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hUη : (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => U t y - u t y) x
      ∂conjugateKernelMeasure g K T p t) ≤ η)
    (hVη : (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => V t y - v t y) x
      ∂conjugateKernelMeasure g K T p t) ≤ η) :
    (∫ t in s..d, ∫ x, |(g t).inner x (gradientFun (g t) (U t) x)
      (gradientFun (g t) (V t) x) - c| ∂conjugateKernelMeasure g K T p t) ≤
      δ + 2 * Real.sqrt η * Real.sqrt A + η := by
  let w := fun t x => U t x - u t x
  let z := fun t x => V t x - v t x
  have hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ) :=
    hU.sub hu
  have hz : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry z) (Icc s d ×ˢ univ) :=
    hV.sub hv
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hpc (f h : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ))
      (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun q : ℝ × M => (g q.1).inner q.2
        (gradientFun (g q.1) (f q.1) q.2) (gradientFun (g q.1) (h q.1) q.2))
        (Icc s d ×ˢ univ) := gradient_pairing_continuousOn_family g hmetric f h hf hh
  have hdiff (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) (x : M) : MDifferentiableAt I 𝓘(ℝ) (f t) x := by
    have hs : ContMDiff I 𝓘(ℝ) ∞ (f t) := contMDiffOn_univ.mp
      (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    exact hs.mdifferentiableAt (by simp)
  have hb := integral_le_four hK hg has hsd hdT hTb p
    (fun t x => |(g t).inner x (gradientFun (g t) (U t) x) (gradientFun (g t) (V t) x) - c|)
    (fun t x => |(g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (v t) x) - c|)
    (fun t x => |(g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (v t) x)|)
    (fun t x => |(g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (z t) x)|)
    (fun t x => |(g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (z t) x)|)
    ((hpc U V hU hV).sub continuousOn_const).abs
    ((hpc u v hu hv).sub continuousOn_const).abs
    (hpc w v hw hv).abs (hpc u z hu hz).abs (hpc w z hw hz).abs
    (fun t ht x => abs_gradient_pairing_sub_le_perturbation (g t)
      (hdiff u hu t ht x) (hdiff v hv t ht x) (hdiff U hU t ht x) (hdiff V hV t ht x) c)
  have hmix₁ := pairing_le_budgets hK hg has hsd hdT hTb p w v hw hv hUη hvA
  have hmix₂ := pairing_le_budgets hK hg has hsd hdT hTb p u z hu hz huA hVη
  have herr := pairing_le_budgets hK hg has hsd hdT hTb p w z hw hz hUη hVη
  have hη : 0 ≤ η := (intervalIntegral.integral_nonneg_of_forall hsd
    (fun t => integral_nonneg (fun x => normGradSqFun_nonneg (g t) (w t) x))).trans hUη
  have hsqrt : Real.sqrt η * Real.sqrt η = η := by
    simpa only [pow_two] using Real.sq_sqrt hη
  rw [hsqrt] at herr
  dsimp only at hb
  nlinarith only [hb, hdef, hmix₁, hmix₂, herr]

end RicciFlow.Analysis.Heat.Evolving
