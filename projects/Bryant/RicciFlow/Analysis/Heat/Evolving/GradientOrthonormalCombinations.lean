/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientGramDistance
import RicciFlow.Analysis.InnerProductSpace.BoundedGramSubfamily

/-! # Actual smooth functions with orthonormal integrated gradients -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual gradient energy bounds and separation produce smooth finite
combinations with exactly orthonormal integrated gradients. The selected
family size and every coefficient bound depend only on A,ell,k, and a
prescribed original index is retained. No positive-definiteness or
mean-zero premise is imposed on the original function family. -/
theorem exists_gradient_orthonormal_combinations_of_energy_separation
    {ι : Type*} [Fintype ι] {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s d T A ℓ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ι → ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ))
    (k : ℕ) (hA : 0 < A) (hℓ : 0 < ℓ)
    (hbound : ∀ i, (∫ t in s..d, ∫ x, normGradSqFun (g t) (u i t) x
      ∂conjugateKernelMeasure g K T p t) ≤ A ^ 2)
    (hsep : Pairwise (fun i j => ℓ ^ 2 ≤ ∫ t in s..d, ∫ x,
      normGradSqFun (g t) (fun y => u i t y - u j t y) x
        ∂conjugateKernelMeasure g K T p t))
    (hcard : Nat.ceil ((16 * A / ℓ + 1) ^ k) < Fintype.card ι) (i₀ : ι) :
    let m := Nat.ceil ((16 * A / ℓ + 1) ^ k) + 1
    ∃ e : Fin m ↪ ι, e 0 = i₀ ∧
      ∃ c : Fin (k + 1) → Fin m → ℝ,
        let w := fun l t => ∑ i, c l i • u (e i) t
        (∀ l, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (w l))
          (Icc s d ×ˢ univ)) ∧
        (∀ l r, (∫ t in s..d, ∫ x, (g t).inner x (gradientFun (g t) (w l t) x)
          (gradientFun (g t) (w r t) x) ∂conjugateKernelMeasure g K T p t) =
            if l = r then 1 else 0) ∧
        ∀ l i, |c l i| ≤ InnerProductSpace.orthonormalCoefficientBound A ℓ (k + 1) := by
  classical
  dsimp only
  let G := gradientGram g K T p s d u
  have hG := gradientGram_posSemidef hK hg has hsd hdT hTb p u hu
  have hdiag : ∀ i, G i i ≤ A ^ 2 := hbound
  have hsep' : Pairwise (fun i j => ℓ ^ 2 ≤ G i i + G j j - 2 * G i j) := by
    intro i j hij
    rw [← integral_gradient_difference_sq_eq_gram hK hg has hsd hdT hTb p u hu i j]
    exact hsep hij
  obtain ⟨e, he, c, hc, hcb⟩ := hG.exists_bounded_orthonormal_combinations_subfamily
    k hA hℓ hdiag hsep' hcard i₀
  refine ⟨e, he, c, ?_, ?_, hcb⟩
  · intro l
    have hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun z : ℝ × M => ∑ i, c l i * u (e i) z.1 z.2) (Icc s d ×ˢ univ) :=
      contMDiffOn_finsetSum (fun i _ => contMDiffOn_const.mul (hu (e i)))
    convert hh using 1
    ext z
    simp only [Function.uncurry, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · intro l r
    have hh := integral_gradient_pairing_sum_smul hK hg has hsd hdT hTb p
      (fun i => u (e i)) (fun i => hu (e i)) (c l) (c r)
    exact hh.trans (hc l r)

end RicciFlow.Analysis.Heat.Evolving
