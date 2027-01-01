/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingIntegral
import RicciFlow.Analysis.Heat.Evolving.GradientOrthonormalCombinations
import RicciFlow.Analysis.Heat.Evolving.GradientCombinationMeanError
import RicciFlow.Analysis.Heat.Evolving.HeatErrorFiniteCombinations

/-! # Constructing weak splitting maps from separated gradient energies

This analytic construction consumes the actual energy, pairing and heat
estimates. The coefficients are supported on a subfamily whose size is
fixed by the packing data, so the required accuracy is independent of
the cardinality of the original family.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual separated gradient energies, small heat residuals and almost
constant pairings construct a unit-scale weak splitting map with k+1
coordinates. The two numerical error conditions depend only on the
packing parameters, never on the number of original functions. -/
theorem exists_weakSplittingMap_of_energy_separation
    {ι : Type*} [Fintype ι] {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b T ε A ℓ η : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ T - ε⁻¹) (hTb : T ≤ b) (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hη : 0 ≤ η) (p : M) (u : ι → ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc (T - ε⁻¹) (T - ε) ×ˢ univ))
    (k : ℕ) (hA : 0 < A) (hℓ : 0 < ℓ)
    (hbound : ∀ i, (∫ t in (T - 2)..(T - 1), ∫ x, normGradSqFun (g t) (u i t) x
      ∂conjugateKernelMeasure g K T p t) ≤ A ^ 2)
    (hsep : Pairwise (fun i j => ℓ ^ 2 ≤ ∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (g t) (fun y => u i t y - u j t y) x
        ∂conjugateKernelMeasure g K T p t))
    (hcard : Nat.ceil ((16 * A / ℓ + 1) ^ k) < Fintype.card ι)
    (hheat : ∀ i, (∫ t in (T - ε⁻¹)..(T - ε), ∫ x, |deriv (fun r => u i r x) t -
      laplacian (LeviCivita (g t)) (g t) (u i t) x|
        ∂conjugateKernelMeasure g K T p t) ≤ η)
    (hpair : ∀ i j, ∃ q : ℝ, (∫ t in (T - ε⁻¹)..(T - ε), ∫ x,
      |(g t).inner x (gradientFun (g t) (u i t) x) (gradientFun (g t) (u j t) x) - q|
        ∂conjugateKernelMeasure g K T p t) ≤ η) :
    let m := Nat.ceil ((16 * A / ℓ + 1) ^ k) + 1
    let B := InnerProductSpace.orthonormalCoefficientBound A ℓ (k + 1)
    (m : ℝ) * B * η ≤ ε →
    ((m : ℝ) * B) ^ 2 * (1 + (ε⁻¹ - ε)) * η ≤ ε →
    ∃ y : Fin (k + 1) → ℝ → M → ℝ, IsWeakSplittingMap g K T ε 1 p y := by
  classical
  dsimp only
  intro hheatBudget hgramBudget
  let m := Nat.ceil ((16 * A / ℓ + 1) ^ k) + 1
  let B := InnerProductSpace.orthonormalCoefficientBound A ℓ (k + 1)
  have hB : 0 ≤ B := InnerProductSpace.orthonormalCoefficientBound_nonneg A ℓ (k + 1)
  have hε₁ : ε < 1 := hε.2.trans_lt (by norm_num)
  have hi : 2 ≤ ε⁻¹ := by
    calc
      2 = (1 / 2 : ℝ)⁻¹ := by norm_num
      _ ≤ _ := inv_anti₀ hε.1 hε.2
  have hsv : T - ε⁻¹ ≤ T - 2 := sub_le_sub_left hi T
  have hvw : T - 2 < T - 1 := by linarith
  have hwd : T - 1 ≤ T - ε := by linarith only [hε.2]
  have hdT : T - ε < T := sub_lt_self T hε.1
  have hsd : T - ε⁻¹ ≤ T - ε := hsv.trans (hvw.le.trans hwd)
  have hubase (i : ι) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (u i)) (Icc (T - 2) (T - 1) ×ˢ univ) :=
    (hu i).mono (prod_mono (Icc_subset_Icc hsv hwd) Subset.rfl)
  have hne : Nonempty ι := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt hcard)
  obtain ⟨e, _he, c, _hcbase, horth, hcb⟩ :=
    exists_gradient_orthonormal_combinations_of_energy_separation hK hg (has.trans hsv)
      hvw.le (by linarith) hTb p u hubase k hA hℓ hbound hsep hcard (Classical.choice hne)
  let y := fun l t => ∑ i, c l i • u (e i) t
  have hy (l : Fin (k + 1)) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y l)) (Icc (T - ε⁻¹) (T - ε) ×ˢ univ) := by
    have hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun z : ℝ × M => ∑ i, c l i * u (e i) z.1 z.2)
          (Icc (T - ε⁻¹) (T - ε) ×ˢ univ) :=
      contMDiffOn_finsetSum (fun i _ => contMDiffOn_const.mul (hu (e i)))
    convert hh using 1
    ext z
    simp only [y, Function.uncurry, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum (l : Fin (k + 1)) : (∑ i, |c l i|) ≤ (m : ℝ) * B := by
    calc
      _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum (fun i _ => hcb l i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  refine ⟨y, isWeakSplittingMap_of_integral_bounds hK hg ?_ hTb hε.1 hε₁
    (by norm_num) p y ?_ ?_ ?_⟩
  · simpa only [splittingStart, one_pow, mul_one] using has
  · simpa only [splittingStart, splittingEnd, one_pow, mul_one] using hy
  · intro l
    have hh := moving_heat_error_sum_smul_le hK hg has hsd hdT hTb p
      (fun i => u (e i)) (fun i => hu (e i)) (c l)
    have hestimate : (∑ i, |c l i| * (∫ t in (T - ε⁻¹)..(T - ε), ∫ x,
        |deriv (fun r => u (e i) r x) t - laplacian (LeviCivita (g t)) (g t)
          (u (e i) t) x| ∂conjugateKernelMeasure g K T p t)) ≤ ε := by
      calc
        _ ≤ ∑ i, |c l i| * η := Finset.sum_le_sum
          (fun i _ => mul_le_mul_of_nonneg_left (hheat (e i)) (abs_nonneg _))
        _ = (∑ i, |c l i|) * η := (Finset.sum_mul _ _ _).symm
        _ ≤ (m : ℝ) * B * η := mul_le_mul_of_nonneg_right (hsum l) hη
        _ ≤ ε := hheatBudget
    have hfinal := hh.trans hestimate
    simpa only [splittingStart, splittingEnd, one_pow, mul_one, inv_one, one_mul,
      intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc,
      sliceLaplacian, y] using hfinal
  · intro l r
    have hh := integral_gradient_pairing_combination_mean_error_le hK hg has hsv hvw hwd
      hdT hTb p (fun i => u (e i)) (fun i => hu (e i))
      (fun i j => hpair (e i) (e j)) (c l) (c r)
    dsimp only at hh
    have hlen : T - 1 - (T - 2) = (1 : ℝ) := by ring
    have hlong : T - ε - (T - ε⁻¹) = ε⁻¹ - ε := by ring
    rw [horth l r, hlen, div_one, hlong, div_one] at hh
    have hfactor : 0 ≤ 1 + (ε⁻¹ - ε) := by linarith only [hi, hε.2]
    have hcprod : (∑ i, |c l i|) * (∑ i, |c r i|) ≤ ((m : ℝ) * B) ^ 2 := by
      have hb := mul_le_mul (hsum l) (hsum r)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hB)
      simpa only [pow_two] using hb
    have hfinal := hh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcprod hfactor) hη).trans hgramBudget)
    simpa only [splittingStart, splittingEnd, one_pow, mul_one, inv_one, one_mul,
      intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc, y] using hfinal

end RicciFlow.Bamler.Structure
