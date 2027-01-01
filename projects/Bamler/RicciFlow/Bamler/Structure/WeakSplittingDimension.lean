/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingIntegral
import RicciFlow.Analysis.Heat.Evolving.FiniteSumAbsoluteIntegral
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.LinearAlgebra.BilinearForm.DimensionObstruction

/-! # A quantitative dimension obstruction for weak splitting maps -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- More weak splitting coordinates than the manifold dimension force
a definite error. Only the actual Gram bounds and kernel probability
normalization enter the obstruction; no Ricci equation, entropy bound,
connectedness or positive dimension is assumed. -/
theorem IsWeakSplittingMap.epsilon_sq_lower_bound_of_finrank_lt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsWeakSplittingMap g K T ε r p y)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (hk : Module.finrank ℝ E < k) :
    1 / ((k : ℝ) ^ 2 + 1) ≤ ε ^ 2 := by
  classical
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun (ij : Fin k × Fin k) t x =>
    |(g t).inner x (gradientFun (g t) (y ij.1 t) x)
      (gradientFun (g t) (y ij.2 t) x) - (if ij.1 = ij.2 then 1 else 0)|
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hFc (ij : Fin k × Fin k) : ContinuousOn (Function.uncurry (F ij))
      (Icc s d ×ˢ univ) :=
    ((gradient_pairing_continuousOn_family g hmetric (y ij.1) (y ij.2)
      (h.smooth ij.1) (h.smooth ij.2)).sub continuousOn_const).abs
  let Q := fun t x => |∑ ij, F ij t x|
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) := by
    have hh : ContinuousOn (fun z : ℝ × M => ∑ ij, F ij z.1 z.2)
        (Icc s d ×ˢ univ) := continuousOn_finsetSum Finset.univ (fun ij _ => hFc ij)
    exact hh.abs
  have hpoint (t : ℝ) (x : M) : 1 ≤ Q t x := by
    have hb := LinearMap.BilinForm.one_le_sum_abs_apply_sub_identity_of_finrank_lt
      ((g t).inner x).toBilinForm (fun i : Fin k => gradientFun (g t) (y i t) x)
      (by
        change Module.finrank ℝ E < Fintype.card (Fin k)
        simpa only [Fintype.card_fin] using hk)
    have hb' : 1 ≤ ∑ ij, F ij t x := by
      simpa only [Fintype.sum_prod_type, F, ContinuousLinearMap.toBilinForm_apply] using hb
    exact hb'.trans (le_abs_self _)
  have hlow := moving_integral_le_const_mul_add hK hg has hsd.le hdT hTb p
    (fun _ _ => 1) Q (fun _ _ => 0) continuousOn_const hQc continuousOn_const 1
    (fun t _ x => by simpa only [one_mul, add_zero] using hpoint t x)
  simp only [one_mul, integral_zero, intervalIntegral.integral_zero, add_zero] at hlow
  have hconst : (∫ t in s..d, ∫ _x, (1 : ℝ) ∂ν t) = d - s := by
    calc
      _ = ∫ _t in s..d, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc s d := by simpa only [s, d, uIcc_of_le hsd.le] using ht
        let := hK.isProbabilityMeasure_conjugate (has.trans ht'.1)
          (ht'.2.trans hdT.le) hTb p
        simp only [integral_const, probReal_univ, one_smul]
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hconst] at hlow
  have hsum := moving_absolute_integral_sum_mul_le hK hg has hsd.le hdT hTb p F hFc
    (fun _ => 1)
  simp only [one_mul, abs_one, F, abs_abs] at hsum
  have hwhole : d - s ≤ ∑ ij, ∫ t in s..d, ∫ x, F ij t x ∂ν t := hlow.trans hsum
  have hentry (ij : Fin k × Fin k) :
      r⁻¹ ^ 2 * (∫ t in s..d, ∫ x, F ij t x ∂ν t) ≤ ε := by
    have hh := h.gram ij.1 ij.2
    rw [splittingGramError_eq_ofReal_integral hK hg has hTb hε₀ hε₁ hr p y h.smooth] at hh
    have hb := (ENNReal.ofReal_le_ofReal_iff hε₀.le).mp hh
    simpa only [s, d, F, ν, intervalIntegral.integral_of_le hsd.le,
      ← integral_Icc_eq_integral_Ioc]
      using hb
  have hbound : r⁻¹ ^ 2 * (d - s) ≤ (k : ℝ) ^ 2 * ε := by
    calc
      _ ≤ r⁻¹ ^ 2 * (∑ ij, ∫ t in s..d, ∫ x, F ij t x ∂ν t) :=
        mul_le_mul_of_nonneg_left hwhole (sq_nonneg _)
      _ = ∑ ij, r⁻¹ ^ 2 * (∫ t in s..d, ∫ x, F ij t x ∂ν t) := Finset.mul_sum _ _ _
      _ ≤ ∑ _ij : Fin k × Fin k, ε := Finset.sum_le_sum (fun ij _ => hentry ij)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, pow_two]
  have hlen : r⁻¹ ^ 2 * (d - s) = ε⁻¹ - ε := by
    dsimp only [s, d, splittingStart, splittingEnd]
    field_simp [hr.ne', hε₀.ne']
    ring
  rw [hlen] at hbound
  have hh := mul_le_mul_of_nonneg_right hbound hε₀.le
  rw [sub_mul, inv_mul_cancel₀ hε₀.ne'] at hh
  apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ 2 + 1)).mpr
  nlinarith only [hh]

end RicciFlow.Bamler.Structure
