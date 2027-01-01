/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingJacobianError
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.ActualJacobianCharge
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.RegularizedJacobianSmooth

/-! # Every-time error of the actual smooth positive Jacobian

The error is derived from the original strong splitting test, including at
critical points. Its two terms tend to zero with the original tolerance and
the positive regularization parameter. This is the input for pairing the
signed defect with the actual weighted-adjoint coefficient.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff Matrix
namespace RicciFlow.Bamler.Structure
variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Strong splitting controls the positive regularized coarea Jacobian on
EVERY time slice of the closed target band, for the same original kernel. -/
theorem IsStrongSplittingMap.integral_regularized_two_coordinate_jacobian_error_sq_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t β : ℝ} {p : M} {y : Fin 2 → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (hsmall : δ ≤ ε ^ 2 / 32)
    (hr : 0 < r) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hβ : 0 ≤ β) :
    (∫ x, (Real.sqrt
      ((spatialTwoScalarGram (S.base.metric t) (y 0 t) (y 1 t) x).det + β ^ 2) - 1) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
        18 * Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹ + 2 * β ^ 2 := by
  have hε1 : ε < 1 := by linarith only [hε.2]
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε1.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε1
  have hsub := Icc_subset_Icc
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)
  have htδ : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := hsub ht
  have hord := splitting_time_order (T := T) hδ hδ1 hr
  let g := S.base.metric t
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let U := fun x => Real.sqrt (spatialTwoScalarGram g (y 0 t) (y 1 t) x).det
  let V := fun x => Real.sqrt ((spatialTwoScalarGram g (y 0 t) (y 1 t) x).det + β ^ 2)
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (ha.trans htδ.1) (htδ.2.trans hord.2.le) hTb p
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ Icc a b from
      fun u hu => ⟨ha.trans hu.1, (hu.2.trans hord.2.le).trans hTb⟩) Subset.rfl)
  have hpair (i j : Fin 2) : Continuous (fun x => g.inner x
      (gradientFun g (y i t) x) (gradientFun g (y j t) x)) := by
    have hh := (gradient_pairing_contMDiffOn_family S.base.metric hmetric
      (y i) (y j) (hy.smooth i) (hy.smooth j)).continuousOn
    exact hh.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨htδ, mem_univ x⟩)
  have hdet : Continuous (fun x => (spatialTwoScalarGram g (y 0 t) (y 1 t) x).det) := by
    apply (((hpair 0 0).mul (hpair 1 1)).sub ((hpair 0 1).mul (hpair 1 0))).congr
    intro x
    simp only [spatialTwoScalarGram, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.mul_apply, Pi.sub_apply]
  have hUc : Continuous U := hdet.sqrt
  have hVc : Continuous V := (hdet.add continuous_const).sqrt
  have hiU : Integrable (fun x => (U x - 1) ^ 2) ν :=
    ((hUc.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hiV : Integrable (fun x => (V x - 1) ^ 2) ν :=
    ((hVc.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hdiff (x : M) : V x - U x ∈ Icc (0 : ℝ) β := by
    simpa only [regularizedOrderedTwoJacobian,
      orderedDifferentialTensor_two_normSq_eq_spatialGram, zero_pow (by decide : 2 ≠ 0),
      add_zero, V, U, g] using
      regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc S.base.metric y hβ t x
  have hpoint (x : M) : (V x - 1) ^ 2 ≤ 2 * (U x - 1) ^ 2 + 2 * β ^ 2 := by
    have hd2 := (sq_le_sq₀ (hdiff x).1 hβ).mpr (hdiff x).2
    nlinarith only [hd2, sq_nonneg ((U x - 1) - (V x - U x))]
  have hiC : Integrable (fun _ : M => 2 * β ^ 2) ν := integrable_const _
  have hh := integral_mono hiV ((hiU.const_mul 2).add hiC) hpoint
  change (∫ x, (V x - 1) ^ 2 ∂ν) ≤
    ∫ x, 2 * (U x - 1) ^ 2 + 2 * β ^ 2 ∂ν at hh
  rw [integral_add (hiU.const_mul 2) hiC, integral_const_mul] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  have hbase := hy.integral_two_coordinate_jacobian_error_sq_le_on_epsilon_band
    hS hK hg ha hTb hflow hcarrier hδ hε hsmall hr ht
  change (∫ x, (U x - 1) ^ 2 ∂ν) ≤ _ at hbase
  change (∫ x, (V x - 1) ^ 2 ∂ν) ≤ _
  linarith only [hh, hbase]
end RicciFlow.Bamler.Structure
