/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairingMean
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual radial pairing mean controlled by original coordinate moments

The mean computation preceding Bamler III `eq_nabq_nabyi_computation`.
All integrability is derived on the original strong-splitting band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The absolute mean pairing has an integrable time trace controlled by
actual Laplacian and coordinate/Gram second moments, with no supplied budgets. -/
theorem IsStrongSplittingMap.almostRadial_pairing_mean_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T δ ε r : ℝ}
    {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T δ r p y) (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε) (hr : 0 < r) (i : Fin k) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let F := fun t => |∫ x, (g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
      (gradientFun (g t) (y i t) x) ∂ν t|
    let G := fun j t x => (g t).inner x (gradientFun (g t) (y j t) x)
      (gradientFun (g t) (y i t) x) - (if j = i then 1 else 0)
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (4 * r ^ 2 / ε) * (∫ t in (splittingStart T ε r)..(splittingEnd T ε r),
          ∫ x, |laplacian (LeviCivita (g t)) (g t) (y i t) x| ∂ν t) +
        2 * ∑ j : Fin k,
          Real.sqrt (∫ t in (splittingStart T ε r)..(splittingEnd T ε r),
            ∫ x, y j t x ^ 2 ∂ν t) *
          Real.sqrt (∫ t in (splittingStart T ε r)..(splittingEnd T ε r),
            ∫ x, G j t x ^ 2 ∂ν t) := by
  classical
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let P := fun t x => (g t).inner x
    (gradientFun (g t) (almostRadialPotential g K T r p y t) x) (gradientFun (g t) (y i t) x)
  let G := fun (j : Fin k) t x => (g t).inner x (gradientFun (g t) (y j t) x)
    (gradientFun (g t) (y i t) x) - (if j = i then 1 else 0)
  let L := fun t x => laplacian (LeviCivita (g t)) (g t) (y i t) x
  let C := fun (j : Fin k) t => ∫ x, |y j t x * G j t x| ∂ν t
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨(htime ht).1, ht.2.trans_lt horder.2⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hys (j : Fin k) := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  have hPc : ContinuousOn (Function.uncurry P) (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hm _ _
      (almostRadialPotential_contMDiffOn hK hTb hbefore hys r p) (hys i)
  have hGc (j : Fin k) : ContinuousOn (Function.uncurry (G j)) (Icc s d ×ˢ univ) :=
    (gradient_pairing_continuousOn_family g hm (y j) (y i) (hys j) (hys i)).sub continuousOn_const
  have hLc : ContinuousOn (Function.uncurry L) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed g (u := y i) hm (hys i)).continuousOn
  have hmov (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb p htime f hc
  have hF := (hmov P hPc).abs
  have hLint := (hmov (fun t x => |L t x|) hLc.abs).intervalIntegrable_of_Icc
    (μ := volume) horder.1.le
  have hCint (j : Fin k) : IntervalIntegrable (C j) volume s d :=
    (hmov (fun t x => |y j t x * G j t x|)
      ((hys j).continuousOn.mul (hGc j)).abs).intervalIntegrable_of_Icc
      horder.1.le
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : |∫ x, P t x ∂ν t| ≤
      (4 * r ^ 2 / ε) * (∫ x, |L t x| ∂ν t) + 2 * ∑ j, C j t := by
    have he := hy.almostRadial_gradient_pairing_mean_eq hK ha hTb hδ hr (hsub ht) i
    change (∫ x, P t x ∂ν t) = 4 * (T - t) * (∫ x, L t x ∂ν t) -
      2 * ∑ j, ∫ x, y j t x * G j t x ∂ν t at he
    rw [he]
    have hτ0 : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
    have hτU : T - t ≤ r ^ 2 / ε := by
      have hh := ht.1
      dsimp only [s, splittingStart] at hh
      rw [div_eq_mul_inv]
      linarith only [hh]
    have hsum : |∑ j, ∫ x, y j t x * G j t x ∂ν t| ≤ ∑ j, C j t :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _ => abs_integral_le_integral_abs))
    have hL : |∫ x, L t x ∂ν t| ≤ ∫ x, |L t x| ∂ν t := abs_integral_le_integral_abs
    have hh := abs_sub (4 * (T - t) * ∫ x, L t x ∂ν t)
      (2 * ∑ j, ∫ x, y j t x * G j t x ∂ν t)
    simp only [abs_mul, abs_of_nonneg hτ0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    have hcoef : 4 * (T - t) ≤ 4 * r ^ 2 / ε := by
      calc
        _ ≤ 4 * (r ^ 2 / ε) := mul_le_mul_of_nonneg_left hτU (by norm_num)
        _ = _ := by ring
    have hfirst := mul_le_mul hcoef hL (abs_nonneg _)
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg r)) hε.1.le)
    exact hh.trans (add_le_add hfirst (mul_le_mul_of_nonneg_left hsum (by norm_num)))
  have hCsum : IntervalIntegrable (fun t => ∑ j, C j t) volume s d := by
    have he : (∑ j, C j) = (fun t => ∑ j, C j t) := by ext t; simp
    rw [← he]
    exact IntervalIntegrable.sum Finset.univ (fun j _ => hCint j)
  have hb := intervalIntegral.integral_mono_on (μ := volume) horder.1.le
    (hF.intervalIntegrable_of_Icc horder.1.le)
    ((hLint.const_mul (4 * r ^ 2 / ε)).add (hCsum.const_mul 2)) hpoint
  rw [intervalIntegral.integral_add (hLint.const_mul (4 * r ^ 2 / ε))
    (hCsum.const_mul 2)] at hb
  simp only [intervalIntegral.integral_const_mul] at hb
  rw [intervalIntegral.integral_finsetSum (fun j _ => hCint j)] at hb
  refine ⟨hF.integrableOn_Icc, hb.trans ?_⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Finset.sum_le_sum
  intro j _
  exact (abs_product_time_integrable_and_le_sqrt_energies hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb p (y j) (G j) (hys j).continuousOn (hGc j)).2

end RicciFlow.Bamler.Structure
