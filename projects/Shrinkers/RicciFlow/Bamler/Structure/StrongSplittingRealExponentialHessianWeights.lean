/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingMixedWeightedHessian
import RicciFlow.Bamler.Structure.StrongSplittingExponentialHessianParameters
import RicciFlow.Analysis.Heat.Evolving.PowerComparison

/-! # Real gradient powers in exponential Hessian energies

A continuous nonnegative real power is controlled by the plain mass and a
higher even natural power. All quantities use the actual kernel potential
and original strong-splitting coordinate band. This extends the accepted
natural-power estimate toward `eq_nab2yypealphC` in Bamler III,
arXiv:2009.03243v2, `Prop_properties_splitting_map`, without differentiating
fractional powers or excluding critical points.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Uniform real gradient powers with actual exponential Hessian integrability. -/
theorem IsStrongSplittingMap.mixed_gradient_rpow_exp_hessian_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ) (q : ℝ)
    (hq : q ∈ Icc (0 : ℝ) (2 * n + 4))
    (hsmall : δ ≤ (min ε (8 * (n + 2 : ℝ))⁻¹) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i j : Fin k) :
    let G := fun t => ∫ x,
    normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
      Real.sqrt (normGradSqFun (S.base.metric t) (y j t) x) ^ q *
      Real.exp (α * kernelPotential S.base.metric K t T z x)
      ∂conjugateKernelMeasure S.base.metric K T z t
  IntervalIntegrable G volume (splittingStart T ε r) (splittingEnd T ε r) ∧
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), G t) ≤
      strongSplittingExponentialHessianBound (Module.finrank ℝ E) ε n := by
  let η := min ε (8 * (n + 2 : ℝ))⁻¹
  let η₀ := min ε (4 : ℝ)⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let w := fun t x => Real.sqrt (normGradSqFun (g t) (y j t) x)
  let e := fun t x => Real.exp (α * kernelPotential g K t T z x)
  let F := fun t x => H t x * e t x
  let D := Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))
  let C₀ := D * (1 + 6 * (Module.finrank ℝ E : ℝ) / η₀ ^ 2)
  let C₁ := ((2 : ℝ) ^ (n + 3) + 4 * (n + 2 : ℝ) * (2 ^ 2 + 2 ^ (2 * n + 4))) * D *
    (1 + 6 * (Module.finrank ℝ E : ℝ) / η ^ 2) / 2
  have hη0 : 0 < η := lt_min hε.1 (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hηsq, hηε, hη0]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hH := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
    hmetric (hS.smoothMetric.metricTensor_cont.mono (htime.trans hcarrier)) (y i)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hw := (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
    ((hy.smooth j).mono (prod_mono hsub Subset.rfl))).continuousOn.sqrt
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb z).mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun t ht => ⟨(htime ht).1, ht.2.trans_lt horder.2⟩) Subset.rfl)
  have he : ContinuousOn (Function.uncurry e) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) := hH.mul he
  have hF0 (t : ℝ) (x : M) : 0 ≤ F t x :=
    mul_nonneg (normSq0S_nonneg _ _ _ _) (Real.exp_pos _).le
  have hqm : q ≤ ((2 * n + 4 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hq.2
  have hc := rpow_energy_time_integrable_and_le hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb z F w hF hw (fun t _ x => hF0 t x)
    (fun _ _ _ => Real.sqrt_nonneg _) (r := 1) (by norm_num) hq.1 hqm
  simp only [Real.one_rpow, one_pow, div_one, one_mul] at hc
  have hηη₀ : η ≤ η₀ := min_le_min_left ε
    (inv_anti₀ (by norm_num : (0 : ℝ) < 4) (by
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hsmall0 : δ ≤ (min ε (4 * (((0 : ℕ) : ℝ) + 1))⁻¹) ^ 2 / 2 := by
    have hh : δ ≤ η₀ ^ 2 / 2 :=
      hsmall.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hη0.le hηη₀ 2)
        (by norm_num))
    simpa only [Nat.cast_zero, zero_add, mul_one] using hh
  have hm := hy.diagonal_gradient_exp_hessian_energy_le hS hK hg ha hTb hflow hcarrier
    hδ hε hr 0 hsmall0 hα i
  simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, mul_one] at hm
  have hmass : (∫ t in s..d, ∫ x, F t x ∂ν t) ≤ C₀ := by
    change (∫ t in s..d, ∫ x, F t x ∂ν t) ≤
      (2 * D) * (1 + 6 * (Module.finrank ℝ E : ℝ) / η₀ ^ 2) / 2 at hm
    dsimp only [C₀]
    nlinarith only [hm]
  have hh := hy.mixed_gradient_exp_hessian_energy_le hS hK hg ha hTb hflow hcarrier
    hδ hε hr n hsmall hα i j
  have hpow (t : ℝ) (x : M) : w t x ^ (2 * n + 4) =
      normGradSqFun (g t) (y j t) x ^ (n + 2) := by
    dsimp only [w]
    rw [show 2 * n + 4 = 2 * (n + 2) by omega, pow_mul,
      Real.sq_sqrt (normGradSqFun_nonneg _ _ _)]
  have hhigh : (∫ t in s..d, ∫ x, F t x * w t x ^ (2 * n + 4) ∂ν t) ≤ C₁ := by
    simp_rw [hpow]
    simpa only [F, H, e, C₁, D, η, g, ν, s, d, mul_assoc, mul_comm, mul_left_comm] using hh
  have hswap (t : ℝ) (x : M) : F t x * w t x ^ q = H t x * w t x ^ q * e t x := by
    dsimp only [F]
    ring
  simp_rw [hswap] at hc
  change IntervalIntegrable (fun t => ∫ x, H t x * w t x ^ q * e t x ∂ν t) volume s d ∧
    (∫ t in s..d, ∫ x, H t x * w t x ^ q * e t x ∂ν t) ≤ C₀ + C₁
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le horder.1.le).mpr hc.1,
    hc.2.trans (add_le_add hmass hhigh)⟩

end RicciFlow.Bamler.Structure
