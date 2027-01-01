/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Geometry.Operator.Hessian.SplittingNormBound
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Geometry.Operator.Hessian.NormContinuity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Radial Hessian energy from actual splitting errors

This integrates the elementary Hessian reduction preceding
`eq_nabq_4a_abs_value` in Bamler III, arXiv:2009.03243v2. The canonical radial
potential keeps its original pole; the measure may have another pole, with
the same closed time band strictly before both. No error budget is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual canonical radial Hessian energy controlled by the actual splitting
defect and full Gram energy, integrated against either permitted pole. -/
theorem almostRadialPotential_hessian_energy_le_splitting_errors
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T U s d r : ℝ} {p z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hdU : d < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (hcarrier : Icc s d ⊆ J.carrier)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ)) :
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let ν := fun t => conjugateKernelMeasure g K U z t
    let Hq := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (q t) x)
    let H := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
    let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
    let A := fun F => ∫ t in s..d, ∫ x, F t x ∂ν t
    IntegrableOn (fun t => ∫ x, Hq t x ∂ν t) (Icc s d) ∧
      A Hq ≤ 2 * A H + 32 * (k : ℝ) * A G +
        (16 * (Module.finrank ℝ E : ℝ) + 32 * (k : ℝ) ^ 2) * (d - s) := by
  classical
  let g := S.base.metric
  let q := almostRadialPotential g K T r p y
  let ν := fun t => conjugateKernelMeasure g K U z t
  let Hq := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (q t) x)
  let H := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
      (differential1FormFun (I := I) (y j t) x).product
        (differential1FormFun (I := I) (y j t) x)))
  let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
    |(g t).inner x (gradientFun (g t) (y i t) x)
      (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
  let A := fun (F : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, F t x ∂ν t
  let C := 16 * (Module.finrank ℝ E : ℝ) + 32 * (k : ℝ) ^ 2
  change IntegrableOn (fun t => ∫ x, Hq t x ∂ν t) (Icc s d) ∧
    A Hq ≤ 2 * A H + 32 * (k : ℝ) * A G + C * (d - s)
  by_cases he : s = d
  · subst d
    refine ⟨?_, ?_⟩
    · simpa only [Icc_self] using
        (integrableOn_singleton (f := fun t => ∫ x, Hq t x ∂ν t)
          (μ := volume) (x := s) (hx := by simp))
    · simp [A]
  have hsd' : s < d := lt_of_le_of_ne hsd he
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have htime : Icc s d ⊆ Icc a U := fun t ht => ⟨has.trans ht.1, ht.2.trans hdU.le⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc s d ⊆ Icc a b from
      fun t ht => ⟨has.trans ht.1, (ht.2.trans hdT.le).trans hTb⟩) Subset.rfl)
  have hgm := hS.smoothMetric.metricTensor_cont.mono hcarrier
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hy r p
  have hHqc : ContinuousOn (Function.uncurry Hq) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd') hm hgm q hq
  have hHc : ContinuousOn (Function.uncurry H) (Icc s d ×ˢ univ) :=
    almostRadialPotential_hessian_error_sq_continuousOn S hS hK hg has hsd' hdT hTb
      hcarrier hy r p
  have hGc : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ =>
        ((gradient_pairing_continuousOn_family g hm (y i) (y j) (hy i) (hy j)).sub
          continuousOn_const).abs.pow 2))
  have hspace (F : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : Integrable (F t) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hUb z
    exact (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcont (F : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdU))
      hUb z htime F hc
  have hHqi := (hcont Hq hHqc).intervalIntegrable_of_Icc (μ := volume) hsd
  have hHi := (hcont H hHc).intervalIntegrable_of_Icc (μ := volume) hsd
  have hGi := (hcont G hGc).intervalIntegrable_of_Icc (μ := volume) hsd
  have hpoint (t : ℝ) (x : M) : Hq t x ≤ 2 * H t x + 32 * (k : ℝ) * G t x + C := by
    have hdiag : (∑ i : Fin k, (normGradSqFun (g t) (y i t) x - 1) ^ 2) ≤ G t x := by
      apply Finset.sum_le_sum
      intro i _
      have hh := Finset.single_le_sum
        (s := Finset.univ) (f := fun j : Fin k =>
          |(g t).inner x (gradientFun (g t) (y i t) x)
            (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hgg (j : Fin k) : gradientFun (g t) (y j t) x = gradFun (g t) (y j t) x := rfl
      simpa only [ite_true, sq_abs, normGradSqFun, hgg] using hh
    have hh := hessian_normSq_le_splitting_defect_and_diagonal_gram
      (g t) (q t) (fun i => y i t) 2 x
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (8 : ℝ) * 4 = 32 by norm_num, show (4 : ℝ) * 4 = 16 by norm_num] at hh
    change Hq t x ≤ 2 * H t x +
      32 * (k : ℝ) * (∑ i : Fin k, (normGradSqFun (g t) (y i t) x - 1) ^ 2) +
      16 * (Module.finrank ℝ E : ℝ) + 32 * (k : ℝ) ^ 2 at hh
    have hscale := mul_le_mul_of_nonneg_left hdiag (by positivity : 0 ≤ 32 * (k : ℝ))
    dsimp only [C]
    linarith only [hh, hscale]
  have hmean (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, Hq t x ∂ν t) ≤ 2 * (∫ x, H t x ∂ν t) +
        32 * (k : ℝ) * (∫ x, G t x ∂ν t) + C := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hUb z
    have hiH := (hspace H hHc t ht).const_mul 2
    have hiG := (hspace G hGc t ht).const_mul (32 * (k : ℝ))
    have hiC : Integrable (fun _ : M => C) (ν t) := integrable_const C
    have hh := integral_mono (hspace Hq hHqc t ht) ((hiH.add hiG).add hiC) (hpoint t)
    simp only [Pi.add_apply] at hh
    have heq := integral_add (hiH.add hiG) hiC
    simp only [Pi.add_apply] at heq
    rw [integral_add hiH hiG] at heq
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at heq
    rwa [heq] at hh
  refine ⟨(hcont Hq hHqc).integrableOn_Icc, ?_⟩
  have hiC : IntervalIntegrable (fun _ : ℝ => C) volume s d := intervalIntegrable_const
  have htotal := intervalIntegral.integral_mono_on hsd hHqi
    (((hHi.const_mul 2).add (hGi.const_mul (32 * (k : ℝ)))).add hiC) hmean
  rw [intervalIntegral.integral_add ((hHi.const_mul 2).add (hGi.const_mul (32 * (k : ℝ)))) hiC,
    intervalIntegral.integral_add (hHi.const_mul 2) (hGi.const_mul (32 * (k : ℝ)))] at htotal
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at htotal
  change A Hq ≤ 2 * A H + 32 * (k : ℝ) * A G + (d - s) * C at htotal
  simpa only [mul_comm (d - s) C] using htotal

end RicciFlow.Bamler.Structure
