/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGramWeighted
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Weighted squared Gram energy on an ordered subband

The p=2 case of Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`, `eq_nabyinabyj_p`, is summed over the actual
coordinate pairs and integrated over the exact time interval. This supplies
the original-pole Gram term for `eq_bounds_wrt_x1t1` without adding an entropy
or positive-dimension assumption or extending the original flow carrier.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual summed weighted squared Gram error is integrable on every
ordered closed target subband, with its exact time length retained. -/
theorem IsStrongSplittingMap.gram_sum_sq_exp_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α s d : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (hr : 0 < r)
    (hsmall : δ ≤ min (strongSplittingWeightedGramTolerance (Module.finrank ℝ E) ε)
      (ε / 2)) (hα : α ∈ Icc (0 : ℝ) (1 / 4))
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let g := S.base.metric
    let G := fun t => ∫ x, (∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2) *
          Real.exp (α * kernelPotential g K t T p x)
          ∂conjugateKernelMeasure g K T p t
    IntegrableOn G (Icc s d) ∧ (∫ t in s..d, G t) ≤ (k : ℝ) ^ 2 * ε * (d - s) := by
  classical
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun (i j : Fin k) t x =>
    |(g t).inner x (gradientFun (g t) (y i t) x)
      (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
  let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
  let A := fun t x => (∑ i : Fin k, ∑ j : Fin k, F i j t x) * w t x
  let G := fun t => ∫ x, A t x ∂ν t
  change IntegrableOn G (Icc s d) ∧ (∫ t in s..d, G t) ≤ (k : ℝ) ^ 2 * ε * (d - s)
  have hε1 : ε < 1 := hε.2.trans_lt (by norm_num)
  have hδε : δ ≤ ε := by
    have hh := hsmall.trans (min_le_right _ _)
    linarith only [hh, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε1
  have hoδ := splitting_time_order (T := T) hδ hδ1 hr
  have hK' := hK.restrict hg ha (hoδ.1.trans hoδ.2) hTb
  have hg' := hg.mono ha hTb
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := hband.trans (Icc_subset_Icc hstart hend)
  have ho := splitting_time_order (T := T) hε.1 hε1 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, (hband ht).2.trans ho.2.le⟩
  have has : a ≤ s := (htime ⟨le_rfl, hsd⟩).1
  have hdT : d < T := (hband ⟨hsd, le_rfl⟩).2.trans_lt ho.2
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hFc (i j : Fin k) : ContinuousOn (Function.uncurry (F i j)) (Icc s d ×ˢ univ) :=
    ((gradient_pairing_continuousOn_family g hmetric (y i) (y j)
      (hys i) (hys j)).sub continuousOn_const).abs.pow 2
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun t ht => ⟨(htime ht).1, ht.2.trans_lt hdT⟩) Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf)
  have hAc : ContinuousOn (Function.uncurry A) (Icc s d ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ => hFc i j))).mul hwc
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime A hAc
  have hp : (2 : ℝ) ∈ Icc (1 : ℝ) ε⁻¹ := by
    refine ⟨by norm_num, ?_⟩
    have hh := inv_anti₀ hε.1 hε.2
    norm_num at hh
    exact hh
  have hslice (t : ℝ) (ht : t ∈ Icc s d) : G t ≤ (k : ℝ) ^ 2 * ε := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (u : ℝ → M → ℝ)
        (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) :
        Integrable (u t) (ν t) :=
      (continuousOn_univ.mp (hu.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hFi (i j : Fin k) := hi (fun t x => F i j t x * w t x) ((hFc i j).mul hwc)
    have hsum (i : Fin k) := hi (fun t x => ∑ j : Fin k, F i j t x * w t x)
      (continuousOn_finsetSum Finset.univ (fun j _ => (hFc i j).mul hwc))
    calc
      G t = ∑ i : Fin k, ∑ j : Fin k, ∫ x, F i j t x * w t x ∂ν t := by
        dsimp only [G, A]
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum Finset.univ (fun i _ => hsum i)]
        apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum Finset.univ (fun j _ => hFi i j)
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ε := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hh := hy.gram_rpow_exp_integral_small hS hK' hg' le_rfl le_rfl
          hflow hcarrier hδ ⟨hε.1, hε1⟩ (hsmall.trans (min_le_left _ _)) hr
          (hband ht) hp hα i j
        simpa only [Real.rpow_two] using hh
      _ = (k : ℝ) ^ 2 * ε := by simp [pow_two, mul_assoc]
  refine ⟨hGc.integrableOn_Icc, ?_⟩
  calc
    (∫ t in s..d, G t) ≤ ∫ _t in s..d, (k : ℝ) ^ 2 * ε :=
      intervalIntegral.integral_mono_on hsd
        (hGc.intervalIntegrable_of_Icc (μ := volume) hsd) intervalIntegrable_const hslice
    _ = (k : ℝ) ^ 2 * ε * (d - s) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

end RicciFlow.Bamler.Structure
