/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialFullDimension
import RicciFlow.Bamler.Structure.StrongSplittingGramL1
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import Mathlib.MeasureTheory.Integral.Average

/-! # A good time for the full-dimensional splitting coordinates

The first input `eq_z_integral_bounds` in the proof of Bamler III,
arXiv:2009.03243v2, `Prop_eps_regularity_np2`. The radius is normalized
to one as in that proof. The actual potential defect and the original
coordinates occur in the conclusion. The other hypotheses of
`Lem_lower_bound_WW`, and the entropy-rigidity conclusion itself, are separate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Primary strong-splitting, selfsimilar and static data produce a slice
with the literal Hessian/Gram/potential-defect error from section 14.
The explicit bound tends to zero with the two smallness parameters. -/
theorem IsStrongSplittingMap.exists_radial_coordinate_good_time
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ σ Y : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ 1 p y)
    (hss : IsAlmostSelfsimilar S K T δ 1 p) (hst : IsAlmostStatic S K T δ 1 p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hδcap : δ ≤ 1 / 8) (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2))
    (hsmall : δ ≤ almostRadialFullDimensionThreshold (Module.finrank ℝ E) Y σ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p) :
    let g := S.base.metric
    let n : ℝ := Module.finrank ℝ E
    let B := 2 * n * δ + σ
    ∃ τ ∈ Icc (1 : ℝ) 2,
      (∫ x, (Real.sqrt τ * ∑ i, Real.sqrt (normSq0S (g (T - τ)) x 2
          (hessTensorAt (g (T - τ)) (y i (T - τ)) x))) +
        (∑ i, ∑ j, |(g (T - τ)).inner x
          (gradientFun (g (T - τ)) (y i (T - τ)) x)
          (gradientFun (g (T - τ)) (y j (T - τ)) x) - (if i = j then 1 else 0)|) +
        |kernelPotential g K (T - τ) T p x - (∑ i, y i (T - τ) x ^ 2) / (4 * τ) -
          pointedNashEntropy g K (T - 1) T p|
        ∂conjugateKernelMeasure g K T p (T - τ)) ≤
      Real.sqrt 2 * n * Real.sqrt B + 18 * n ^ 2 * δ + B / 4 := by
  classical
  let g := S.base.metric
  let n : ℝ := Module.finrank ℝ E
  let B := 2 * n * δ + σ
  let s := T - 2
  let d := T - 1
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := almostRadialPotential g K T 1 p y
  let H2 := fun i t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let AH := fun i t => ∫ x, H2 i t x ∂ν t
  let AQ := fun t => ∫ x, |q t x| ∂ν t
  let F := fun t => (∑ i, AH i t) + AQ t
  have hδ := hss.epsilon_pos
  have hδ1 := hss.epsilon_lt_one
  have ho := splitting_time_order (T := T) hδ hδ1 (by norm_num : (0 : ℝ) < 1)
  have hsd : s < d := by dsimp [s, d]; linarith
  have hdT : d < T := by dsimp [d]; linarith
  have hlen : d - s = 1 := by dsimp [s, d]; ring
  have hinv : (8 : ℝ) ≤ δ⁻¹ := by
    have hh := inv_anti₀ hδ hδcap
    norm_num at hh
    exact hh
  have hleft : (1 / 2 : ℝ) ≤ s - splittingStart T δ 1 := by
    dsimp [s, splittingStart]
    nlinarith only [hinv]
  have hright : (1 / 2 : ℝ) ≤ splittingEnd T δ 1 - d := by
    dsimp [d, splittingEnd]
    nlinarith only [hδcap]
  have hsc : splittingStart T δ 1 < s := by linarith only [hleft]
  have hed : d < splittingEnd T δ 1 := by linarith only [hright]
  have hsub := Icc_subset_Icc hsc.le hed.le
  have has := ha.trans hsc.le
  have haT := has.trans_lt (hsd.trans hdT)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hcarrierδ := (Icc_subset_Icc_right ho.2.le).trans hss.time_domain
  have hcarrier := hsub.trans hcarrierδ
  have hflowδ : Ioo (splittingStart T δ 1) (splittingEnd T δ 1) ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2.trans ho.2⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hys i := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb
    (show Icc s d ⊆ Ico a T from fun t ht => ⟨(htime ht).1, ht.2.trans_lt hdT⟩)
    hys 1 p
  have hHc i : ContinuousOn (Function.uncurry (H2 i)) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd) hm
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) (y i) (hys i)
  have hAHc i : ContinuousOn (AH i) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ (hHc i)
  have hAQc : ContinuousOn AQ (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ hq.continuousOn.abs
  have hAH0 i t : 0 ≤ AH i t := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
  have hAQ0 t : 0 ≤ AQ t := integral_nonneg (fun x => abs_nonneg _)
  have hAHb i : (∫ t in s..d, AH i t) ≤ 2 * δ := by
    have hh := hy.hessian_energy_le hS hK hg ha hTb hflowδ hcarrierδ
      ⟨hδ, hδ1⟩ (by norm_num : (0 : ℝ) < 1) hsc hsd.le hed i
    have hl := div_le_div_of_nonneg_left hδ.le (by norm_num : (0 : ℝ) < 1 / 2) hleft
    have hr := div_le_div_of_nonneg_left hδ.le (by norm_num : (0 : ℝ) < 1 / 2) hright
    simp only [one_pow, mul_one] at hh
    change (∫ t in s..d, AH i t) ≤ _ at hh
    linarith only [hh, hl, hr]
  have hσ1 : σ < 1 := hσ.2.trans_lt (by norm_num)
  have hσinv : (2 : ℝ) ≤ σ⁻¹ := by
    have hh := inv_anti₀ hσ.1 hσ.2
    norm_num at hh
    exact hh
  have hsσ : splittingStart T σ 1 ≤ s := by
    dsimp [s, splittingStart]; nlinarith only [hσinv]
  have hdσ : d ≤ splittingEnd T σ 1 := by
    dsimp [d, splittingEnd]; nlinarith only [hσ.2]
  have hrad := hy.almostRadial_fullDimension_energy_small hss hst hS hK hg ha hTb hflow
    ⟨hσ.1, hσ1⟩ hsmall (by simpa only [one_pow] using hanchor)
  let R := fun t => ∫ x, |q t x| + normGradSqFun (g t) (q t) x ∂ν t
  change IntegrableOn R _ ∧ (∫ t in _.._, R t) ≤ σ * 1 ^ 4 at hrad
  have hRi : IntervalIntegrable R volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd.le).mpr
      (hrad.1.mono_set (Icc_subset_Icc hsσ hdσ))
  have hRb : (∫ t in s..d, R t) ≤ σ := by
    have hh := intervalIntegral.integral_mono_interval hsσ hsd.le hdσ
      (Filter.Eventually.of_forall (fun t => integral_nonneg
        (fun x => add_nonneg (abs_nonneg _) (normGradSqFun_nonneg _ _ _))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (splitting_time_order (T := T) hσ.1 hσ1 (by norm_num : (0 : ℝ) < 1)).1.le).mpr
          hrad.1)
    exact hh.trans (by simpa only [one_pow, mul_one] using hrad.2)
  have hi (u : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : Integrable (u t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQc : ContinuousOn (Function.uncurry (fun t x => normGradSqFun (g t) (q t) x))
      (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := q) hm hq).continuousOn
  have hAQb : (∫ t in s..d, AQ t) ≤ σ := by
    apply le_trans (intervalIntegral.integral_mono_on hsd.le
      (hAQc.intervalIntegrable_of_Icc hsd.le) hRi ?_) hRb
    intro t ht
    exact integral_mono (hi (fun t x => |q t x|) hq.continuousOn.abs t ht)
      (hi (fun t x => |q t x| + normGradSqFun (g t) (q t) x)
        (hq.continuousOn.abs.add hQc) t ht)
      (fun x => le_add_of_nonneg_right (normGradSqFun_nonneg _ _ _))
  have hFc : ContinuousOn F (Icc s d) :=
    (continuousOn_finsetSum Finset.univ (fun i _ => hAHc i)).add hAQc
  have hFb : (∫ t in s..d, F t) ≤ B := by
    rw [show F = (fun t => (∑ i, AH i t) + AQ t) from rfl,
      intervalIntegral.integral_add
        ((continuousOn_finsetSum Finset.univ (fun i _ => hAHc i)).intervalIntegrable_of_Icc
          hsd.le) (hAQc.intervalIntegrable_of_Icc hsd.le),
      intervalIntegral.integral_finsetSum (fun i _ => (hAHc i).intervalIntegrable_of_Icc hsd.le)]
    have hh := add_le_add (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hAHb i)) hAQb
    simpa [B, n, mul_comm, mul_left_comm, mul_assoc] using hh
  have hvol : volume (Icc s d) = 1 := by rw [Real.volume_Icc, hlen]; norm_num
  obtain ⟨t, ht, hFt⟩ := exists_le_setAverage (by rw [hvol]; exact one_ne_zero)
    (by rw [hvol]; exact ENNReal.one_ne_top) hFc.integrableOn_Icc
  have hFt' : F t ≤ B := by
    have hmvol : volume.real (Icc s d) = 1 := by simp [Measure.real, hvol]
    rw [setAverage_eq, hmvol, inv_one, one_smul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hsd.le] at hFt
    exact hFt.trans hFb
  have hHt i : AH i t ≤ B :=
    ((Finset.single_le_sum (fun j _ => hAH0 j t) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (hAQ0 t))).trans hFt'
  have hQt : AQ t ≤ B := (le_add_of_nonneg_left (Finset.sum_nonneg
    (fun i _ => hAH0 i t))).trans hFt'
  let τ := T - t
  have hτ : τ ∈ Icc (1 : ℝ) 2 := by
    dsimp only [τ, s, d] at *
    constructor <;> linarith only [ht.1, ht.2]
  have hτ0 : 0 < τ := lt_of_lt_of_le (by norm_num) hτ.1
  have htτ : T - τ = t := by dsimp [τ]; ring
  let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
  have hHs i : (∫ x, Real.sqrt (H2 i t x) ∂ν t) ≤ Real.sqrt B := by
    have hh := integral_sqrt_mul_sqrt_le (hi _ (hHc i) t ht)
      (integrable_const (1 : ℝ) : Integrable (fun _ : M => (1 : ℝ)) (ν t))
      (fun x => normSq0S_nonneg _ _ _ _) (fun _ => zero_le_one)
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul, Real.sqrt_one, mul_one] at hh
    exact hh.trans (Real.sqrt_le_sqrt (hHt i))
  let G := fun i j t x => |(g t).inner x (gradientFun (g t) (y i t) x)
    (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
  have hGc i j : ContinuousOn (Function.uncurry (G i j)) (Icc s d ×ˢ univ) :=
    ((gradient_pairing_contMDiffOn_family g hm (y i) (y j) (hys i) (hys j)).sub
      contMDiffOn_const).continuousOn.abs
  have hGb i j : (∫ x, G i j t x ∂ν t) ≤ 18 * δ := by
    have hh := hy.gram_l1_le_on_epsilon_band hS hK hg ha hTb hflowδ hcarrierδ
      hδ (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) (by linarith only [hδcap])
      (by norm_num : (0 : ℝ) < 1)
      (show t ∈ Icc (splittingStart T (1 / 2) 1) (splittingEnd T (1 / 2) 1) by
        norm_num [splittingStart, splittingEnd]
        dsimp [s, d] at ht
        constructor <;> linarith only [ht.1, ht.2]) i j
    change (∫ x, G i j t x ∂ν t) ≤ _ at hh
    linarith only [hh]
  have hdef (x : M) :
      |kernelPotential g K t T p x - (∑ i, y i t x ^ 2) / (4 * τ) -
          pointedNashEntropy g K (T - 1) T p| = |q t x| / (4 * τ) := by
    have heq : kernelPotential g K t T p x - (∑ i, y i t x ^ 2) / (4 * τ) -
        pointedNashEntropy g K (T - 1) T p = q t x / (4 * τ) := by
      dsimp [q, almostRadialPotential]
      simp only [one_pow]
      rw [show T - t = τ from rfl]
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos (by norm_num) hτ0)]
  refine ⟨τ, hτ, ?_⟩
  rw [htτ]
  dsimp only [g] at hdef
  simp_rw [hdef]
  change (∫ x, Real.sqrt τ * (∑ i, Real.sqrt (H2 i t x)) +
    (∑ i, ∑ j, G i j t x) + |q t x| / (4 * τ) ∂ν t) ≤ _
  have hHsi i := hi (fun t x => Real.sqrt (H2 i t x)) (hHc i).sqrt t ht
  have hGi i j := hi _ (hGc i j) t ht
  have hHsum : Integrable (fun x => ∑ i, Real.sqrt (H2 i t x)) (ν t) :=
    integrable_finsetSum Finset.univ (fun i _ => hHsi i)
  have hGsum : Integrable (fun x => ∑ i, ∑ j, G i j t x) (ν t) :=
    integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hGi i j))
  have hsplit := integral_add ((hHsum.const_mul (Real.sqrt τ)).add hGsum)
    ((hi (fun t x => |q t x|) hq.continuousOn.abs t ht).div_const (4 * τ))
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add (hHsum.const_mul (Real.sqrt τ)) hGsum, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hHsi i),
    integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hGi i j)), integral_div]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hGi _ j)]
  have hHB : Real.sqrt τ * (∑ i, ∫ x, Real.sqrt (H2 i t x) ∂ν t) ≤
      Real.sqrt 2 * n * Real.sqrt B := by
    have hh := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hHs i)) (Real.sqrt_nonneg τ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hright' := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτ.2)
      (mul_nonneg hn (Real.sqrt_nonneg B))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    simpa only [mul_assoc] using hh.trans hright'
  have hGB : (∑ i, ∑ j, ∫ x, G i j t x ∂ν t) ≤ 18 * n ^ 2 * δ := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hGb i j))
    simpa [n, pow_two, mul_comm, mul_left_comm, mul_assoc] using hh
  have hQB : AQ t / (4 * τ) ≤ B / 4 := by
    calc
      _ ≤ AQ t / 4 := div_le_div_of_nonneg_left (hAQ0 t) (by norm_num)
        (by linarith only [hτ.1])
      _ ≤ _ := div_le_div_of_nonneg_right hQt (by norm_num)
  exact add_le_add (add_le_add hHB hGB) hQB

end RicciFlow.Bamler.Structure
