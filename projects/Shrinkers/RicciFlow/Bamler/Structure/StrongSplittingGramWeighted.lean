/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Bamler.Structure.WeightedInnerSlab
import RicciFlow.Geometry.Operator.Gradient.ZeroDimension

/-! # Exponentially weighted time-slice Gram errors

Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map`,
`eq_nabyinabyj_p`. The unweighted doubled-power estimate and
`Prop_int_ealphaf` give the full clause for alpha in [0,1/4].
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A uniform tolerance for the exponentially weighted Gram clause. -/
def strongSplittingWeightedGramTolerance (n : ℕ) (ε : ℝ) : ℝ :=
  let η := min (ε / 2) (ε ^ 2 / Real.exp (11 * (n : ℝ)))
  min (η ^ 2 / 32) (η ^ 3 / (9 * ((3 : ℝ) ^ η⁻¹) ^ 2))

/-- The weighted Gram tolerance is positive for every positive target tolerance. -/
theorem strongSplittingWeightedGramTolerance_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < strongSplittingWeightedGramTolerance n ε := by
  unfold strongSplittingWeightedGramTolerance
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every real power in the source range has small exponentially weighted
Gram error on the entire closed target band, for arbitrary positive radius.
The actual flow is available through the pole; coordinates stay on their
original band. No Nash entropy or positive-dimension hypothesis is imposed. -/
theorem IsStrongSplittingMap.gram_rpow_exp_integral_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t p α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ strongSplittingWeightedGramTolerance (Module.finrank ℝ E) ε) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hp : p ∈ Icc (1 : ℝ) ε⁻¹) (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i j : Fin k) :
    (∫ x, |(S.base.metric t).inner x
      (gradientFun (S.base.metric t) (y i t) x)
      (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)| ^ p *
      Real.exp (α * kernelPotential S.base.metric K t T z x)
      ∂conjugateKernelMeasure S.base.metric K T z t) ≤ ε := by
  have hεpos : 0 < ε := hε.1
  let D := Real.exp (11 * (Module.finrank ℝ E : ℝ))
  let η := min (ε / 2) (ε ^ 2 / D)
  have hD : 0 < D := Real.exp_pos _
  have hηpos : 0 < η := by dsimp [η]; positivity
  have hηhalf : η ≤ ε / 2 := min_le_left _ _
  have hηe : η ≤ ε := by linarith only [hηhalf, hε.1]
  have hη1 : η < 1 := hηe.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hηpos.le (sub_nonneg.mpr hη1.le)]
  have hδmin : δ ≤ min (η ^ 2 / 32) (η ^ 3 / (9 * ((3 : ℝ) ^ η⁻¹) ^ 2)) := hsmall
  have hδη : δ ≤ η := by linarith only [hδmin.trans (min_le_left _ _), hηsq, hηpos]
  have hδe32 : δ ≤ ε / 32 := by
    linarith only [hδmin.trans (min_le_left _ _), hηsq, hηe]
  have hδe4 : δ ≤ ε / 4 := by linarith only [hδe32, hε.1]
  have hδe : δ ≤ ε := hδη.trans hηe
  have hδ1 : δ < 1 := hδe.trans_lt hε.2
  have hord := splitting_time_order (T := T) hδ hδ1 hr
  have hsub (β : ℝ) (hβ : 0 < β) (hβe : β ≤ ε) :
      Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
        Icc (splittingStart T β r) (splittingEnd T β r) :=
    Icc_subset_Icc (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ hβ hβe) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hβe (sq_nonneg r)) T)
  have htδ := hsub δ hδ hδe ht
  have htT := ht.2.trans_lt (splitting_time_order hε.1 hε.2 hr).2
  have hcarrierδ : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    fun q hq => hcarrier ⟨ha.trans hq.1, hq.2.trans hord.2.le⟩
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun q hq => hflow ⟨ha.trans_lt hq.1, hq.2⟩
  let ν := conjugateKernelMeasure S.base.metric K T z t
  let := hK.isProbabilityMeasure_conjugate (ha.trans htδ.1) htT.le hTb z
  by_cases hn : Module.finrank ℝ E = 0
  · have hh := hy.gram_l1_le_on_epsilon_band hS hK hg ha hTb
      ((Ioo_subset_Ioo le_rfl hord.2.le).trans hflowδ) hcarrierδ hδ hε hδe4 hr ht i i
    simp only [ite_true] at hh
    change (∫ x, |normGradSqFun (S.base.metric t) (y i t) x - 1| ∂ν) ≤ 9 * δ / ε at hh
    simp only [normGradSqFun_eq_zero_of_finrank_eq_zero hn, zero_sub, abs_neg, abs_one,
      integral_const, probReal_univ, one_smul] at hh
    have hlt : 9 * δ / ε < 1 := (div_lt_one hε.1).mpr (by
      linarith only [hδe32, hε.1])
    exact False.elim (not_lt_of_ge hh hlt)
  let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
  have h2p : 2 * p ∈ Icc (1 : ℝ) η⁻¹ := by
    have hi := inv_anti₀ hηpos hηhalf
    have he : (ε / 2)⁻¹ = 2 * ε⁻¹ := by ring
    rw [he] at hi
    constructor <;> linarith only [hp.1, hp.2, hi]
  have hmoment := hy.gram_rpow_integral_small hS hK hg ha hTb hflowδ hcarrierδ
    hδ ⟨hηpos, hη1⟩ hδmin hr (hsub η hηpos hηe ht) h2p i j
  let R := Real.sqrt (r ^ 2 / ε)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = r ^ 2 / ε := Real.sq_sqrt (by positivity)
  have hδhalf : δ ≤ ε / 2 := hδη.trans hηhalf
  have hinv : 2 / ε ≤ δ⁻¹ := by
    have hh := inv_anti₀ hδ hδhalf
    convert hh using 1
    ring
  have houter : a ≤ T - 2 * R ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
    rw [hR2]
    dsimp only [splittingStart] at ha
    have he : (2 / ε) * r ^ 2 = 2 * (r ^ 2 / ε) := by ring
    rw [he] at hh
    linarith only [ha, hh]
  have hinner : t ∈ Ico (T - (19 / 10) * R ^ 2) T := by
    refine ⟨?_, htT⟩
    rw [hR2]
    dsimp only [splittingStart] at ht
    have he : ε⁻¹ * r ^ 2 = r ^ 2 / ε := by ring
    rw [he] at ht
    nlinarith only [ht.1, div_nonneg (sq_nonneg r) hε.1.le]
  have hmass := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
    houter hRpos hTb hinner z (α := 2 * α) ⟨by linarith only [hα.1], by linarith only [hα.2]⟩
  have hmass' : (∫ x, Real.exp (2 * α * kernelPotential S.base.metric K t T z x) ∂ν) ≤ D := by
    apply hmass.trans (Real.exp_le_exp.mpr ?_)
    have hn0 : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_left (show 2 * α ≤ 1 by linarith only [hα.2])
      (show 0 ≤ 11 * (Module.finrank ℝ E : ℝ) by positivity)
    simpa only [mul_one] using hh
  let F := fun x => |(S.base.metric t).inner x (gradientFun (S.base.metric t) (y i t) x)
    (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)|
  let f := kernelPotential S.base.metric K t T z
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ Icc a b from
      fun q hq => ⟨ha.trans hq.1, (hq.2.trans hord.2.le).trans hTb⟩) Subset.rfl)
  have hpair := gradient_pairing_contMDiffOn_family S.base.metric hmetric
    (y i) (y j) (hy.smooth i) (hy.smooth j)
  have hFc : Continuous F := by
    have hc := (hpair.sub (contMDiffOn_const (c := (if i = j then 1 else 0 : ℝ)))).continuousOn
    exact (hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨htδ, mem_univ x⟩)).abs
  have hF0 (x : M) : 0 ≤ F x := abs_nonneg _
  have hfp : Continuous (fun x => F x ^ p) :=
    hFc.rpow_const (fun _ => Or.inr (by linarith only [hp.1]))
  have hw : Continuous (fun x => Real.exp (α * f x)) :=
    Real.continuous_exp.comp
      ((kernelPotential_contMDiff hK (ha.trans htδ.1) htT hTb z).continuous.const_mul α)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hF0 x) p))
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos (α * f x)).le))
    (hfp.memLp_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _))
    (hw.memLp_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _))
  have heF (x : M) : (F x ^ p) ^ (2 : ℝ) = F x ^ (2 * p) := by
    rw [← Real.rpow_mul (hF0 x)]
    congr 1
    ring
  have heW (x : M) : (Real.exp (α * f x)) ^ (2 : ℝ) = Real.exp (2 * α * f x) := by
    rw [Real.rpow_two, pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [heF, heW, ← Real.sqrt_eq_rpow] at hcs
  apply hcs.trans
  apply (mul_le_mul (Real.sqrt_le_sqrt hmoment) (Real.sqrt_le_sqrt hmass')
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg η) (Real.sqrt_nonneg D)) hε.1.le).mp
  rw [mul_pow, Real.sq_sqrt hηpos.le, Real.sq_sqrt hD.le]
  exact (le_div_iff₀ hD).mp (min_le_right _ _)

end RicciFlow.Bamler.Structure
