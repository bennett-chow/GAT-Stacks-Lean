/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RadialWeakDerivative
import HarmonicMaps.MeasureTheory.Affine
import HarmonicMaps.MeasureTheory.BallIntegral
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Mollification
import DifferentialGeometry.Analysis.Integration.L2Convergence
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
import DifferentialGeometry.Analysis.Integration.Integral.MeanSquareDeviation

/-!
# Radial dilation and oscillation for actual Sobolev functions

The fundamental theorem of calculus and the dilation Jacobian give a radial
half-dilation estimate. Compact interior extension and mollification transfer
that estimate to the actual H1 witness on the open ball B2. The vector-valued
estimate then controls B2 mean-square oscillation by B1 oscillation and the
actual radial weak derivative, without a pointwise representative assumption.
-/

section

open MeasureTheory Filter Set Metric
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal NNReal Topology Pointwise
noncomputable section

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem radial_half_difference_sq_le
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : E) :
    (f x - f ((1 / 2 : ℝ) • x)) ^ 2 ≤
      2 * ∫ t in Icc (1 / 2 : ℝ) 1, (fderiv ℝ f (t • x) (t • x)) ^ 2 := by
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => f (t • x))
      (fderiv ℝ f (t • x) x) t :=
    (hf.differentiable_one (t • x)).hasFDerivAt.comp_hasDerivAt t
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const x)
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (t • x) x) :=
    ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hradc : Continuous (fun t : ℝ => fderiv ℝ f (t • x) (t • x)) :=
    ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_id.smul continuous_const)).clm_apply
        (continuous_id.smul continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc (1 / 2 : ℝ) 1) => hder t)
    (hc.intervalIntegrable (1 / 2) 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at hFTC
  simp only [one_smul] at hFTC
  have hm : MemLp (fun t : ℝ => fderiv ℝ f (t • x) x) 2
      (volume.restrict (Icc (1 / 2 : ℝ) 1)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hc).isBounded.exists_norm_le
    apply MemLp.of_bound hc.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC _ (mem_image_of_mem _ ht)
  have hCS := integral_sq_le_measure_mul_integral_sq hm
  have hmeasure : (volume.restrict (Icc (1 / 2 : ℝ) 1)).real univ = 1 / 2 := by
    norm_num [Measure.real]
  rw [hmeasure, hFTC] at hCS
  have hpoint (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
      (fderiv ℝ f (t • x) x) ^ 2 ≤
        4 * (fderiv ℝ f (t • x) (t • x)) ^ 2 := by
    rw [map_smul, smul_eq_mul, mul_pow]
    have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_right ht2
      (sq_nonneg (fderiv ℝ f (t • x) x))]
  have hi : (∫ t in Icc (1 / 2 : ℝ) 1, (fderiv ℝ f (t • x) x) ^ 2) ≤
      4 * ∫ t in Icc (1 / 2 : ℝ) 1, (fderiv ℝ f (t • x) (t • x)) ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hc.pow 2).integrableOn_Icc
      ((hradc.pow 2).integrableOn_Icc.const_mul 4)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpoint t ht
  exact hCS.trans (by linarith only [hi])

private theorem continuous_memLp_closedBall {f : E → ℝ}
    (hf : Continuous f) (R : ℝ) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (closedBall (0 : E) R)) := by
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : E) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : E) R).measure_ne_top
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) R).image hf).isBounded.exists_norm_le
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  exact hC _ (mem_image_of_mem _ hx)

private theorem integral_closedBall_smul_le
    {F : E → ℝ} (hFc : Continuous F) (hF : ∀ x, 0 ≤ F x) (R : ℝ)
    {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    (∫ x in closedBall (0 : E) R, F (t • x)) ≤
      (2 : ℝ) ^ d * ∫ x in closedBall (0 : E) R, F x := by
  let S := closedBall (0 : E) R
  have ht0 : 0 < t := by linarith [ht.1]
  have hFi : IntegrableOn F S := hFc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : E) R)
  have hF0 : 0 ≤ ∫ x in S, F x := integral_nonneg hF
  have hsub : t • S ⊆ S := by
    rintro y ⟨x, hx, rfl⟩
    simp only [S, mem_closedBall, dist_zero_right]
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans
      (by simpa only [S, mem_closedBall, dist_zero_right] using hx)
  have hmono : (∫ x in t • S, F x) ≤ ∫ x in S, F x :=
    setIntegral_mono_set hFi (Eventually.of_forall hF) hsub.eventuallyLE
  change (∫ x in S, F (t • x)) ≤ _
  rw [Measure.setIntegral_comp_smul_of_pos volume F S ht0,
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hinv : t⁻¹ ≤ 2 := by
    apply (inv_le_comm₀ ht0 (by norm_num : (0 : ℝ) < 2)).mpr
    simpa only [inv_eq_one_div] using ht.1
  have hcoeff : (t ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) hinv d
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (pow_nonneg ht0.le d))).trans
    (mul_le_mul_of_nonneg_right hcoeff hF0)

/-- Smooth radial dilation, with the same ball on both sides and the actual
radial derivative. The constant is independent of the ball radius. -/
theorem integral_sq_sub_half_smul_le_of_contDiff
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    (∫ x in closedBall (0 : E) R, (f x - f ((1 / 2 : ℝ) • x)) ^ 2) ≤
      (2 : ℝ) ^ d * ∫ x in closedBall (0 : E) R, (fderiv ℝ f x x) ^ 2 := by
  let S := closedBall (0 : E) R
  let J := Icc (1 / 2 : ℝ) 1
  let Q (p : ℝ × E) := (fderiv ℝ f (p.1 • p.2) (p.1 • p.2)) ^ 2
  let F (x : E) := (fderiv ℝ f x x) ^ 2
  have hQc : Continuous Q := by
    apply Continuous.pow
    exact ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_fst.smul continuous_snd)).clm_apply
        (continuous_fst.smul continuous_snd)
  have hFc : Continuous F :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_id).pow 2
  have hQi : Integrable Q ((volume.restrict J).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hQc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0 : E) R))
  have htbound (t : ℝ) (ht : t ∈ J) :
      (∫ x in S, F (t • x)) ≤ (2 : ℝ) ^ d * ∫ x in S, F x :=
    integral_closedBall_smul_le hFc (fun _ => sq_nonneg _) R ht
  have hhalfc : Continuous (fun x : E => (1 / 2 : ℝ) • x) :=
    (continuous_id : Continuous (fun x : E => x)).const_smul (1 / 2 : ℝ)
  have hdiffc : Continuous (fun x : E => (f x - f ((1 / 2 : ℝ) • x)) ^ 2) :=
    (hf.continuous.sub (hf.continuous.comp hhalfc)).pow 2
  have hdiff : IntegrableOn (fun x => (f x - f ((1 / 2 : ℝ) • x)) ^ 2) S :=
    hdiffc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)
  calc
    _ ≤ ∫ x in S, 2 * ∫ t in J, Q (t, x) := by
      apply integral_mono_ae hdiff (hQi.integral_prod_right.const_mul 2)
      exact Eventually.of_forall fun x => radial_half_difference_sq_le hf x
    _ = 2 * ∫ t in J, ∫ x in S, Q (t, x) := by
      rw [integral_const_mul]
      exact congrArg (fun z : ℝ => 2 * z)
        (integral_integral_swap (f := fun t x => Q (t, x)) hQi).symm
    _ ≤ 2 * ∫ t in J, (2 : ℝ) ^ d * ∫ x in S, F x := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply integral_mono_ae hQi.integral_prod_left (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact htbound t ht
    _ = _ := by
      simp only [integral_const, smul_eq_mul, S, J]
      norm_num [Measure.real]
      ring

end DeGiorgi
end

end

section

open MeasureTheory Filter Set Metric
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem radial_fderiv_eq_sum (f : E → ℝ) (x : E) :
    fderiv ℝ f x x = ∑ j : Fin d, x j * fderiv ℝ f x (EuclideanSpace.single j 1) := by
  have hx : (∑ j : Fin d, x j • EuclideanSpace.single j 1) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  simpa only [map_sum, map_smul, smul_eq_mul] using
    (congrArg (fderiv ℝ f x) hx).symm

private theorem inner_eq_radial_sum (g x : E) :
    inner ℝ g x = ∑ j : Fin d, x j * g j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]

private theorem coordinate_memLp_top_closedBall (R : ℝ) (j : Fin d) :
    MemLp (fun x : E => x j) ⊤ (volume.restrict (closedBall (0 : E) R)) :=
  continuous_memLp_closedBall (EuclideanSpace.proj j).continuous R ⊤

private theorem tendsto_eLpNorm_mul_sub_of_memLp_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {u w : α → ℝ} (hw : MemLp w ⊤ μ)
    (hf : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => w x * f n x - w x * u x) 2 μ)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => eLpNorm w ⊤ μ *
      eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr hw.eLpNorm_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le)
  intro n
  have heq : (fun x => w x * f n x - w x * u x) = w • (f n - u) := by
    funext x
    change w x * f n x - w x * u x = w x * (f n x - u x)
    ring
  change eLpNorm (fun x => w x * f n x - w x * u x) 2 μ ≤
    eLpNorm w ⊤ μ * eLpNorm (fun x => f n x - u x) 2 μ
  rw [heq]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hw.aestronglyMeasurable

private theorem memLp_radial_closedBall
    {u : E → ℝ} (hu : MemW1pWitness 2 u univ) (R : ℝ) :
    MemLp (fun x => inner ℝ (hu.weakGrad x) x) 2
      (volume.restrict (closedBall (0 : E) R)) := by
  simp_rw [inner_eq_radial_sum]
  apply memLp_finsetSum Finset.univ
  intro j _
  have hj : MemLp (fun x => hu.weakGrad x j) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp j
  exact (coordinate_memLp_top_closedBall R j).fun_mul (hj.restrict _)

private theorem tendsto_radial_mollify_on_closedBall
    {u : E → ℝ} (hu : MemW1pWitness 2 u univ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (mollifyEps (d := d) (hε n) u) x x - inner ℝ (hu.weakGrad x) x)
        2 (volume.restrict (closedBall (0 : E) R))) atTop (𝓝 0) := by
  let f (n : ℕ) := mollifyEps (d := d) (hε n) u
  let μ := volume.restrict (closedBall (0 : E) R)
  have hcoord (j : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (f n) x (EuclideanSpace.single j 1) - hu.weakGrad x j)
        2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_partial_mollifyEps_sub_weakGrad hu hε hε0 j) (fun _ => zero_le)
    intro n
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hweighted (j : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => x j * fderiv ℝ (f n) x (EuclideanSpace.single j 1) -
        x j * hu.weakGrad x j) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_mul_sub_of_memLp_top (coordinate_memLp_top_closedBall R j) (hcoord j)
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hweighted j)
  simp only [Finset.sum_const_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro n
  have heq : (fun x => fderiv ℝ (f n) x x - inner ℝ (hu.weakGrad x) x) =
      ∑ j : Fin d, fun x => x j * fderiv ℝ (f n) x (EuclideanSpace.single j 1) -
        x j * hu.weakGrad x j := by
    funext x
    simp only [radial_fderiv_eq_sum, inner_eq_radial_sum, Finset.sum_apply,
      Finset.sum_sub_distrib]
  change eLpNorm (fun x => fderiv ℝ (f n) x x - inner ℝ (hu.weakGrad x) x) 2 μ ≤ _
  rw [heq]
  exact eLpNorm_sum_le (by norm_num)

private theorem tendsto_half_dilation_L2
    {f : ℕ → E → ℝ} {u : E → ℝ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hu : MemLp u 2 volume)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n ((1 / 2 : ℝ) • x) -
      u ((1 / 2 : ℝ) • x)) 2 volume) atTop (𝓝 0) := by
  let C : ℝ≥0∞ := ENNReal.ofReal |(((1 / 2 : ℝ) ^ d)⁻¹)| ^ (1 / (2 : ℝ≥0∞)).toReal
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_ne_top
  have h := ENNReal.Tendsto.const_mul hlim (Or.inr hC)
  have heq (n : ℕ) : eLpNorm (fun x => f n ((1 / 2 : ℝ) • x) -
      u ((1 / 2 : ℝ) • x)) 2 volume = C *
        eLpNorm (fun x => f n x - u x) 2 volume := by
    have hm := ((hf n).sub hu).restrict (univ : Set E)
    have he := eLpNorm_comp_add_smul volume (p := 2) hm.aestronglyMeasurable
      (0 : E) (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hsub : (f n - u : E → ℝ) = fun x => f n x - u x := rfl
    rw [hsub] at he
    simpa only [zero_add, preimage_univ, Measure.restrict_univ,
      finrank_euclideanSpace_fin, C] using he
  simpa only [← heq, mul_zero] using h

private theorem memLp_half_dilation {u : E → ℝ} (hu : MemLp u 2 volume) :
    MemLp (fun x => u ((1 / 2 : ℝ) • x)) 2 volume := by
  have hm : MemLp u 2 (volume.restrict univ) := by
    simpa only [Measure.restrict_univ] using hu
  simpa only [zero_add, preimage_univ, Measure.restrict_univ] using
    hm.comp_add_smul (0 : E) (by norm_num : (1 / 2 : ℝ) ≠ 0)

private theorem global_H1_radial_dilation_closedBall
    {u : E → ℝ} (hu : MemW1pWitness 2 u univ) (R : ℝ) :
    (∫ x in closedBall (0 : E) R, (u x - u ((1 / 2 : ℝ) • x)) ^ 2) ≤
      (2 : ℝ) ^ d * ∫ x in closedBall (0 : E) R,
        (inner ℝ (hu.weakGrad x) x) ^ 2 := by
  let ε (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let f (n : ℕ) := mollifyEps (d := d) (hε n) u
  let μ := volume.restrict (closedBall (0 : E) R)
  have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hu.memLp
  have hfsm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n) :=
    mollifyEps_contDiff (hε n) (huL.locallyIntegrable (by norm_num))
  have hfL (n : ℕ) : MemLp (f n) 2 volume :=
    lt_of_le_of_lt (eLpNorm_mollifyEps_le (hε n) huL) huL.eLpNorm_lt_top
  have hflim := tendsto_eLpNorm_mollifyEps_sub_of_memLp huL hε hε0
  have hhalflim := tendsto_half_dilation_L2 hfL huL hflim
  have hdiffglobal : Tendsto (fun n => eLpNorm (fun x =>
      (f n x - f n ((1 / 2 : ℝ) • x)) - (u x - u ((1 / 2 : ℝ) • x))) 2 volume)
      atTop (𝓝 0) := by
    have hsum := hflim.add hhalflim
    simp only [add_zero] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    intro n
    have heq : (fun x => (f n x - f n ((1 / 2 : ℝ) • x)) -
        (u x - u ((1 / 2 : ℝ) • x))) =
        (fun x => f n x - u x) - (fun x => f n ((1 / 2 : ℝ) • x) -
          u ((1 / 2 : ℝ) • x)) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    change eLpNorm (fun x => (f n x - f n ((1 / 2 : ℝ) • x)) -
      (u x - u ((1 / 2 : ℝ) • x))) 2 volume ≤ _
    rw [heq]
    exact eLpNorm_sub_le (by norm_num)
  have hdiff : Tendsto (fun n => eLpNorm (fun x =>
      (f n x - f n ((1 / 2 : ℝ) • x)) - (u x - u ((1 / 2 : ℝ) • x))) 2 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiffglobal
      (fun _ => zero_le)
    intro n
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hleft := tendsto_integral_sq_of_eLpNorm_two
    (fun n => (hfL n |>.sub (memLp_half_dilation (hfL n))).restrict _)
    ((huL.sub (memLp_half_dilation huL)).restrict _) hdiff
  have hright := tendsto_integral_sq_of_eLpNorm_two
    (fun n => continuous_memLp_closedBall
      (((hfsm n).continuous_fderiv (by simp)).clm_apply continuous_id) R 2)
    (memLp_radial_closedBall hu R) (tendsto_radial_mollify_on_closedBall hu hε hε0 R)
  apply le_of_tendsto_of_tendsto hleft (hright.const_mul ((2 : ℝ) ^ d))
  exact Eventually.of_forall fun n =>
    integral_sq_sub_half_smul_le_of_contDiff ((hfsm n).of_le (by simp)) R

/-- Interior closed-ball radial dilation for the actual H1 witness. The source
may be larger than the tested ball; its boundary is never used as a trace. -/
theorem MemW1pWitness.integral_sq_sub_half_smul_closedBall_le
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    {R : ℝ} (hsub : closedBall (0 : E) R ⊆ Ω) :
    (∫ x in closedBall (0 : E) R, (u x - u ((1 / 2 : ℝ) • x)) ^ 2) ≤
      (2 : ℝ) ^ d * ∫ x in closedBall (0 : E) R,
        (inner ℝ (hu.weakGrad x) x) ^ 2 := by
  obtain ⟨U, hU, _, _, hval, hgrad⟩ := hu.exists_compactly_supported_extension
    (by norm_num) hΩ (isCompact_closedBall (0 : E) R) hsub
  have hhalf (x : E) (hx : x ∈ closedBall (0 : E) R) :
      (1 / 2 : ℝ) • x ∈ closedBall (0 : E) R := by
    rw [mem_closedBall, dist_zero_right, norm_smul]
    have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
    norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_of_le_one_left (norm_nonneg x) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans hx'
  have hleft : (∫ x in closedBall (0 : E) R, (U x - U ((1 / 2 : ℝ) • x)) ^ 2) =
      ∫ x in closedBall (0 : E) R, (u x - u ((1 / 2 : ℝ) • x)) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    change (U x - U ((1 / 2 : ℝ) • x)) ^ 2 =
      (u x - u ((1 / 2 : ℝ) • x)) ^ 2
    rw [hval hx, hval (hhalf x hx)]
  have hright : (∫ x in closedBall (0 : E) R, (inner ℝ (hU.weakGrad x) x) ^ 2) =
      ∫ x in closedBall (0 : E) R, (inner ℝ (hu.weakGrad x) x) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    change (inner ℝ (hU.weakGrad x) x) ^ 2 = (inner ℝ (hu.weakGrad x) x) ^ 2
    rw [hgrad hx]
  simpa only [hleft, hright] using global_H1_radial_dilation_closedBall hU R

private theorem memLp_radial_ball_two {u : E → ℝ}
    (hu : MemW1pWitness 2 u (ball (0 : E) 2)) :
    MemLp (fun x => inner ℝ (hu.weakGrad x) x) 2
      (volume.restrict (ball (0 : E) 2)) := by
  apply hu.weakGrad_memLp.norm.of_le_mul (c := 2)
    (hu.weakGrad_memLp.aestronglyMeasurable.inner continuous_id.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hx' : ‖x‖ ≤ 2 := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hx)
  rw [Real.norm_of_nonneg (norm_nonneg (hu.weakGrad x))]
  exact (norm_inner_le_norm (hu.weakGrad x) x).trans (by
    nlinarith [norm_nonneg (hu.weakGrad x)])

/-- The actual scalar H1 radial-dilation estimate on the OPEN source ball B2.
The value at x/2 is the same function, and the right side uses its retained weak
 gradient. No boundary trace or pointwise radial representative is assumed. -/
theorem MemW1pWitness.integral_sq_sub_half_smul_ball_two_le
    {u : E → ℝ} (hu : MemW1pWitness 2 u (ball (0 : E) 2)) :
    (∫ x in ball (0 : E) 2, (u x - u ((1 / 2 : ℝ) • x)) ^ 2) ≤
      (2 : ℝ) ^ d * ∫ x in ball (0 : E) 2,
        (inner ℝ (hu.weakGrad x) x) ^ 2 := by
  have hlefti : IntegrableOn (fun x => (u x - u ((1 / 2 : ℝ) • x)) ^ 2)
      (ball (0 : E) 2) := (hu.memLp.sub
        (hu.memLp.comp_smul_ball (a := (1 / 2 : ℝ)) (by norm_num))).integrable_sq
  have hrighti : IntegrableOn (fun x => (inner ℝ (hu.weakGrad x) x) ^ 2)
      (ball (0 : E) 2) := (memLp_radial_ball_two hu).integrable_sq
  apply integral_ball_le_mul_integral_ball_of_closedBall hlefti hrighti
  intro R hR
  exact hu.integral_sq_sub_half_smul_closedBall_le
    isOpen_ball (closedBall_subset_ball hR)

/-- Vector-valued H1 radial dilation, on the exact open B2 source. The norm
on the right is that of the actual weak differential applied to the position. -/
theorem integral_norm_sub_half_smul_ball_two_le
    {n : ℕ} {u : E → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball (0 : E) 2)) :
    (∫ x in ball (0 : E) 2, ‖u x - u ((1 / 2 : ℝ) • x)‖ ^ 2) ≤
      (2 : ℝ) ^ d * ∫ x in ball (0 : E) 2, ‖weakDifferential hu x x‖ ^ 2 := by
  have hLi (a : Fin n) : IntegrableOn
      (fun x => (u x a - u ((1 / 2 : ℝ) • x) a) ^ 2) (ball (0 : E) 2) :=
    ((hu a).memLp.sub ((hu a).memLp.comp_smul_ball
      (a := (1 / 2 : ℝ)) (by norm_num))).integrable_sq
  have hRi (a : Fin n) : IntegrableOn
      (fun x => (inner ℝ ((hu a).weakGrad x) x) ^ 2) (ball (0 : E) 2) :=
    (memLp_radial_ball_two (hu a)).integrable_sq
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
    weakDifferential_apply_component]
  rw [integral_finsetSum _ (fun a _ => hLi a),
    integral_finsetSum _ (fun a _ => hRi a), Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (hu a).integral_sq_sub_half_smul_ball_two_le

end DeGiorgi
end

end

section

open MeasureTheory Filter Set Metric
open DifferentialGeometry.Analysis
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

/-- B2 mean-square oscillation is controlled by B1 oscillation about any fixed
constant and the actual full radial weak derivative on B2. -/
theorem average_oscillation_ball_two_le_inner_add_radial
    {u : E → F} (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball (0 : E) 2)) (c : F) :
    (⨍ x in ball (0 : E) 2, ‖u x - ⨍ y in ball (0 : E) 2, u y‖ ^ 2) ≤
      2 * (⨍ x in ball (0 : E) 1, ‖u x - c‖ ^ 2) +
        2 * (2 : ℝ) ^ d * ⨍ x in ball (0 : E) 2, ‖weakDifferential hu x x‖ ^ 2 := by
  let μ : Measure E := volume.restrict (ball (0 : E) 2)
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := 2)⟩
  have hum : MemLp u 2 μ := MemLp.of_eval_piLp fun a => (hu a).memLp
  have hhalf : MemLp (fun x => u ((1 / 2 : ℝ) • x)) 2 μ :=
    MemLp.of_eval_piLp fun a => (hu a).memLp.comp_smul_ball
      (a := (1 / 2 : ℝ)) (by norm_num)
  have hmin := integral_norm_sub_average_sq_le_integral_norm_sub_sq hum c
  have htri := integral_norm_sub_const_sq_le_two_difference_add hum hhalf c
  have hrad := integral_norm_sub_half_smul_ball_two_le hu
  have hbound : (∫ x, ‖u x - ⨍ y, u y ∂μ‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖u ((1 / 2 : ℝ) • x) - c‖ ^ 2 ∂μ) +
        2 * (2 : ℝ) ^ d * ∫ x, ‖weakDifferential hu x x‖ ^ 2 ∂μ := by
    change (∫ x, ‖u x - u ((1 / 2 : ℝ) • x)‖ ^ 2 ∂μ) ≤ _ at hrad
    linarith only [hmin, htri, hrad]
  have havg : (⨍ x, ‖u x - ⨍ y, u y ∂μ‖ ^ 2 ∂μ) ≤
      2 * (⨍ x, ‖u ((1 / 2 : ℝ) • x) - c‖ ^ 2 ∂μ) +
        2 * (2 : ℝ) ^ d * ⨍ x, ‖weakDifferential hu x x‖ ^ 2 ∂μ := by
    have hm := mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ (μ.real univ)⁻¹ from inv_nonneg.mpr measureReal_nonneg)
    simp only [average_eq, smul_eq_mul] at hm ⊢
    convert hm using 1
    ring
  have hpre : (fun x : E => (0 : E) + (1 / 2 : ℝ) • x) ⁻¹' ball (0 : E) 1 =
      ball (0 : E) 2 := by
    convert preimage_add_smul_ball (0 : E) (0 : E)
      (by norm_num : (0 : ℝ) < 1 / 2) 2 using 1
    norm_num
  have hscale : (⨍ x in ball (0 : E) 2, ‖u ((1 / 2 : ℝ) • x) - c‖ ^ 2) =
      ⨍ x in ball (0 : E) 1, ‖u x - c‖ ^ 2 := by
    have hh := setAverage_comp_add_smul volume (fun x => ‖u x - c‖ ^ 2)
      (0 : E) (by norm_num : (1 / 2 : ℝ) ≠ 0) (ball (0 : E) 1)
    rw [hpre] at hh
    simpa only [zero_add] using hh
  change (⨍ x in ball (0 : E) 2, ‖u x - ⨍ y in ball (0 : E) 2, u y‖ ^ 2) ≤
    2 * (⨍ x in ball (0 : E) 2, ‖u ((1 / 2 : ℝ) • x) - c‖ ^ 2) +
      2 * (2 : ℝ) ^ d * ⨍ x in ball (0 : E) 2, ‖weakDifferential hu x x‖ ^ 2 at havg
  rwa [hscale] at havg

end DeGiorgi
end

end
