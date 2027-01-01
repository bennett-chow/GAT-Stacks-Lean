/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.EuclideanGradientEnergy
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Geometry.Manifold.Riemannian.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! An actual planar compact-support Sobolev inequality from Mathlib's GNS theorem. -/
noncomputable section
open Bundle MeasureTheory Set Manifold
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private abbrev P := EuclideanSpace ℝ (Fin 2)
private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩

/-- On a fixed Euclidean planar ball, the L4 norm squared of any smooth compact
test is bounded by its actual Dirichlet energy, with one constant for all tests. -/
theorem exists_euclidean_plane_sobolev_energy (R : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ f : P → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Metric.closedBall 0 R →
      (∫ x, |f x| ^ (4 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) ≤
        S * ∫ x, normGradSqFun (euclideanMetric (E := P)) f x ∂volume := by
  let K := Metric.closedBall (0 : P) R
  let c : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure P) (4 / 3)
  let B := (volume K).toReal ^ (1 / (4 : ℝ))
  refine ⟨((c : ℝ) * B) ^ 2 + 1, by positivity, ?_⟩
  intro f hf hfc hfs
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hdfc : HasCompactSupport (fderiv ℝ f) := hfc.fderiv ℝ
  have hdfs : Function.support (fderiv ℝ f) ⊆ K :=
    fun _ hx => hfs (tsupport_fderiv_subset ℝ (subset_tsupport (fderiv ℝ f) hx))
  have hdf2 : MemLp (fderiv ℝ f) 2 volume := hdf.memLp_of_hasCompactSupport hdfc
  have hdf43 : MemLp (fderiv ℝ f) ((4 : ℝ≥0∞) / 3) volume := hdf.memLp_of_hasCompactSupport hdfc
  have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure P)
    (hf.of_le (by simp) : ContDiff ℝ 1 f) hfc
    (p := (4 / 3 : ℝ≥0)) (p' := (4 : ℝ≥0))
    (by norm_num [le_div_iff₀]) (by simp [P]) (by norm_num [P])
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat, ENNReal.coe_div, ENNReal.coe_ofNat] at hgns
  change eLpNorm f 4 volume ≤ (c : ℝ≥0∞) * eLpNorm (fderiv ℝ f) ((4 : ℝ≥0∞) / 3) volume at hgns
  have hgnsR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hdf43.eLpNorm_ne_top) hgns
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hgnsR
  change lpNorm f 4 volume ≤ (c : ℝ) * lpNorm (fderiv ℝ f) ((4 : ℝ≥0∞) / 3) volume at hgnsR
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := (volume : Measure P).restrict K) (f := fderiv ℝ f)
    (p := (4 : ℝ≥0∞) / 3) (q := 2) (by norm_num [ENNReal.div_le_iff]) (by norm_num)
  rw [eLpNorm_restrict_eq_of_support_subset hdf.aestronglyMeasurable hdfs,
    eLpNorm_restrict_eq_of_support_subset hdf.aestronglyMeasurable hdfs,
    Measure.restrict_apply_univ] at hcomp
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat, show (1 : ℝ) / (4 / 3) - 1 / 2 =
    1 / 4 by norm_num] at hcomp
  have hKfin : volume K ≠ ⊤ := (isCompact_closedBall (0 : P) R).measure_lt_top.ne
  have hcompR := ENNReal.toReal_mono (ENNReal.mul_ne_top hdf2.eLpNorm_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hKfin).ne) hcomp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hcompR
  change lpNorm (fderiv ℝ f) ((4 : ℝ≥0∞) / 3) volume ≤ lpNorm (fderiv ℝ f) 2 volume * B at hcompR
  have hb : lpNorm f 4 volume ≤ ((c : ℝ) * B) * lpNorm (fderiv ℝ f) 2 volume := by
    have hh := mul_le_mul_of_nonneg_left hcompR c.coe_nonneg
    nlinarith only [hgnsR, hh]
  have hs := pow_le_pow_left₀ (lpNorm_nonneg (f := f) (p := 4) (μ := volume)) hb 2
  have hf4 : lpNorm f 4 volume ^ 2 = (∫ x, |f x| ^ (4 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hf.continuous.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    rw [← Real.rpow_natCast, ← Real.rpow_mul
      (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (f x)) (4 : ℝ)))]
    norm_num
  have hd2 : lpNorm (fderiv ℝ f) 2 volume ^ 2 = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hdf.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg ‖fderiv ℝ f x‖))]
  rw [hf4, mul_pow, hd2] at hs
  simp_rw [normGradSq_euclidean_eq_norm_fderiv_sq]
  have he0 : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume := integral_nonneg (fun x => sq_nonneg _)
  nlinarith only [hs, he0]
/-- The planar Sobolev inequality in the canonical Riemannian measure and
energy, uniformly for all compact tests in the chosen ball. -/
theorem exists_euclidean_plane_riemannian_sobolev {R : ℝ} (hR : 0 < R) :
    ∃ S : ℝ, 0 < S ∧ ∀ f : P → ℝ, ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → tsupport f ⊆ riemannianBallOf (euclideanMetric (E := P)) 0 R →
      (∫ x, |f x| ^ (4 : ℝ)
        ∂riemannianVolumeMeasure 𝓘(ℝ, P) P (euclideanMetric (E := P))) ^ (1 / (2 : ℝ)) ≤
        S * ((∫ x, normGradSqFun (euclideanMetric (E := P)) f x
          ∂riemannianVolumeMeasure 𝓘(ℝ, P) P (euclideanMetric (E := P))) +
          ∫ x, f x ^ 2 ∂riemannianVolumeMeasure 𝓘(ℝ, P) P (euclideanMetric (E := P))) := by
  obtain ⟨S, hS, hSob⟩ := exists_euclidean_plane_sobolev_energy R
  refine ⟨S, hS, ?_⟩
  intro f hf hfc hfs
  have hs : tsupport f ⊆ Metric.closedBall (0 : P) R := by
    intro x hx
    have hh := hfs hx
    change riemannianEDist 𝓘(ℝ, P) (0 : P) x < ENNReal.ofReal R at hh
    rw [← IsRiemannianManifold.out, edist_dist, dist_zero_left] at hh
    have hnorm : ‖x‖ < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp hh
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm.le
  have hb := hSob f (contMDiff_iff_contDiff.mp hf) hfc hs
  simp only [riemannianVolumeMeasure_euclideanMetric]
  have hmass : 0 ≤ ∫ x : P, f x ^ 2 ∂volume := integral_nonneg (fun x => sq_nonneg (f x))
  exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hmass) hS.le)
end DifferentialGeometry
