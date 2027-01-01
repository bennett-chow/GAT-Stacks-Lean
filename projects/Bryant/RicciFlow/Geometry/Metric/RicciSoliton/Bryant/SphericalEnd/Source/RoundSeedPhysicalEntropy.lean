/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundIntrinsicArea
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundEntropyCoefficient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedRegularity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RecenteredRoundEntropy

/-! # The original physical Nash constant at a tangent with round three-cylinder metric slices -/
noncomputable section
open Set Filter MeasureTheory Real DifferentialGeometry Manifold Bamler
open MetricFlow MetricFlowPair SmoothFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal NNReal
universe u
namespace BryantBlueprint
open SphericalEnd PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A true physical entropy-flat diagonal realizing the metric-only round seed has the
round three-cylinder Nash constant. It is computed from the original normalized heat
density, whose mass is one in its actual intrinsic Riemannian volume. -/
theorem EntropyFlatTangent.entropy_eq_round_three (E : EntropyFlatTangent S Q)
    (hround : HasRoundThreeCylinderSlices Q) :
    E.entropy = log 2 + log π / 2 - 3 / 2 := by
  obtain ⟨F,μ,e,_,_,_,E',hE,B,p,D,hfull⟩ := E.exists_full_kernel_measure_radiusAtlas
  have hgauss := E'.ae_round_gaussian_of_countable_defects B D hfull
  have hmark := ae_round_coordinates_of_seed hround e
  have hmass : volume (Ioo (-2:ℝ) (-1)) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨s,hs,hcoords,hprofile⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass
    (ae_restrict_of_ae (hmark.and hgauss))
  have hs₀ : s < 0 := hs.2.trans (by norm_num)
  obtain ⟨θ,hθ⟩ := hcoords hs₀
  have hcov := D.roundChartImage_iUnion_eq_univ hs₀ θ
    (fun x => D.radius_pos_of_round_seed hround e _ hs₀)
  obtain ⟨a,ha⟩ := hprofile hs₀ θ hθ (by rw [hcov,compl_univ]; exact countable_empty)
  let q := (ofConjugateHeatFlowSupport μ).conjugate.probability ⟨s,hs₀.le⟩
  have hθm := (round_slice_isOpenEmbedding ⟨s,hs₀⟩ θ hθ).continuous.measurable
  have hμ := congrArg (fun ν => nativeBorelMeasure (X := RoundCylinder) ν) ha
  rw [nativeBorelMeasure_map _ _ hθm,nativeBorelMeasure_withDensity] at hμ
  let : IsProbabilityMeasure (Measure.map θ q.toMeasure) :=
    (Measure.isProbabilityMeasure_map_iff hθm.aemeasurable).mpr inferInstance
  have hn := (round_gaussian_volume_normalization ⟨s,hs₀⟩ (roundDensityCeiling E'.entropy s)
    a (Measure.map θ q.toMeasure) hμ).1
  have hτ : 0 < -s := neg_pos.mpr hs₀
  have hv : 0 ≤ -2*s := by linarith
  have hp : 0 < roundDensityCeiling E'.entropy s := by
    change 0 < (4*π*(-s))^(-(4:ℝ)/2) * exp (-(E'.entropy+3/2))
    positivity
  have hr := congrArg ENNReal.toReal hn
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hp.le (sqrt_nonneg _)),
    ENNReal.toReal_one,Real.coe_toNNReal _ hv] at hr
  change roundDensityCeiling E'.entropy s * √(2*π*(-2*s)) *
    (roundSphereSliceVolume ⟨s,hs₀⟩).real univ = 1 at hr
  rw [roundSphereSliceVolume_real_univ] at hr
  rw [← hE]
  apply entropy_of_round_coefficient (τ := -s) hτ
  simpa only [neg_neg,show 4*π*(-s) = 2*π*(-2*s) by ring,
    show 4*(-s) = -4*s by ring] using hr

/-- Every physical round seed lies strictly above the Gaussian density of any isolated
effective orbifold cone point of nontrivial group order. -/
theorem EntropyFlatTangent.neg_log_order_lt_entropy (E : EntropyFlatTangent S Q)
    (hround : HasRoundThreeCylinderSlices Q) {m : ℕ} (hm : 2 ≤ m) :
    -log (m : ℝ) < E.entropy := by
  rw [E.entropy_eq_round_three hround]
  obtain ⟨hpos,_,_,_,h⟩ := threeCylinder_entropy_gap m hm
  linarith

end BryantBlueprint
