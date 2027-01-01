/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.ScaledLineModel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity

/-! The actual shrinking round Ricci flow and its physical mass model. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass.Models
open Pro.MovingHodge Yuan.MovingSourceTrace
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The actual open interval avoids the nonsmooth endpoints of the positive extension. -/
def roundTime : RealTimeInterval where
  carrier := Ioo (-1 / 8) (1 / 8)
  regular := Ioo (-1 / 8) (1 / 8)
  initial := 0
  initial_mem := by constructor <;> norm_num
  regular_subset := subset_rfl
  regular_isOpen := isOpen_Ioo
  regular_mem_nhds := fun ht => isOpen_Ioo.mem_nhds ht

/-- The real Euclidean bilinear form with its ordinary real-linear type. -/
def roundEuclidean : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ

/-- The round spatial bilinear field is smooth in its unchanged model topology. -/
theorem roundInner_contDiff :
    ContDiff ℝ ∞ (fun z : ℂ =>
      Real.exp (2 * roundPotential z) • roundEuclidean) := by
  exact (contDiff_const.mul roundPotential_smooth).exp.smul contDiff_const

/-- Joint metric smoothness is proved on the original time-space product. -/
theorem roundJoint :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) ∞
      (fun p : ℝ × ℂ => (⟨p.2, (shrinkingMetric p.1).inner p.2⟩ :
        TotalSpace (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
          (fun z => TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
            TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ)))
      (roundTime.carrier ×ˢ (univ : Set ℂ)) := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space,
    ContinuousLinearMap.one_def]
  have hd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ∞ (fun q : ℝ × ℂ =>
      (1 - 2 * q.1) • (Real.exp (2 * roundPotential q.2) •
        roundEuclidean)) :=
    (contMDiff_const.sub (contMDiff_const.mul contMDiff_fst)).smul
      (roundInner_contDiff.contMDiff.comp contMDiff_snd)
  apply (hd p).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hp.1)] with q hq
  have hqbase : q.2 ∈ (trivializationAt (ℂ →L[ℝ] ℝ)
      (fun z => TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) p.2).baseSet := by
    simp [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
  ext v w
  change ((Trivialization.continuousLinearMapAt ℝ
    (trivializationAt (ℂ →L[ℝ] ℝ)
      (fun z => TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) p.2) q.2)
      ((shrinkingMetric q.1).inner q.2 v)) w = _
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hqbase]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.one_def]
  change (shrinkingMetric q.1).inner q.2 v w =
    (1 - 2 * q.1) * (Real.exp (2 * roundPotential q.2) * inner ℝ v w)
  erw [shrinkingMetric_inner, roundScale_eq hq]
  rfl

/-- The model is the native solution carrier with the actual prescribed metric. -/
def roundSolution : SolutionOn (I := 𝓘(ℝ, ℂ)) (M := ℂ) roundTime where
  base := { metric := shrinkingMetric }

/-- Curvature and time regularity are derived from joint smoothness and the Ricci equation. -/
theorem roundSolution_isSolution : IsSolutionOn roundSolution := by
  apply isSolutionOn_of_joint_metric roundTime isOpen_Ioo.uniqueDiffOn shrinkingMetric roundJoint
  intro t ht z v w
  exact (shrinkingMetric_evolution t ht z v w).hasDerivWithinAt

/-- The shrinking physical density and both tensor coefficients are exact. -/
theorem round_coefficients (t : ℝ) (ht : t ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) (z : ℂ) :
    density roundMetric (shrinkingMetric t) z = 1 - 2*t ∧
      (∀ α, covCoefficient roundMetric (shrinkingMetric t) z α = α) ∧
      (∀ v, vecCoefficient roundMetric (shrinkingMetric t) z v = (1 - 2*t)^2 • v) := by
  have hc := roundScale_pos t
  rw [shrinkingMetric_eq_scaleMetric]
  simp only [density_scale, covCoefficient_scale, vecCoefficient_scale,
    Complex.finrank_real_complex, Real.sqrt_sq_eq_abs, abs_of_pos hc]
  refine ⟨roundScale_eq ht, ?_, ?_⟩
  · intro α
    rw [div_self hc.ne', one_smul]
  · intro v
    rw [roundScale_eq ht, pow_two]

/-- The original round metric occurs at the zero reference time. -/
theorem shrinkingMetric_zero : shrinkingMetric 0 = roundMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  erw [shrinkingMetric_inner]
  norm_num [roundScale]

/-- The round Ricci tensor is the appropriate scalar multiple of the same physical metric. -/
theorem roundSolution_ricci (t : ℝ) (z : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    ricciTensor (shrinkingMetric t) z v w =
      (roundScale t)⁻¹ * (shrinkingMetric t).inner z v w := by
  change ricciTensorBilin (shrinkingMetric t) z v w = _
  rw [shrinkingMetric_ricci]
  erw [shrinkingMetric_inner]
  field_simp [(roundScale_pos t).ne']

/-- The scalar curvature is obtained by tracing the actual Ricci tensor. -/
theorem roundSolution_scalar (t : ℝ) (z : ℂ) :
    roundSolution.scalar t z = 2 / roundScale t := by
  have hr : metricRicciAt (shrinkingMetric t) z =
      (roundScale t)⁻¹ • metricTensor0S (shrinkingMetric t) z := by
    ext v
    have hv : v = vec2 (v 0) (v 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, metricRicciAt_apply_eq_ricciTensor]
    change ricciTensor (shrinkingMetric t) z (v 0) (v 1) =
      (roundScale t)⁻¹ * (shrinkingMetric t).inner z (v 0) (v 1)
    exact roundSolution_ricci t z _ _
  change metricScalarAt (shrinkingMetric t) z = _
  rw [metricScalarAt_def, hr, metricTracePair0SAt_smul, metricTracePair0SAt_metric,
    Complex.finrank_real_complex]
  push_cast
  ring

/-- The original physical volume scales by the round factor in real dimension two. -/
theorem round_volume (t : ℝ) :
    μ roundSolution t = ENNReal.ofReal (roundScale t) •
      riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ roundMetric := by
  change riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (shrinkingMetric t) = _
  rw [shrinkingMetric_eq_scaleMetric, volume_scaleMetric, Complex.finrank_real_complex,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (roundScale_pos t).le]

/-- The native fixed covector pairing cancels the actual volume factor. -/
theorem round_covectorMass (Ω : Set ℂ) (t : ℝ) (ht : t ∈ roundTime.regular)
    (u v : CovectorField 𝓘(ℝ, ℂ) ℂ) :
    covectorMass roundSolution Ω t u v =
      ∫ z in Ω, covPair roundMetric z (u z) (v z)
        ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ roundMetric := by
  unfold covectorMass
  rw [round_volume, Measure.restrict_smul, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (roundScale_pos t).le, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hp := covCoefficient_pair roundMetric (shrinkingMetric t) z (u z) (v z)
  rw [(round_coefficients t ht z).2.1, (round_coefficients t ht z).1,
    ← roundScale_eq ht] at hp
  exact hp.symm

/-- The forward physical mass derivative vanishes by actual Ricci and scalar cancellation. -/
theorem round_covectorMassDot (Ω : Set ℂ) (t : ℝ)
    (u v : CovectorField 𝓘(ℝ, ℂ) ℂ) :
    covectorMassDot roundSolution Ω t u v = 0 := by
  unfold covectorMassDot
  have hz : ∀ z, 2 * covectorRicci (shrinkingMetric t) u v z -
      roundSolution.scalar t z * covPair (shrinkingMetric t) z (u z) (v z) = 0 := by
    intro z
    rw [covectorRicci, roundSolution_ricci, roundSolution_scalar, covPair_eq_sharp]
    ring
  simp only [show roundSolution.base.metric = shrinkingMetric from rfl, hz, integral_zero]

/-- Reverse-clock mass has both the metric and physical-volume scaling factors. -/
theorem round_vectorMass (Ω : Set ℂ) (t : ℝ)
    (v w : VectorField 𝓘(ℝ, ℂ) ℂ) :
    reversedVectorMass roundSolution Ω 0 t v w = (roundScale (-t))^2 *
      ∫ z in Ω, roundMetric.inner z (v z) (w z)
        ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ roundMetric := by
  unfold reversedVectorMass
  rw [zero_sub, round_volume, Measure.restrict_smul, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (roundScale_pos (-t)).le, smul_eq_mul]
  have he : (fun z => (roundSolution.base.metric (-t)).inner z (v z) (w z)) =
      fun z => roundScale (-t) * roundMetric.inner z (v z) (w z) := by
    funext z
    exact shrinkingMetric_inner (-t) z (v z) (w z)
  rw [he, integral_const_mul]
  ring

/-- The reversed derivative includes the scalar-volume term with its positive sign. -/
theorem round_vectorMassDot (Ω : Set ℂ) (t : ℝ)
    (v w : VectorField 𝓘(ℝ, ℂ) ℂ) :
    reversedVectorMassDot roundSolution Ω 0 t v w = 4 * roundScale (-t) *
      ∫ z in Ω, roundMetric.inner z (v z) (w z)
        ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ roundMetric := by
  unfold reversedVectorMassDot
  rw [zero_sub, round_volume, Measure.restrict_smul, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (roundScale_pos (-t)).le, smul_eq_mul]
  have he : (fun z => 2 * ricciTensor (roundSolution.base.metric (-t)) z (v z) (w z) +
      roundSolution.scalar (-t) z * (roundSolution.base.metric (-t)).inner z (v z) (w z)) =
      fun z => 4 * roundMetric.inner z (v z) (w z) := by
    funext z
    rw [roundSolution_scalar]
    change 2 * ricciTensor (shrinkingMetric (-t)) z (v z) (w z) + _ = _
    rw [roundSolution_ricci]
    erw [shrinkingMetric_inner]
    field_simp [(roundScale_pos (-t)).ne']
    ring
  rw [he, integral_const_mul]
  ring

/-- Smoothness of the genuine fixed compact round covector. -/
theorem roundCovector_smooth : CovSmooth roundCovector := by
  intro x
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [roundCovector, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]
  apply (((roundBump.contDiff.smul contDiff_const).contMDiff :
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞
        (fun y => roundBump y • Complex.reCLM)) x).congr_of_eventuallyEq
  filter_upwards with y
  ext
  rfl

/-- Original covector support lies strictly within the physical unit domain. -/
theorem roundCovector_support :
    covectorSupport roundCovector ⊆ Metric.closedBall (0 : ℂ) (1/2) := by
  change covectorSupport roundCovector ⊆ Metric.closedBall (0 : ℂ) roundBump.rOut
  rw [← roundBump.tsupport_eq]
  apply closure_mono
  intro x hx
  change roundBump x ≠ 0
  intro hz
  apply hx
  simp only [roundCovector, hz, zero_smul]
  rfl

/-- The fixed covector support is compact in the original complex topology. -/
theorem roundCovector_compact : IsCompact (covectorSupport roundCovector) :=
  (isCompact_closedBall (0 : ℂ) (1/2)).of_isClosed_subset
    isClosed_closure roundCovector_support

/-- The bump equals one at the central point of the curved chart. -/
theorem roundBump_zero : roundBump 0 = 1 :=
  roundBump.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self]; exact le_of_lt roundBump.rIn_pos)

/-- The bump vanishes outside the same physical unit ball. -/
theorem roundBump_outside (z : ℂ) (hz : z ∉ Metric.ball (0 : ℂ) 1) : roundBump z = 0 := by
  apply roundBump.zero_of_le_dist
  have hd : 1 ≤ dist z 0 := not_lt.mp hz
  change (1/2 : ℝ) ≤ dist z 0
  linarith

/-- The genuine compact covector has positive restricted physical round mass. -/
theorem round_covector_mass_pos :
    0 < covectorMass roundSolution (Metric.ball (0 : ℂ) 1) 0
      roundCovector roundCovector := by
  rw [round_covectorMass _ _ (by constructor <;> norm_num)]
  let u := compactTensor roundMetric roundCovector roundCovector_smooth roundCovector_compact
  have hp := nativeCore_mass_pos roundMetric u 0 (by
    rw [nativeCore_compactTensor]
    intro hz
    have hv := congrArg (fun a : ℂ →L[ℝ] ℝ => a 1) hz
    change roundBump 0 * Complex.re 1 = 0 at hv
    rw [roundBump_zero] at hv
    norm_num at hv)
  dsimp only [u] at hp
  simp only [nativeCore_compactTensor] at hp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hp
  · intro z hz
    rw [show roundCovector z = 0 by
      change roundBump z • Complex.reCLM = 0
      rw [roundBump_outside z hz, zero_smul]]
    simp only [covPair_eq_sharp, ContinuousLinearMap.toLinearMap_zero, metricSharp_def,
      map_zero]

/-- The round vector pairing is an explicit positive compact scalar profile. -/
theorem round_vector_pair (z : ℂ) :
    roundMetric.inner z (roundVector z) (roundVector z) =
      Real.exp (2 * roundPotential z) * (roundBump z)^2 := by
  change Real.exp (2 * roundPotential z) *
    inner ℝ ((roundBump z : ℝ) • (1 : ℂ)) ((roundBump z : ℝ) • (1 : ℂ)) = _
  have hi : inner ℝ (1 : ℂ) (1 : ℂ) = 1 := by norm_num [Complex.inner]
  simp only [real_inner_smul_left, real_inner_smul_right, hi, mul_one]
  ring

/-- The fixed round vector has genuinely positive restricted physical mass. -/
theorem round_vector_mass_pos :
    0 < reversedVectorMass roundSolution (Metric.ball (0 : ℂ) 1) 0 0
      roundVector roundVector := by
  rw [round_vectorMass]
  norm_num only [neg_zero, roundScale, Set.mem_Ioo, neg_lt_self_iff, Nat.ofNat_pos,
    and_self, ite_true, mul_zero, sub_zero, one_pow, one_mul]
  simp_rw [round_vector_pair]
  let f : ℂ → ℝ := fun z => Real.exp (2 * roundPotential z) * (roundBump z)^2
  have hc : Continuous f :=
    (Real.continuous_exp.comp
      (continuous_const.mul roundPotential_smooth.continuous)).mul
      (roundBump.continuous.pow 2)
  have hs : HasCompactSupport f := by
    change HasCompactSupport (fun z => Real.exp (2 * roundPotential z) * (roundBump z)^2)
    simp only [pow_two]
    exact roundBump.hasCompactSupport.mul_right.mul_left
  let := riemannianVolumeMeasure_isOpenPosMeasure roundMetric
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts roundMetric
  have hp : 0 < ∫ z, f z ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ roundMetric :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs
      (fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (x := 0) (by
        dsimp only [f]
        rw [roundBump_zero, one_pow, mul_one]
        exact (Real.exp_pos _).ne')
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hp
  · intro z hz
    rw [roundBump_outside z hz, zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- The complete shrinking-round physical solution, mass laws, and native L² action. -/
theorem roundConsumer : RoundConsumer := by
  refine ⟨roundTime, roundSolution, roundSolution_isSolution, subset_rfl,
    fun _ => rfl, ?_, ?_⟩
  · intro t ht z
    rw [roundSolution_scalar, roundScale_eq ht]
  · refine ⟨round_vector_mass_pos, round_covector_mass_pos, ?_, round_coefficients, ?_⟩
    · intro t ht
      have hzero : (0 : ℝ) ∈ roundTime.regular := by constructor <;> norm_num
      have hn : -t ∈ Ioo (-1/8 : ℝ) (1/8) := by
        constructor <;> linarith [ht.1, ht.2]
      have hs : roundScale (-t) = 1 + 2*t := by rw [roundScale_eq hn]; ring
      refine ⟨(round_covectorMass _ t ht _ _).trans
        (round_covectorMass _ 0 hzero _ _).symm, round_covectorMassDot _ _ _ _, ?_, ?_⟩
      · rw [round_vectorMass, round_vectorMass, hs]
        norm_num [roundScale]
      · rw [round_vectorMassDot, round_vectorMass, hs]
        norm_num [roundScale]
    · have hc : IsCompact (closure (Metric.ball (0 : ℂ) 1)) :=
        (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
          (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
      obtain ⟨A, hA, _⟩ := l2Multiplier roundMetric (shrinkingMetric (1/16))
        (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball hc
      refine ⟨A, hA, ?_⟩
      have he := l2Action_eq_smul roundMetric (shrinkingMetric (1/16))
        (Metric.ball (0 : ℂ) 1) 1 (fun z α => by
          rw [(round_coefficients (1/16) (by constructor <;> norm_num) z).2.1, one_smul]) A hA
      intro f
      simpa only [one_smul] using he f

end Pro.MovingMass.Models
