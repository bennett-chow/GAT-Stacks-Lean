/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalDichotomyClosedRadii
import RicciFlow.VolumeDichotomy.ClosedRadiiScalarBaseMoment
import RicciFlow.VolumeDichotomy.ClosedRadiiSignedSwitchingBand

/-! # The all-centers volume dichotomy from scalar derivative limits on rank-one sequences -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

universe u
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- For the classical model the only sequence estimate needed by both signed weights is
rank-one scalar derivative decay. The hypothesis is applied to the chosen minimal model kernel. -/
theorem volumeDichotomy_of_classical_blowup_and_rank_one_scalar_limits
    (h : FourDimensionalShrinker g f) {o : M}
    (B : ClassicalSmoothCanonicalBlowup (N := N) h.normalized o)
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (decay : ∀ κ : M → Kernel ℝ M, (∀ y, IsMarkovKernel (κ y)) →
      PositiveSourceDuhamelComparisonStatement h.normalized (fun y t => κ y t) →
      HasMinimalRescaledPoleKernels h.normalized (fun y t => κ y t) →
      BallVolumeRatioLimit g o 0 → RankOneFrameScalarLimits g f) : VolumeDichotomyConclusion g := by
  let W := B.toCanonicalLimitWitness
  obtain ⟨κ, markov, minimal, _, compare, e, finite⟩ :=
    W.exists_minimal_kernel_with_positive_source (euclideanIshiiSupersolution (E := E))
  let : ∀ x, IsMarkovKernel (κ x) := markov
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  have reg := W.uniform_regularity_of_closed_split_static κ minimal h17
  have exclude := zeroAVRCylinderExclusion_of_shrinker h.normalized h.dimension
  have moment : BamlerPastCurvatureMomentStatement E N :=
    bamlerPastCurvatureMoment_of_splitStatic_and_threeSplit h17 hthree
  have ball := W.liWangBallMoment_of_bamler_past_integral moment
  have lw := liWangMoment_of_ballMoment g f h.normalized h.dimension ball
  apply volumeDichotomy_of_dirichlet_and_signed_weight h ball κ e finite reg
  intro hz
  have ratios := decay κ markov compare minimal (hz o)
  have margin : SignedScalarSwitchingBand g f := fun {_} hε =>
    W.signed_cylinder_switch_margin_of_rank_one_scalar_limits h.dimension (hz o) κ compare h17
      exclude minimal ratios hε
  have exterior : SignedExteriorScalarEstimateStatement g f := by
    obtain ⟨p₁, hp₁, hfamily⟩ := original_signed_exterior_scalar_estimate_of_switching_band
      h.dimension (hz o) κ compare reg exclude W.exists_uniform_scalar_ball_noncollapse margin
      lw (ambientSolitonCurvatureEquation_of_normalizedGradientRicciSoliton h.normalized)
    refine ⟨p₁, hp₁, ?_⟩
    intro p hp hp' H hH
    obtain ⟨K, α, hK, hselect⟩ := hfamily p hp hp' H hH.smooth hH.positive hH.low
      hH.monotone_slope hH.tail_slope
    refine ⟨K, α, hK, hselect.frequently.mono ?_⟩
    intro P hs
    obtain ⟨J, A, hJ, hA, hAK, F₀, hdata⟩ := hs
    refine ⟨J, A, hJ, hA, hAK, (eventually_ge_atTop F₀).frequently.mono ?_⟩
    intro F hF
    obtain ⟨C, hC, bound⟩ := hdata F hF
    exact ⟨C, 4, hC, le_rfl, bound⟩
  have compactEstimate := classical_compact_signed_estimate_of_exterior_integral h W κ e
    finite reg (hz o) moment exterior
  have signedBand := classical_signed_band_of_compact_regularized_estimates h W κ e
    finite reg (hz o) moment compactEstimate
  obtain ⟨p₀, hp₀, hbase⟩ := W.scalar_base_estimate_of_rank_one_scalar_limits
    h.dimension (hz o) κ compare h17 minimal exclude ratios ball
  obtain ⟨p₁, hp₁, hc⟩ := signedBand
  let p := min p₀ p₁
  have hp : 0 < p := lt_min hp₀ hp₁
  obtain ⟨m, hm, hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center h.normalized h.dimension
    (hz o) κ compare reg exclude
  obtain ⟨φ, hφ, htail⟩ := exists_common_signed_band_multiplier hp.le
  obtain ⟨U, hU⟩ := hbase p hp (min_le_left _ _) φ hφ.smooth hφ.positive htail
  obtain ⟨ρ, C, T₀, V, hρ, hρ', hC, hT₀, hV, hsize, _, hband⟩ :=
    hc p hp (min_le_right _ _) φ hφ
  exact signedWeightStatement_of_scalar_base_and_signed_band h.normalized lw hm hfloor hU hV
    (mul_nonneg hC.le hρ.le) hsize hρ hρ' hT₀ hC.le hband

end RicciFlow.VolumeDichotomy
