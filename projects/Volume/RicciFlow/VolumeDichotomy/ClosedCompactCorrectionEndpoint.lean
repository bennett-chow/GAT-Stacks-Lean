/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMomentEndpoint
import RicciFlow.VolumeDichotomy.SignedRegularizedFamily
import RicciFlow.VolumeDichotomy.SignedCompactOperatorTest

/-! # The classical dichotomy from compact positive-regularization estimates -/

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

/-- The outstanding compact §4 inequality for the explicit smooth weights. The
outer test radius may depend on the positive regularizer and on temperature.
The same joining scale, profile, coefficient and potential cutoff work for every
large temperature. The size, support, spatial regularity and both passages to a
limit are obtained separately from the model. -/
def SignedCompactCorrectionStatement (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ p : ℝ, 0 < p → p ≤ p₁ → ∀ h : ℝ → ℝ, SignedBandMultiplier p h →
    ∃ K α : ℝ, 0 ≤ K ∧ ∃ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ (J : ℝ → ℝ) (A : ℝ), SignedJoiningProfile ρ J ∧ 0 ≤ A ∧ A ≤ K*P ∧
        ∃ᶠ F : ℝ in atTop, ∃ C T₀ : ℝ, 0 < C ∧ 4 ≤ T₀ ∧ ∀ T ≥ T₀, ∃ R : ℝ,
          let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
          let band := {x | metricScalarAt g x ≤ 4}
          let a := gaussianWeight (f : M → ℝ) T
          let V := signedGlobalCorrection g f h J P A α ρ δ F
          ∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
            let ψ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
              gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
            (∫ x, ((1-metricScalarAt g x)*V ε x - signedScalarDriftAt g f (V ε) x)*ψ x ∂μ) +
              (1-ρ) * (∫ x in band, scalarWeightDensity g f h T x * a x ∂μ) ≤
              C + C * (∫ x in band, ((1+f x)^(-(1/2:ℝ)) + T⁻¹)*a x ∂μ) + R*ε

variable [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On a zero-AVR classical model the compact estimate supplies all the assertions
of the signed-band lemma for one actual correction. -/
theorem classical_signed_band_of_compact_regularized_estimates
    (h : FourDimensionalShrinker g f) {o : M}
    (W : CandidateCanonicalLimitWitness (N := N) g f h.normalized o)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
    (hzero : BallVolumeRatioLimit g o 0) (hBamler : BamlerPastCurvatureMomentStatement E N)
    (hcompact : SignedCompactCorrectionStatement g f) : SignedBandCorrectionStatement g f := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  have hcompare := positiveSourceComparison_of_dirichletDensityExhaustion h.normalized
    (fun x t => κ x t) e hfinite
  have hexclude := zeroAVRCylinderExclusion_of_shrinker h.normalized h.dimension
  have hLW := liWangMoment_of_ballMoment g f h.normalized h.dimension
    (W.liWangBallMoment_of_bamler_past_integral hBamler)
  obtain ⟨p₁,hp₁,hcp⟩ := hcompact
  refine ⟨p₁,hp₁,?_⟩
  intro p hp hpp H hH
  obtain ⟨K,α,hK,harb⟩ := hcp p hp hpp H hH
  obtain ⟨C₀,hC₀,hprof⟩ := original_signed_regularized_family_for_every_ramp h.normalized
    h.dimension hzero hLW κ hcompare hreg hexclude W.exists_uniform_scalar_ball_noncollapse
    hK α hH.smooth (fun s => (hH.positive s).le)
  obtain ⟨P,hremote,hprof',hP⟩ := (harb.and_eventually (hprof.and
    (eventually_gt_atTop (4:ℝ)))).exists
  let ρ := 1/Real.sqrt P
  let δ := 1/(Real.sqrt P)^3
  have hsqrt : 2 < Real.sqrt P := (Real.lt_sqrt (by norm_num)).2 (by linarith only [hP])
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ₀ : ρ < 1/2 := (div_lt_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
  obtain ⟨J,A,hJ,hA,hAK,hfar⟩ := hremote
  obtain ⟨F₀,hremain⟩ := hprof'
  obtain ⟨F,hfar',hF⟩ := (hfar.and_eventually (eventually_ge_atTop F₀)).exists
  obtain ⟨C,T₀,hC,hT₀,hcomp⟩ := hfar'
  let V := signedGlobalCorrection g f H J P A α ρ δ F
  obtain ⟨hLip,hsm,hsize,hsupp,hlim⟩ := hremain F hF J hJ A hA hAK
  let D := max C C₀
  have hD₁ : C ≤ D := le_max_left _ _
  have hD₂ : C₀ ≤ D := le_max_right _ _
  refine ⟨ρ,D,T₀,V 0,hρ,hρ₀,hC.trans_le hD₁,hT₀,hLip,?_,hsupp,?_⟩
  · intro x
    have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
    have hs := hsize 0 ⟨le_rfl,hδ⟩ x
    exact ⟨hs.1,hs.2.trans (mul_le_mul_of_nonneg_right hD₂ hρ.le)⟩
  intro T hT μ band a
  let B := (1-ρ)*(∫ x in band, scalarWeightDensity g f H T x * a x ∂μ)
  let L := ∫ x in band, ((1+f x)^(-(1/2:ℝ)) + T⁻¹)*a x ∂μ
  have hT1 : 1 ≤ T := by linarith only [hT,hT₀]
  have hL : 0 ≤ L := by
    apply integral_nonneg
    intro x
    have hf := normalizedGradientRicciSoliton_potential_nonneg h.normalized x
    exact mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (inv_nonneg.mpr
      (by linarith only [hT1]))) (Real.exp_pos _).le
  obtain ⟨R,hR⟩ := hcomp T hT
  have hpair := hlim T hT1 (C+C*L-B) R (fun ε hε => (hR ε hε).mono fun l hl => by
    rw [signed_compact_radial_operator_identity h.normalized h.dimension (V ε) (hsm ε hε) T l]
    dsimp only at hl
    change _ + B ≤ C+C*L+R*ε at hl
    linarith only [hl])
  change transposePairing μ (f : M → ℝ) (metricScalarAt g) (V 0) T + B ≤ D+D*L
  linarith only [hpair,hD₁,mul_le_mul_of_nonneg_right hD₁ hL]

/-- The classical volume dichotomy with compact testing at positive regularization
as its remaining signed-curvature input. -/
theorem volumeDichotomy_of_bamler_and_compact_signed_estimates
    (h : FourDimensionalShrinker g f) {o : M}
    (W : CandidateCanonicalLimitWitness (N := N) g f h.normalized o)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels h.normalized (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hBamler : BamlerPastCurvatureMomentStatement E N)
    (hsigned : BallVolumeRatioLimit g o 0 → SignedCompactCorrectionStatement g f) :
    VolumeDichotomyConclusion g := by
  apply volumeDichotomy_of_bamler_past_integral_and_signed_band h W κ e hfinite hreg hLu hmin
    hline hcodim hsmooth hgeometry hcharts hCMZ hex hBamler
  intro hzero
  exact classical_signed_band_of_compact_regularized_estimates h W κ e hfinite hreg hzero
    hBamler (hsigned hzero)

end RicciFlow.VolumeDichotomy
