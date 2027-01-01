/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMomentEndpoint
import RicciFlow.VolumeDichotomy.SignedRegularizedFamily
import RicciFlow.VolumeDichotomy.SignedCompactOperatorTest

import RicciFlow.VolumeDichotomy.ClosedCompactCorrectionEndpoint
import RicciFlow.VolumeDichotomy.SignedScalarCollarEstimate

/-! # The classical dichotomy from the exterior scalar pairing -/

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

/-- The remaining scalar-band estimate is the upper bound for the true exterior
joined density alone. All inner potential terms have already been paid. -/
def SignedExteriorScalarEstimateStatement (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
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
          let η := signedPotentialCutoff f (F+1)
          ∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
            let ψ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
              gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
            (∫ x in band, η x*scalarCollarExteriorDensity g f h J P A α ρ δ ε T x*ψ x ∂μ) ≤
              C + C * (∫ x in band, ((1+f x)^(-(1/2:ℝ)) + T⁻¹)*a x ∂μ) + R*ε

variable [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The exterior scalar estimate supplies the original compact §4 input, with
the same selected profile and the same potential cutoff in the global correction.
The cutoff and regularization errors preserve the order of the temperature choices. -/
theorem classical_compact_signed_estimate_of_exterior_integral
    (h : FourDimensionalShrinker g f) {o : M}
    (W : CandidateCanonicalLimitWitness (N := N) g f h.normalized o)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
    (hzero : BallVolumeRatioLimit g o 0) (hBamler : BamlerPastCurvatureMomentStatement E N)
    (hext : SignedExteriorScalarEstimateStatement g f) : SignedCompactCorrectionStatement g f := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  have hcompare := positiveSourceComparison_of_dirichletDensityExhaustion h.normalized
    (fun x t => κ x t) e hfinite
  have hexclude := zeroAVRCylinderExclusion_of_shrinker h.normalized h.dimension
  have hLW := liWangMoment_of_ballMoment g f h.normalized h.dimension
    (W.liWangBallMoment_of_bamler_past_integral hBamler)
  obtain ⟨p₁,hp₁,hdata⟩ := hext
  refine ⟨p₁,hp₁,?_⟩
  intro p hp hpp H hH
  obtain ⟨K,α,hK,hP⟩ := hdata p hp hpp H hH
  have hc := original_signed_compact_estimate_of_exterior_scalar_pairing h.normalized h.dimension
    hzero hLW κ hcompare hreg hexclude W.exists_uniform_scalar_ball_noncollapse hK α hp.le
    hH.smooth hH.positive hH.tail_slope
  refine ⟨K,α,hK,(hP.and_eventually hc).mono ?_⟩
  intro P hBoth
  obtain ⟨J,A,hJ,hA,hAK,hF⟩ := hBoth.1
  obtain ⟨F₀,hreduce⟩ := hBoth.2
  refine ⟨J,A,hJ,hA,hAK,(hF.and_eventually (eventually_ge_atTop F₀)).mono ?_⟩
  intro F hfar
  obtain ⟨C,T₀,hC,hT₀,hbound⟩ := hfar.1
  obtain ⟨L,hL,hcompact⟩ := hreduce F hfar.2 J hJ A hA hAK C hC.le
  refine ⟨L+1,T₀,by positivity,hT₀,?_⟩
  intro T hT
  obtain ⟨R,hR⟩ := hbound T hT
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let G := gaussianWeight (f : M → ℝ) T
  let band := {x | metricScalarAt g x ≤ 4}
  let err := ∫ x in band, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*G x ∂μ
  have he : 0 ≤ err := by
    apply integral_nonneg
    intro x
    have hf := normalizedGradientRicciSoliton_potential_nonneg h.normalized x
    exact mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (inv_nonneg.mpr
      (by linarith only [hT,hT₀]))) (Real.exp_pos _).le
  have hstep := hcompact T (hT₀.trans hT) err R he hR
  refine ⟨R+1,?_⟩
  intro _ _ _ _ ε hε
  filter_upwards [hstep ε hε] with l hl
  exact hl.trans (by change L+L*err+(R+1)*ε ≤ L+1+(L+1)*err+(R+1)*ε; linarith only [he])

/-- The volume dichotomy with the explicit exterior curvature-density bound as
the signed input. All independent closed-kernel assumptions remain visible. -/
theorem volumeDichotomy_of_bamler_and_exterior_signed_estimate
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
    (hsigned : BallVolumeRatioLimit g o 0 → SignedExteriorScalarEstimateStatement g f) :
    VolumeDichotomyConclusion g := by
  apply volumeDichotomy_of_bamler_and_compact_signed_estimates h W κ e hfinite hreg hLu hmin
    hline hcodim hsmooth hgeometry hcharts hCMZ hex hBamler
  intro hzero
  exact classical_compact_signed_estimate_of_exterior_integral h W κ e hfinite hreg hzero
    hBamler (hsigned hzero)

end RicciFlow.VolumeDichotomy
