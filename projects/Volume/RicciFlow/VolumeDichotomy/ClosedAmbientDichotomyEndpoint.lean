/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMomentEndpoint
import RicciFlow.VolumeDichotomy.SignedRegularizedFamily
import RicciFlow.VolumeDichotomy.SignedCompactOperatorTest

import RicciFlow.VolumeDichotomy.PengLuCompactnessTheorem
import RicciFlow.VolumeDichotomy.ClosedExteriorScalarEndpoint
import RicciFlow.VolumeDichotomy.SignedClassicalExteriorEstimate
import RicciFlow.VolumeDichotomy.SignedScalarCollarEstimate

/-! # The classical volume dichotomy with explicit closed-flow and shrinker inputs -/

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

/-- The closed-source volume dichotomy with every remaining external input explicit.
The signed curvature estimate is proved from the original geometric hypotheses. -/
theorem volumeDichotomy_of_closed_model_and_ambient_curvature
    (h : FourDimensionalShrinker g f) {o : M}
    (W : CandidateCanonicalLimitWitness (N := N) g f h.normalized o)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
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
    (hPDE : AmbientSolitonCurvatureEquation g f) : VolumeDichotomyConclusion g := by
  have hLu : PengLuConjugateKernelCompactness E M N :=
    pengLu_conjugate_kernel_compactness E M N
  apply volumeDichotomy_of_bamler_and_exterior_signed_estimate h W κ e hfinite hreg hLu hmin
    hline hcodim hsmooth hgeometry hcharts hCMZ hex hBamler
  intro hzero
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  have hcompare := positiveSourceComparison_of_dirichletDensityExhaustion h.normalized
    (fun x t => κ x t) e hfinite
  have hexclude := zeroAVRCylinderExclusion_of_shrinker h.normalized h.dimension
  have hLW := liWangMoment_of_ballMoment g f h.normalized h.dimension
    (W.liWangBallMoment_of_bamler_past_integral hBamler)
  obtain ⟨p₁,hp₁,hfamily⟩ := original_signed_exterior_scalar_estimate_of_zero_avr W
    h.dimension hzero κ hcompare hreg hexclude W.exists_uniform_scalar_ball_noncollapse hLu hmin
    hline hcodim hsmooth hgeometry hcharts hCMZ carrilloNiFourDimensional hex cohnVossenSurface
    hLW hPDE
  refine ⟨p₁,hp₁,?_⟩
  intro p hp hp' H hH
  obtain ⟨K,α,hK,hselect⟩ := hfamily p hp hp' H hH.smooth hH.positive hH.low
    hH.monotone_slope hH.tail_slope
  refine ⟨K,α,hK,hselect.frequently.mono ?_⟩
  intro P hs
  obtain ⟨J,A,hJ,hA,hAK,F₀,hdata⟩ := hs
  refine ⟨J,A,hJ,hA,hAK,(eventually_ge_atTop F₀).frequently.mono ?_⟩
  intro F hF
  obtain ⟨C,hC,hbound⟩ := hdata F hF
  exact ⟨C,4,hC,le_rfl,hbound⟩

end RicciFlow.VolumeDichotomy
