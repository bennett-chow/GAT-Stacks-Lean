/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.NormalizedCoframeRealization
import RicciFlow.Geometry.Manifold.CoframeNilpotent

/-! # Nilpotence of an actual normalized weak coframe

Weak Maurer--Cartan coefficients are first realized in their actual smooth
atlas. The same original norm, bracket and quantitative metric bound enter
the complete-coframe nilpotence theorem. No Lie group or nilpotence hypothesis
is supplied by the caller.
-/

noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold ENNReal
namespace ContinuousLinearMap
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ P H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- A normalized compact weak Lie coframe with sufficiently small bracket
has a nilpotent actual coefficient Lie algebra. -/
theorem isNilpotent_of_small_normalized_weak_coframe
    (gOld : SmoothRiemannianMetric I M)
    (B : L →L[ℝ] L →L[ℝ] L)
    (hskew : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ∀ p, ContinuousOn
      (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
      (extChartAt I p).target)
    (hweak : ∀ p,
      let a := oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p
      ∀ u v, ∀ f : P → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ (extChartAt I p).target →
        (∫ y, (fderiv ℝ f y u) • a y v - (fderiv ℝ f y v) • a y u ∂μ) =
          ∫ y, f y • B (a y u) (a y v) ∂μ)
    (hmetric : ∀ x v, ‖omega x v‖ ^ 2 ≤ Real.exp 1 * gOld.inner x v v)
    (hdiam : ∀ x y, riemannianEDistOf gOld x y ≤ ENNReal.ofReal 1)
    (hsmall : ‖B‖ ≤ min (1 / 4096)
      (InnerProductSpace.operatorExpRadius (Module.finrank ℝ L) / 64)) (p₀ : M) :
    letI := B.lieRingOfSkewJacobi hskew hjac
    LieRing.IsNilpotent L := by
  let _ : CompleteSpace L := FiniteDimensional.complete ℝ L
  obtain ⟨f, hp, hreal⟩ := exists_normalized_smooth_complete_realization
    gOld B hskew hjac omega homega hweak hmetric hdiam
  let cover (x : M) : ∃ p, x ∈ (f p).source := ⟨x, hp x⟩
  let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph) cover
  obtain ⟨hsm, hrest⟩ := hreal
  let _ := hsm
  obtain ⟨omegaNew, hcoframe, -, hdist, -, -, hcomplete, -, g, theta,
    hsource, htheta, -, hinverse, hchart, hMC⟩ := hrest
  exact isNilpotent_of_small_complete_coframe B hskew hjac g
    (fun x => ⟨x, hsource x⟩) theta htheta omegaNew hcoframe hinverse hchart
    (fun _ y _ a b => hMC y a b) hcomplete hsmall hdist p₀

end ContinuousLinearMap
