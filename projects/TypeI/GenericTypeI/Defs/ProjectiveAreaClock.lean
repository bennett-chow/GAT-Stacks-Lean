module

public import GenericTypeI.Defs.Marking
public import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
public import DifferentialGeometry.Analysis.TimeInterval.Defs
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

/-!
# The projective-plane area clock of the small-plane paragraph

This file supplies the concrete area functional and the lifespan estimate used as hypothesis
(R2) of `paper/generic-type-i.tex`, lines 22567--22584 and 14916--14984.  A central projective
plane is an embedded closed surface `P -> M`; its area is the Riemannian area of the induced
metric.  The area clock is the implication
`T - t <= A(t) / (4 pi - C / log (1/A(t)))` for small positive `A(t)`.

The definitions are copied from the Appendix C statement layer (`appSurfaceArea`) so that the
Section 16 statement layer does not have to import the later appendix file.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff

namespace GenericTypeI

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- A central projective plane in `M`, with a chosen generator of its fundamental group.  This is
the same geometric object as the Appendix C `CentralProjectivePlane`, repeated here to keep the
Section 16 dependency direction. -/
structure Sec16CentralProjectivePlane where
  P : Type
  topP : TopologicalSpace P
  chartP : ChartedSpace (EuclideanSpace ℝ (Fin 2)) P
  smoothP : IsManifold (𝓡 2) ∞ P
  smoothP1 : IsManifold (𝓡 2) 1 P
  compactP : CompactSpace P
  t2P : T2Space P
  connectedP : ConnectedSpace P
  iota : P → M
  continuous_iota : Continuous iota
  locDiff : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ iota
  injective : Function.Injective iota
  p₀ : P
  loop : FundamentalGroup P p₀

/-- The metric induced on an embedded projective plane. -/
noncomputable def sec16InducedSurfaceMetric
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P]
    [IsManifold (𝓡 2) ∞ P] [T2Space P]
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (ι : P → M) (h : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ι)
    (hi : Function.Injective ι) : SmoothRiemannianMetric (𝓡 2) P :=
  DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph g ι h hi

/-- The area of the embedded projective plane. -/
noncomputable def sec16SurfaceArea
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P]
    [IsManifold (𝓡 2) ∞ P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (ι : P → M)
    (h : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ι)
    (hi : Function.Injective ι) : ℝ :=
  (riemannianVolumeMeasure (I := 𝓡 2) (M := P)
    (sec16InducedSurfaceMetric g ι h hi)) Set.univ |>.toReal

/-- The area of a `Sec16CentralProjectivePlane` in the metric `g`. -/
noncomputable def sec16CentralPlaneArea
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (C : Sec16CentralProjectivePlane (M := M)) : ℝ := by
  letI := C.topP
  letI := C.chartP
  letI := C.smoothP
  letI := C.smoothP1
  letI := C.compactP
  letI := C.t2P
  letI := C.connectedP
  letI : MeasurableSpace C.P := borel C.P
  letI : BorelSpace C.P := ⟨rfl⟩
  exact sec16SurfaceArea (P := C.P) g C.iota C.locDiff C.injective

/-- The infimum `A(t)` of the areas of embedded projective planes in the metric `g`, the
quantity of the small-plane paragraph (`paper/generic-type-i.tex`, lines 14920--14933). -/
noncomputable def sec16ProjectiveAreaInf
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : ℝ :=
  sInf {A : ℝ | ∃ C : Sec16CentralProjectivePlane (M := M),
    A = sec16CentralPlaneArea g C}

/-- The projective-area-clock lifespan estimate of the small-plane paragraph
(`paper/generic-type-i.tex`, lines 14916--14984): there are `a_* > 0` and `C > 0` such that
whenever `0 < A(t) < a_*`, the remaining time is at most
`A(t) / (4 pi - C / log (1/A(t)))`, where `A(t)` is the infimum of the areas of embedded
projective planes. -/
def Sec16ProjectiveAreaClock {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)) : Prop :=
  (∃ _C : Sec16CentralProjectivePlane (M := M), True) ∧
    ∃ aStar Cc : ℝ, 0 < aStar ∧ 0 < Cc ∧
    ∀ t ∈ Set.Ico (0 : ℝ) T,
      let A : ℝ := sec16ProjectiveAreaInf (S.base.metric t)
      0 < A → A < aStar →
        T - t ≤ A / (4 * Real.pi - Cc / Real.log (1 / A))

end GenericTypeI
