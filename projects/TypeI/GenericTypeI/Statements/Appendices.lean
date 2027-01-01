module

public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.BlowUp
public import DGExt.Analysis.Gaussian.Hermite
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field
public import DGExt.Geometry.Metric.SpaceOfMetrics.Baire
public import GenericTypeI.Defs.TerminalKernels
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.MaximalTime
public import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.Pointwise
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric
public import DifferentialGeometry.Geometry.Metric.Cylinder
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotients
public import DifferentialGeometry.Topology.Morse.Defs
public import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import DifferentialGeometry.Geometry.Metric.ProjectiveSpace
public import DifferentialGeometry.Topology.Covering.DeckGroup
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Statement layer for Appendices A--E

This file formalizes the `Prop`-valued target statements of all thirteen results of
Appendices A--E of `paper/generic-type-i.tex` (lines 27115--29724), together with the
open uniform-rate assertion at the hypertarget `unmarked-rate` (line 28809).
None of the statements is proved here; the file is a faithful statement layer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Analysis.Gaussian
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.Cylinder
open scoped Topology ENNReal Manifold ContDiff

universe u

section Common

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- The pointwise scalar curvature `R(g)(x)` of a smooth Riemannian metric. -/
noncomputable def scalarCurvatureAt (g : SmoothRiemannianMetric
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) : ℝ :=
  DifferentialGeometry.Geometry.Curvature.metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g x

/-- The maximum `max_M R(g)` of scalar curvature on a compact manifold. -/
noncomputable def scalarMax (g : SmoothRiemannianMetric
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : ℝ :=
  sSup (Set.range (scalarCurvatureAt (M := M) g))

end Common

/-! ## Appendix A: the reciprocal running maximum of scalar curvature -/

section AppendixA

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth family of Riemannian metrics on `M`, parametrized by `P`: all metric coefficients
are smooth in the parameter (`paper/generic-type-i.tex`, lines 27119--27121). -/
def SmoothMetricFamily (g : P → SmoothRiemannianMetric
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : Prop :=
  ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
    ContDiff ℝ ∞ (fun p => (g p).inner x v w)

/-- The running maximum `H(p,t) = max_{0 ≤ u ≤ t} max_M R(g_p(u))` of scalar curvature along
the maximal flow of `g p` (`paper/generic-type-i.tex`, line 27123). -/
noncomputable def runningScalarMax
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (t : ℝ) : ℝ :=
  sSup ((fun u => scalarMax (M := M) (maximalFlowMetric (g p) u)) '' Set.Icc 0 t)

/-- The shifted reciprocal `d(p,t) = (ρ + H(p,t))⁻¹` of the running scalar-curvature maximum
(`paper/generic-type-i.tex`, line 27124). -/
noncomputable def recordD
    (ρ : ℝ) (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (p : P) (t : ℝ) : ℝ :=
  (ρ + runningScalarMax (M := M) g p t)⁻¹

/-- The extension of `d(p,·)` by zero at and after the first singular time
(`paper/generic-type-i.tex`, line 27126). -/
noncomputable def recordDExt
    (ρ : ℝ) (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (p : P) (t : ℝ) : ℝ :=
  if ENNReal.ofReal t < maximalTime (g p) then recordD (M := M) ρ g p t else 0

/-- The conclusion of `prop:record-lipschitz` (`paper/generic-type-i.tex`, lines 27129--27135):
for every finite `N`, `d` is Lipschitz on `K × [0,N]`, and at every finite first singular time
`T = T(g_p)` the flow is Type II exactly when `liminf_{t ↑ T} d(p,t)/(T-t) = 0`.

The liminf is written in the equivalent sequential form: for every `ε > 0` and every left
neighbourhood `(T-δ,T)` of `T`, some `t` in that interval has `d(p,t)/(T-t) < ε`. -/
def PropRecordLipschitzStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (ρ : ℝ)
    (K : Set P),
    IsCompact K →
    0 < ρ →
    (∀ p ∈ K, ∀ x : M, 0 < ρ + scalarCurvatureAt (M := M) (g p) x) →
    SmoothMetricFamily (M := M) g →
    (∀ N : ℝ, 0 ≤ N →
      ∃ L : ℝ, 0 ≤ L ∧
        ∀ p ∈ K, ∀ q ∈ K, ∀ s ∈ Set.Icc 0 N, ∀ t ∈ Set.Icc 0 N,
          |recordDExt (M := M) ρ g p s - recordDExt (M := M) ρ g q t| ≤
            L * (‖p - q‖ + |s - t|)) ∧
      ∀ p ∈ K, maximalTime (g p) < ⊤ →
        let T := (maximalTime (g p)).toReal
        (HasTypeIISingularity (g p) ↔
          ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < T →
            ∃ t ∈ Set.Ioo (T - δ) T,
              recordDExt (M := M) ρ g p t / (T - t) < ε)

end AppendixA

/-! ## Appendix B: generic critical points of scalar curvature -/

section AppendixB

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

open DifferentialGeometry.Topology.Morse

/-- `R(g(t))` is a Morse function: every critical point is nondegenerate
(`paper/generic-type-i.tex`, line 27236). -/
def IsMorseScalarAt (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (t : ℝ) : Prop :=
  ∀ x : M,
    IsCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) y) x →
    IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) y) x

/-- A degenerate critical point of `R(g(t))` (`paper/generic-type-i.tex`, line 27236). -/
def IsDegenerateScalarCriticalPointAt
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) (t : ℝ) : Prop :=
  IsCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) y) x ∧
    ¬ IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) y) x

/-- A set of real times is locally finite (`paper/generic-type-i.tex`, line 27237: "except for a
locally finite set of times"). -/
def LocallyFiniteTimeSet (E : Set ℝ) : Prop :=
  ∀ t : ℝ, ∃ U : Set ℝ, U ∈ 𝓝 t ∧ (E ∩ U).Finite

/-- The set of times at which `R(g(t))` has at least one degenerate critical point. -/
def degenerateScalarTimes
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : Set ℝ :=
  {t | ∃ x : M, IsDegenerateScalarCriticalPointAt (M := M) g0 x t}

/-- The spacetime set of degenerate critical points of `R` over the time interval `[a,b]`. -/
def degenerateScalarSpacetime
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (a b : ℝ) : Set (M × ℝ) :=
  {p | p.2 ∈ Set.Icc a b ∧ IsDegenerateScalarCriticalPointAt (M := M) g0 p.1 p.2}

/-- `U` contains exactly `n` critical points of `R(g(t))` (used to express that a degenerate
critical point is a birth or death of a pair of critical points,
`paper/generic-type-i.tex`, lines 27238--27239 and 27311--27320). -/
def CriticalPointCountNear
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (U : Set M) (t : ℝ) (n : ℕ) : Prop :=
  ∃ xs : Fin n → M,
    (∀ i, xs i ∈ U ∧
      (n = 2 → IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) y) (xs i)) ∧
      IsCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) y) (xs i)) ∧
    (∀ i j, xs i = xs j → i = j) ∧
    ∀ y ∈ U, IsCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun z => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) z) y →
      ∃ i, y = xs i

/-- A degenerate critical point is a birth or a death of a pair of critical points: nearby in
space and on one side of the time there are exactly two nondegenerate critical points, and on
the other side none (`paper/generic-type-i.tex`, lines 27238--27239 and 27311--27320). -/
def IsBirthOrDeathAt
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) (t : ℝ) : Prop :=
  IsDegenerateScalarCriticalPointAt (M := M) g0 x t ∧
    ∃ U : Set M, U ∈ 𝓝 x ∧ ∃ ε : ℝ, 0 < ε ∧
      ((∀ s ∈ Set.Ioo (t - ε) t, CriticalPointCountNear (M := M) g0 U s 2) ∧
        (∀ s ∈ Set.Ioo t (t + ε), CriticalPointCountNear (M := M) g0 U s 0)) ∨
      ((∀ s ∈ Set.Ioo (t - ε) t, CriticalPointCountNear (M := M) g0 U s 0) ∧
        (∀ s ∈ Set.Ioo t (t + ε), CriticalPointCountNear (M := M) g0 U s 2))

/-- Theorem `thm:regular-morse` (`paper/generic-type-i.tex`, lines 27235--27239).

For every countable `D ⊂ (0,∞)`, a residual set of smooth initial metrics has the following
properties on the maximal flow: `R(g(t))` is Morse at every `t ∈ D`, and at every other regular
time outside a locally finite exceptional set. On every compact regular time interval there are
only finitely many degenerate critical points in spacetime, and each of them is a birth or death
of a pair of critical points. -/
def ThmRegularMorseStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (D : Set ℝ), D.Countable →
    ∀ᶠ g in residual (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
      ∃ E : Set ℝ, LocallyFiniteTimeSet E ∧
        (∀ t : ℝ, ENNReal.ofReal t < maximalTime g.toMetric →
          t ∈ Set.Ioo (0 : ℝ) (maximalTime g.toMetric).toReal → t ∉ E →
          IsMorseScalarAt (M := M) g.toMetric t) ∧
        (∀ t ∈ D, 0 < t → ENNReal.ofReal t < maximalTime g.toMetric →
          IsMorseScalarAt (M := M) g.toMetric t) ∧
        (∀ a b : ℝ, 0 < a → a < b → ENNReal.ofReal b < maximalTime g.toMetric →
          (degenerateScalarSpacetime (M := M) g.toMetric a b).Finite) ∧
        (∀ a b : ℝ, 0 < a → a < b → ENNReal.ofReal b < maximalTime g.toMetric →
          ∀ p ∈ degenerateScalarSpacetime (M := M) g.toMetric a b,
            IsBirthOrDeathAt (M := M) g.toMetric p.1 p.2)

end AppendixB

/-! ## Appendix C: area evolution on constant-mean-curvature necks -/

section AppendixC

abbrev SurfModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

abbrev AmbModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
  [CompactSpace S] [T2Space S] [ConnectedSpace S]

local instance appLocalInst1 : MeasurableSpace S := borel S
local instance appLocalInst2 : BorelSpace S := ⟨rfl⟩

/-- The metric induced on an embedded surface by the ambient metric. -/
noncomputable def inducedSurfaceMetric (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι) :
    SmoothRiemannianMetric SurfModel S :=
  DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph g ι h hi

/-- The Riemannian volume measure of the induced metric on the surface. -/
noncomputable def surfaceVolume (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι) :
    Measure S :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
    (I := SurfModel) (M := S) (inducedSurfaceMetric (M := M) g ι h hi)

/-- The area `A = |Σ|` of a closed embedded surface. -/
noncomputable def appSurfaceArea (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι) : ℝ :=
  (surfaceVolume (M := M) g ι h hi) Set.univ |>.toReal

/-- The coordinate basis vector `∂/∂y^i` at `x` in the centred chart of the surface. -/
noncomputable def surfBasis (x : S) (i : Fin 2) : TangentSpace SurfModel x :=
  (tangentSpaceModelContinuousLinearEquiv (I := SurfModel) x).symm (EuclideanSpace.single i 1)

/-- A Gram matrix entry of the induced metric in the centred chart. -/
noncomputable def surfGram (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (x : S) (i j : Fin 2) : ℝ :=
  (inducedSurfaceMetric (M := M) g ι h hi).inner x (surfBasis x i) (surfBasis x j)

/-- The determinant of the `2 × 2` Gram matrix in the centred chart. -/
noncomputable def surfGramDet (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (x : S) : ℝ :=
  surfGram (M := M) g ι h hi x 0 0 * surfGram (M := M) g ι h hi x 1 1 -
    surfGram (M := M) g ι h hi x 0 1 * surfGram (M := M) g ι h hi x 1 0

/-- The inverse Gram matrix entry in the centred chart (the cofactor divided by the
determinant). -/
noncomputable def surfInvGram (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (x : S) (i j : Fin 2) : ℝ :=
  (if i = j then
      (if i = (0 : Fin 2) then surfGram (M := M) g ι h hi x 1 1
       else surfGram (M := M) g ι h hi x 0 0)
    else - surfGram (M := M) g ι h hi x i j) /
    surfGramDet (M := M) g ι h hi x

/-- The ambient second fundamental form `II` of an embedded surface. -/
noncomputable def surfSecondFundamental (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (x : S) : TangentSpace SurfModel x →L[ℝ] TangentSpace SurfModel x →L[ℝ]
      TangentSpace AmbModel (ι x) :=
  DifferentialGeometry.Geometry.secondFundamentalFormAmbientAt
    (inducedSurfaceMetric (M := M) g ι h hi) g ι x

/-- The mean curvature `H = div_Σ ν` of an embedded surface with a chosen unit normal `ν`,
computed as the trace of the second fundamental form with respect to the induced metric
(`paper/generic-type-i.tex`, lines 27352--27353). -/
noncomputable def meanCurvatureAt (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (ν : (x : S) → TangentSpace AmbModel (ι x)) (x : S) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    surfInvGram (M := M) g ι h hi x i j *
      g.inner (ι x) (surfSecondFundamental (M := M) g ι h hi x
        (surfBasis x i) (surfBasis x j)) (ν x)

/-- The squared norm `|II|²` of the second fundamental form. -/
noncomputable def secondFundamentalNormSq (g : SmoothRiemannianMetric AmbModel M)
    (ι : S → M) (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι)
    (hi : Function.Injective ι) (x : S) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
    surfInvGram (M := M) g ι h hi x i k * surfInvGram (M := M) g ι h hi x j l *
      g.inner (ι x) (surfSecondFundamental (M := M) g ι h hi x
        (surfBasis x i) (surfBasis x j))
        (surfSecondFundamental (M := M) g ι h hi x (surfBasis x k) (surfBasis x l))

/-- The normal Ricci curvature `Ric(ν,ν)`. -/
noncomputable def normalRicci (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (ν : (x : S) → TangentSpace AmbModel (ι x)) (x : S) : ℝ :=
  metricRicciAt g (ι x) ![ν x, ν x]

/-- The curvature term `Q = |II|² + Ric(ν,ν)` of the Jacobi operator
(`paper/generic-type-i.tex`, line 27420). -/
noncomputable def jacobiQ (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (ν : (x : S) → TangentSpace AmbModel (ι x)) (x : S) : ℝ :=
  secondFundamentalNormSq (M := M) g ι h hi x + normalRicci (M := M) g ι ν x

/-- The Jacobi operator `L f = -Δ_Σ f - Q f` on normal sections of a two-sided surface
(`paper/generic-type-i.tex`, lines 27417--27420). -/
noncomputable def jacobiOperator (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (ν : (x : S) → TangentSpace AmbModel (ι x)) (f : S → ℝ) (x : S) : ℝ :=
  - laplacian (I := SurfModel)
      (DifferentialGeometry.Geometry.Curvature.metricCov (I := SurfModel)
        (inducedSurfaceMetric (M := M) g ι h hi))
      (inducedSurfaceMetric (M := M) g ι h hi) f x -
    jacobiQ (M := M) g ι h hi ν x * f x

/-- A closed embedded connected surface with a chosen unit normal is minimal and the Jacobi
operator on normal sections has trivial kernel: "closed embedded connected nondegenerate minimal
surface" (`paper/generic-type-i.tex`, lines 27506--27508). -/
def IsNondegenerateMinimalSurface (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (ν : (x : S) → TangentSpace AmbModel (ι x)) : Prop :=
  (∀ x, g.inner (ι x) (ν x) (ν x) = 1) ∧
  (∀ (x : S) (v : TangentSpace SurfModel x),
    g.inner (ι x) (ν x) (mfderiv SurfModel AmbModel ι x v) = 0) ∧
  (∀ x, meanCurvatureAt (M := M) g ι h hi ν x = 0) ∧
  (∀ f : C^∞⟮SurfModel, S; ℝ⟯,
    (∀ x, jacobiOperator (M := M) g ι h hi ν (fun y => f y) x = 0) → ∀ x, f x = 0)

/-- The squared norm `|∇_Σ log φ|²` of the tangential gradient of `log φ`, computed with the
induced metric (`paper/generic-type-i.tex`, line 27380). -/
noncomputable def leafGradientLogSq (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (φ : S → ℝ) (x : S) : ℝ :=
  let gS := inducedSurfaceMetric (M := M) g ι h hi
  let f : S → ℝ := fun y => Real.log (φ y)
  gS.inner x (gradFun (I := SurfModel) gS f x) (gradFun (I := SurfModel) gS f x)

/-- The average `⟨f⟩ = A⁻¹ ∫_Σ f dA` over a leaf (`paper/generic-type-i.tex`, line 27371). -/
noncomputable def leafAverage (g : SmoothRiemannianMetric AmbModel M) (ι : S → M)
    (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι) (hi : Function.Injective ι)
    (f : S → ℝ) : ℝ :=
  (∫ x, f x ∂(surfaceVolume (M := M) g ι h hi)) /
    appSurfaceArea (M := M) g ι h hi

/-- A smooth family of embedded closed two-sided surfaces `Σ_{r,t}` with a chosen unit normal
and constant mean curvature on each leaf (`paper/generic-type-i.tex`, lines 27350--27355). -/
structure CmcNeckFamily where
  /-- The finite singular time of the ambient flow. -/
  T : ℝ
  /-- Positivity of the singular time. -/
  hT : 0 < T
  /-- The ambient metric at time `t`. -/
  g : ℝ → SmoothRiemannianMetric AmbModel M
  /-- `T` is the finite first singular time. -/
  maximalTime_eq : maximalTime (g 0) = ENNReal.ofReal T
  /-- `g` is the metric family of a smooth Ricci flow on `[0,T)`. -/
  isRicciFlow : ∃ Sf : SolutionOn (I := AmbModel) (M := M)
      (RealTimeInterval.closedOpen 0 T hT),
    IsSolutionOn (I := AmbModel) (M := M) Sf ∧
      ∀ t ∈ Set.Ico 0 T, Sf.base.metric t = g t
  /-- Smooth dependence of the metric coefficients on time. -/
  smoothMetric : ∀ (x : M) (v w : TangentSpace AmbModel x),
    ContDiffOn ℝ ∞ (fun t => (g t).inner x v w) (Set.Ioo 0 T)
  /-- The embedding of the leaf with label `r` at time `t`. -/
  ι : ℝ → ℝ → S → M
  /-- Each leaf embedding is smooth. -/
  smoothLeaf : ∀ r t, ContMDiff SurfModel AmbModel ∞ (ι r t)
  /-- Joint smoothness of the leaf family in the label and the time. -/
  smoothLeafParam : ∀ x : S,
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) AmbModel ∞ (fun q : ℝ × ℝ => ι q.1 q.2 x)
  /-- The leaves foliate a tube: `(r,x) ↦ Σ_{r,t}(x)` is a local diffeomorphism at each
  regular time. -/
  foliationLocDiff : ∀ t ∈ Set.Ico 0 T,
    IsLocalDiffeomorph ((𝓘(ℝ, ℝ)).prod SurfModel) AmbModel ∞
      (fun q : ℝ × S => ι q.1 t q.2)
  /-- The leaf labels and leaf points parametrize the tube injectively. -/
  foliationInject : ∀ t ∈ Set.Ico 0 T,
    Function.Injective (fun q : ℝ × S => ι q.1 t q.2)
  /-- The unit normal to the leaf. -/
  ν : (r t : ℝ) → (x : S) → TangentSpace AmbModel (ι r t x)
  /-- The embedding is a local diffeomorphism. -/
  locDiff : ∀ r t, IsLocalDiffeomorph SurfModel AmbModel ∞ (ι r t)
  /-- The embedding is injective. -/
  injective : ∀ r t, Function.Injective (ι r t)
  /-- The normal is unit. -/
  normal_unit : ∀ r t x, (g t).inner (ι r t x) (ν r t x) (ν r t x) = 1
  /-- The normal is orthogonal to the leaf. -/
  normal_orth : ∀ r t x (v : TangentSpace SurfModel x),
    (g t).inner (ι r t x) (ν r t x)
      (mfderiv SurfModel AmbModel (ι r t) x v) = 0
  /-- The mean curvature is constant on each leaf. -/
  isCmc : ∀ r t x y,
    meanCurvatureAt (M := M) (g t) (ι r t) (locDiff r t) (injective r t) (ν r t) x =
      meanCurvatureAt (M := M) (g t) (ι r t) (locDiff r t) (injective r t) (ν r t) y
  /-- A base point of the leaf. -/
  base : S

/-- The leaf area `A(r,t)`. -/
noncomputable def cmcArea (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ) : ℝ :=
  appSurfaceArea (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)

/-- The leaf mean curvature `H(r,t)` (`paper/generic-type-i.tex`, line 27372). -/
noncomputable def cmcMeanCurvature (F : CmcNeckFamily (M := M) (S := S))
    (r t : ℝ) : ℝ :=
  meanCurvatureAt (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)
    (F.ν r t) F.base

/-- The normal component `α` of the velocity in the leaf label `r`
(`paper/generic-type-i.tex`, lines 27374--27375). -/
noncomputable def cmcAlpha (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ) (x : S) : ℝ :=
  (F.g t).inner (F.ι r t x)
    (mfderiv 𝓘(ℝ, ℝ) AmbModel (fun s => F.ι s t x) r 1) (F.ν r t x)

/-- The normal component `V` of the velocity in time `t`
(`paper/generic-type-i.tex`, lines 27374--27375). -/
noncomputable def cmcNormalVelocity (F : CmcNeckFamily (M := M) (S := S))
    (r t : ℝ) (x : S) : ℝ :=
  (F.g t).inner (F.ι r t x)
    (mfderiv 𝓘(ℝ, ℝ) AmbModel (fun s => F.ι r s x) t 1) (F.ν r t x)

/-- The average normal `r`-speed `b = ⟨α⟩` (`paper/generic-type-i.tex`, line 27377). -/
noncomputable def cmcb (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ) : ℝ :=
  leafAverage (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)
    (cmcAlpha (M := M) (S := S) F r t)

/-- The normalized lapse `φ = α/b` (`paper/generic-type-i.tex`, line 27379). -/
noncomputable def cmcPhi (F : CmcNeckFamily (M := M) (S := S))
    (r t : ℝ) (x : S) : ℝ :=
  cmcAlpha (M := M) (S := S) F r t x / cmcb (M := M) (S := S) F r t

/-- The constant `C = ⟨φ⁻¹⟩` (`paper/generic-type-i.tex`, line 27379). -/
noncomputable def cmcC (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ) : ℝ :=
  leafAverage (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)
    (fun x => (cmcPhi (M := M) (S := S) F r t x)⁻¹)

/-- The energy `E = ⟨|∇_Σ log φ|²⟩` (`paper/generic-type-i.tex`, line 27381). -/
noncomputable def cmcE (F : CmcNeckFamily (M := M) (S := S)) (r t : ℝ) : ℝ :=
  leafAverage (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)
    (fun x => leafGradientLogSq (M := M) (F.g t) (F.ι r t) (F.locDiff r t)
      (F.injective r t) (cmcPhi (M := M) (S := S) F r t) x)

/-- The normal derivative `∂_ℓ f = b⁻¹ ∂_r f` at fixed time
(`paper/generic-type-i.tex`, line 27377). -/
noncomputable def cmcDLeaf (F : CmcNeckFamily (M := M) (S := S))
    (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  (cmcb (M := M) (S := S) F r t)⁻¹ * deriv (fun s => f s t) r

/-- The operator `D_t = ∂_t - ⟨V⟩ ∂_ℓ` (`paper/generic-type-i.tex`, line 27378). -/
noncomputable def cmcDt (F : CmcNeckFamily (M := M) (S := S))
    (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun s => f r s) t -
    (leafAverage (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)
      (cmcNormalVelocity (M := M) (S := S) F r t)) * cmcDLeaf (M := M) (S := S) F f r t

/-- The real Euler characteristic of the leaf, `χ = (4π)⁻¹ ∫_Σ R_Σ dA` (Gauss--Bonnet).
The manuscript writes `χ = χ(Σ)` (`paper/generic-type-i.tex`, line 27393). -/
noncomputable def surfaceEulerCharacteristic (g : SmoothRiemannianMetric AmbModel M)
    (ι : S → M) (h : IsLocalDiffeomorph SurfModel AmbModel ∞ ι)
    (hi : Function.Injective ι) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ x, DifferentialGeometry.Geometry.Curvature.metricScalarAt
      (I := SurfModel) (inducedSurfaceMetric (M := M) g ι h hi) x
      ∂(surfaceVolume (M := M) g ι h hi)

/-- The negative part `q_- = max {-q, 0}`. -/
def negPart (q : ℝ) : ℝ := max (-q) 0

/-- `μ > 0` is the first nonzero eigenvalue of `-Δ_Σ` on a closed surface: it is a positive
Dirichlet eigenvalue with mean-zero eigenfunction and is minimal with this property
(`paper/generic-type-i.tex`, line 27390). -/
def IsFirstNonzeroEigenvalue (gS : SmoothRiemannianMetric SurfModel S) (μ : ℝ) : Prop :=
  0 < μ ∧
    (∃ e : C^∞⟮SurfModel, S; ℝ⟯,
      (∀ x, DifferentialGeometry.Geometry.Operator.ΔG gS e x = -μ * e x) ∧
      (∫ x, e x ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := SurfModel) (M := S) gS) = 0) ∧
      (∃ x, e x ≠ 0)) ∧
    ∀ (lam : ℝ) (e : C^∞⟮SurfModel, S; ℝ⟯), 0 < lam →
      (∀ x, DifferentialGeometry.Geometry.Operator.ΔG gS e x = -lam * e x) →
      (∫ x, e x ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := SurfModel) (M := S) gS) = 0) →
      (∃ x, e x ≠ 0) → μ ≤ lam

/-- Proposition `prop:area-cmc` (`paper/generic-type-i.tex`, lines 27393--27403): the area
identities on a constant-mean-curvature neck and the sign estimate under a two-sided lapse bound
and a Poincaré eigenvalue bound. -/
def PropAreaCmcStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S],
  ∀ (F : CmcNeckFamily (M := M) (S := S)),
    (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, 0 < cmcAlpha (M := M) (S := S) F r t x) →
    (∀ r t, t ∈ Set.Ico 0 F.T → cmcDLeaf (M := M) (S := S) F
        (fun s u => Real.log (cmcArea (M := M) (S := S) F s u)) r t =
      cmcMeanCurvature (M := M) (S := S) F r t) ∧
    (∀ r t, t ∈ Set.Ico 0 F.T →
      cmcDt (M := M) (S := S) F
          (fun s u => Real.log (cmcArea (M := M) (S := S) F s u)) r t =
        cmcC (M := M) (S := S) F r t * cmcDLeaf (M := M) (S := S) F
            (cmcMeanCurvature (M := M) (S := S) F) r t +
          (cmcMeanCurvature (M := M) (S := S) F r t) ^ 2 +
          cmcE (M := M) (S := S) F r t -
          4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
            (F.locDiff r t) (F.injective r t) / cmcArea (M := M) (S := S) F r t) ∧
    (∀ r t, t ∈ Set.Ico 0 F.T →
      (cmcDt (M := M) (S := S) F (cmcArea (M := M) (S := S) F) r t -
        cmcDLeaf (M := M) (S := S) F
          (cmcDLeaf (M := M) (S := S) F (cmcArea (M := M) (S := S) F)) r t) +
        4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
          (F.locDiff r t) (F.injective r t) =
      cmcArea (M := M) (S := S) F r t *
        (cmcE (M := M) (S := S) F r t +
          (cmcC (M := M) (S := S) F r t - 1) * cmcDLeaf (M := M) (S := S) F
            (cmcMeanCurvature (M := M) (S := S) F) r t)) ∧
    ∀ (m Mφ : ℝ), 0 < m →
      (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, m ≤ cmcPhi (M := M) (S := S) F r t x) →
      (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, cmcPhi (M := M) (S := S) F r t x ≤ Mφ) →
      ∀ μ : ℝ → ℝ → ℝ,
      (∀ r t, t ∈ Set.Ico 0 F.T → 0 < μ r t) →
      (∀ r t, t ∈ Set.Ico 0 F.T →
        IsFirstNonzeroEigenvalue
          (inducedSurfaceMetric (M := M) (F.g t) (F.ι r t) (F.locDiff r t)
            (F.injective r t)) (μ r t)) →
      ∀ r t, t ∈ Set.Ico 0 F.T →
        (cmcDt (M := M) (S := S) F
            (fun s u => cmcArea (M := M) (S := S) F s u +
              4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
                (F.locDiff r t) (F.injective r t) * u) r t -
          cmcDLeaf (M := M) (S := S) F
            (cmcDLeaf (M := M) (S := S) F
              (fun s u => cmcArea (M := M) (S := S) F s u +
                4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι r t)
                  (F.locDiff r t) (F.injective r t) * u)) r t) ≥
        cmcArea (M := M) (S := S) F r t * cmcE (M := M) (S := S) F r t *
          (1 - Mφ ^ 2 * negPart (cmcDLeaf (M := M) (S := S) F
            (cmcMeanCurvature (M := M) (S := S) F) r t) / (m * μ r t))

/-- A closed embedded minimal surface with a chosen normal, including the assertion that its
Jacobi operator has trivial kernel (`paper/generic-type-i.tex`, lines 27506--27508). -/
structure MinimalSurfaceData (g : SmoothRiemannianMetric AmbModel M) (S : Type*)
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S] where
  /-- The embedding of the surface. -/
  iota : S → M
  /-- A chosen unit normal. -/
  nu : (x : S) → TangentSpace AmbModel (iota x)
  /-- The normal is unit. -/
  normal_unit : ∀ x, g.inner (iota x) (nu x) (nu x) = 1
  /-- The normal is orthogonal to the surface. -/
  normal_orth : ∀ x (v : TangentSpace SurfModel x),
    g.inner (iota x) (nu x) (mfderiv SurfModel AmbModel iota x v) = 0
  /-- The embedding is a local diffeomorphism. -/
  locDiff : IsLocalDiffeomorph SurfModel AmbModel ∞ iota
  /-- The embedding is injective. -/
  injective : Function.Injective iota
  /-- The mean curvature vanishes. -/
  isMinimal : ∀ x, meanCurvatureAt (M := M) g iota locDiff injective nu x = 0

/-- A surface is stable when the second variation of area is nonnegative for every normal speed:
`∫ (|∇f|² - Q f²) dA ≥ 0` (`paper/generic-type-i.tex`, lines 27600--27602). -/
def IsStableMinimal (g : SmoothRiemannianMetric AmbModel M) (S : Type*)
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (D : MinimalSurfaceData (M := M) (S := S) g) : Prop :=
  ∀ f : C^∞⟮SurfModel, S; ℝ⟯,
    0 ≤ ∫ x, ((inducedSurfaceMetric (M := M) g D.iota D.locDiff D.injective).inner x
        (gradFun (I := SurfModel)
          (inducedSurfaceMetric (M := M) g D.iota D.locDiff D.injective)
          (fun y => f y) x)
        (gradFun (I := SurfModel)
          (inducedSurfaceMetric (M := M) g D.iota D.locDiff D.injective)
          (fun y => f y) x) -
      jacobiQ (M := M) g D.iota D.locDiff D.injective D.nu x * (f x) ^ 2)
      ∂(surfaceVolume (M := M) g D.iota D.locDiff D.injective)

/-- A function `r ↦ r(t)` selects a local minimum of the leaf area at each fixed time. -/
def IsLocalMinOnLine (A : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s - r| < ε → A r t ≤ A s t

/-- A lowest eigenfunction of the Jacobi operator `L = -Δ_Σ - Q` on the leaf `(r,t)`, with
eigenvalue `lam` (`paper/generic-type-i.tex`, lines 27446--27451). -/
def IsLowestJacobiEigenfunction (F : CmcNeckFamily (M := M) (S := S))
    (r t : ℝ) (e : C^∞⟮SurfModel, S; ℝ⟯) (lam : ℝ) : Prop :=
  (∀ x, 0 < e x) ∧
    (∀ x, - DifferentialGeometry.Geometry.Operator.ΔG
        (inducedSurfaceMetric (M := M) (F.g t) (F.ι r t) (F.locDiff r t)
          (F.injective r t)) e x -
      jacobiQ (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)
        (F.ν r t) x * e x = lam * e x) ∧
    ∀ (lam' : ℝ) (e' : C^∞⟮SurfModel, S; ℝ⟯),
      (∀ x, 0 < e' x) →
      (∀ x, - DifferentialGeometry.Geometry.Operator.ΔG
          (inducedSurfaceMetric (M := M) (F.g t) (F.ι r t) (F.locDiff r t)
            (F.injective r t)) e' x -
        jacobiQ (M := M) (F.g t) (F.ι r t) (F.locDiff r t) (F.injective r t)
          (F.ν r t) x * e' x = lam' * e' x) →
      lam ≤ lam'

/-- Corollary `cor:area-jacobi` (`paper/generic-type-i.tex`, lines 27448--27461): along a smooth
family of interior local area minima whose area tends to zero at a finite time `T`, the lowest
Jacobi eigenvalue is nonnegative and the area satisfies the integral identity
`4πχ(T-t) - A_*(t) = ∫_t^T A_*(v)(C λ ⟨eφ⟩/⟨e⟩ + E)(v) dv`, whose integrand is nonnegative. -/
def CorAreaJacobiStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S],
  ∀ (F : CmcNeckFamily (M := M) (S := S)) (r : ℝ → ℝ) (T t0 : ℝ),
    ContDiff ℝ ∞ r →
    t0 < T →
    (∀ t ∈ Set.Ico t0 T, IsLocalMinOnLine (cmcArea (M := M) (S := S) F) (r t) t) →
    Tendsto (fun t => cmcArea (M := M) (S := S) F (r t) t) (𝓝[<] T) (𝓝 0) →
    (∀ r t, t ∈ Set.Ico 0 F.T → ∀ x, 0 < cmcPhi (M := M) (S := S) F r t x) →
    ∀ t ∈ Set.Ico t0 T,
      ∃ (e : ℝ → C^∞⟮SurfModel, S; ℝ⟯) (lam : ℝ → ℝ),
        (∀ v ∈ Set.Ico t T,
          IsLowestJacobiEigenfunction (M := M) (S := S) F (r v) v (e v) (lam v)) ∧
        (∀ v ∈ Set.Ico t T, 0 ≤ lam v) ∧
        4 * Real.pi * surfaceEulerCharacteristic (M := M) (F.g t) (F.ι (r t) t)
            (F.locDiff (r t) t) (F.injective (r t) t) * (T - t) -
          cmcArea (M := M) (S := S) F (r t) t =
          ∫ v in t..T,
            cmcArea (M := M) (S := S) F (r v) v *
              (cmcC (M := M) (S := S) F (r v) v * lam v *
                  (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                    (F.injective (r v) v)
                    (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
                leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                  (F.injective (r v) v) (fun x => (e v) x)) +
                cmcE (M := M) (S := S) F (r v) v) ∂MeasureTheory.volume ∧
        (∀ v ∈ Set.Ico t T,
          0 ≤ cmcArea (M := M) (S := S) F (r v) v *
            (cmcC (M := M) (S := S) F (r v) v * lam v *
                (leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                  (F.injective (r v) v)
                  (fun x => (e v) x * cmcPhi (M := M) (S := S) F (r v) v x) /
              leafAverage (M := M) (F.g v) (F.ι (r v) v) (F.locDiff (r v) v)
                (F.injective (r v) v) (fun x => (e v) x)) +
              cmcE (M := M) (S := S) F (r v) v))

/-- A smooth family of initial metrics, parametrized by a finite-dimensional parameter. -/
def SmoothMetFamily {k : ℕ} (G : (Fin k → ℝ) → Met AmbModel M) : Prop :=
  ∀ (x : M) (v w : TangentSpace AmbModel x),
    ContDiff ℝ ∞ (fun a : Fin k → ℝ => (G a).toMetric.inner x v w)

/-- A minimal surface is locally unique among minimal surfaces with the same underlying surface:
there is an `ε > 0` such that every minimal surface whose points are within Riemannian distance
`ε` of it coincides with it. This is a precise local-uniqueness condition; it is weaker than the
manuscript's `C^{2,α}` normal-graph uniqueness. -/
def IsLocallyUniqueMinimalSurface (g : SmoothRiemannianMetric AmbModel M) (S : Type*)
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (D : MinimalSurfaceData (M := M) (S := S) g) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ D' : MinimalSurfaceData (M := M) (S := S) g,
      (∀ x : S, (riemannianEDistOf g (D'.iota x) (D.iota x)).toReal < ε) →
      D'.iota = D.iota

/-- `k` areas can be prescribed independently near their reference values by varying a
`k`-dimensional parameter: a local right inverse of the area map at zero
(`paper/generic-type-i.tex`, lines 27503--27514). -/
def PrescribesAreasIndependently {k : ℕ} (Φ : (Fin k → ℝ) → (Fin k → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : Fin k → ℝ, ‖y‖ < δ → ∃ a : Fin k → ℝ, ‖a‖ < ε ∧ Φ a = Φ 0 + y

/-- Proposition `prop:finite-area-defects` (`paper/generic-type-i.tex`, lines 27503--27517):
at finitely many regular times, the areas of nondegenerate minimal surfaces can be prescribed
independently by varying the initial metric in a finite-dimensional smooth family. -/
def PropFiniteAreaDefectsStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (k : ℕ) (Surf : Fin k → Type*) [∀ i, TopologicalSpace (Surf i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Surf i)]
    [∀ i, IsManifold SurfModel ∞ (Surf i)] [∀ i, IsManifold SurfModel 1 (Surf i)]
    [∀ i, CompactSpace (Surf i)] [∀ i, T2Space (Surf i)] [∀ i, ConnectedSpace (Surf i)],
    ∀ (g0 : Met AmbModel M) (times : Fin k → ℝ)
      (base : ∀ i, MinimalSurfaceData (M := M) (S := Surf i)
        (maximalFlowMetric g0.toMetric (times i))),
      (∀ i j : Fin k, i < j → times i < times j) →
      (∀ i, 0 ≤ times i) →
      (∀ i, ENNReal.ofReal (times i) < maximalTime g0.toMetric) →
      (∀ i, IsNondegenerateMinimalSurface (M := M) (S := Surf i)
        (maximalFlowMetric g0.toMetric (times i)) (base i).iota
        (base i).locDiff (base i).injective (base i).nu) →
      ∀ (factor : Fin k → ℝ), (∀ i, factor i = 1 ∨ factor i = 2) →
      ∃ (G : (Fin k → ℝ) → Met AmbModel M)
        (cont : ∀ a i, MinimalSurfaceData (M := M) (S := Surf i)
          (maximalFlowMetric (G a).toMetric (times i))),
        G 0 = g0 ∧
        SmoothMetFamily (M := M) G ∧
        (∀ i, (cont 0 i).iota = (base i).iota) ∧
        (∀ a i, IsLocallyUniqueMinimalSurface (M := M) (S := Surf i)
          (maximalFlowMetric (G a).toMetric (times i)) (cont a i)) ∧
        (∀ a i, IsNondegenerateMinimalSurface (M := M) (S := Surf i)
          (maximalFlowMetric (G a).toMetric (times i)) (cont a i).iota
          (cont a i).locDiff (cont a i).injective (cont a i).nu) ∧
        PrescribesAreasIndependently (fun a i =>
          factor i * appSurfaceArea (M := M) (maximalFlowMetric (G a).toMetric (times i))
            (cont a i).iota (cont a i).locDiff (cont a i).injective)

/-- `U` is the linearized Ricci propagator of the flow `S`: it is the identity at equal times,
obeys the semigroup law, and its values are the derivatives of smooth one-parameter families of
Ricci flows with respect to the initial metric (`paper/generic-type-i.tex`, lines 27600--27612).
This pins `U` to the actual linearization; it does not quantify over arbitrary propagators. -/
def IsLinearizedRicciPropagator {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (U : ℝ → ℝ → SymmTensor02Field AmbModel M → SymmTensor02Field AmbModel M) : Prop :=
  (∀ a b : ℝ, ∀ h k : SymmTensor02Field AmbModel M,
    U b a (h + k) = U b a h + U b a k) ∧
  (∀ (a b : ℝ) (c : ℝ) (h : SymmTensor02Field AmbModel M),
    U b a (c • h) = c • U b a h) ∧
  (∀ a : ℝ, U a a = id) ∧
    (∀ c b a : ℝ, a ≤ b → b ≤ c → U c a = U c b ∘ U b a) ∧
    ∀ (G : ℝ → SolutionOn (I := AmbModel) (M := M)
        (RealTimeInterval.closedOpen 0 T hT))
      (h : SymmTensor02Field AmbModel M) (a b : ℝ),
      a < b → b < T → G 0 = S →
      (∀ σ : ℝ, IsSolutionOn (I := AmbModel) (M := M) (G σ)) →
      (∀ (x : M) (v w : TangentSpace AmbModel x),
        HasDerivAt (fun σ : ℝ => ((G σ).base.metric a).inner x v w) (h.apply x v w) 0) →
      ∀ (x : M) (v w : TangentSpace AmbModel x),
        HasDerivAt (fun σ : ℝ => ((G σ).base.metric b).inner x v w)
          ((U b a h).apply x v w) 0

/-- The area covector `S_{b,Σ}` of a surface, tested on a symmetric two-tensor:
`S(k) = ½ ∫_Σ tr_Σ k dA` (`paper/generic-type-i.tex`, lines 27586--27590). -/
noncomputable def areaCovector (g : SmoothRiemannianMetric AmbModel M) (S : Type*)
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold SurfModel ∞ S] [IsManifold SurfModel 1 S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (D : MinimalSurfaceData (M := M) (S := S) g) (k : SymmTensor02Field AmbModel M) : ℝ :=
  (1 / 2 : ℝ) * ∫ x,
    (∑ i : Fin 2, ∑ j : Fin 2,
      surfInvGram (M := M) g D.iota D.locDiff D.injective x i j *
        k.apply (D.iota x)
          (mfderiv SurfModel AmbModel D.iota x (surfBasis x i))
          (mfderiv SurfModel AmbModel D.iota x (surfBasis x j)))
    ∂(surfaceVolume (M := M) g D.iota D.locDiff D.injective)

/-- The `L¹` norm of a symmetric two-tensor on the slice at time `a`. -/
noncomputable def tensorL1Norm (g : SmoothRiemannianMetric AmbModel M)
    (k : SymmTensor02Field AmbModel M) : ℝ :=
  ∫ x, Real.sqrt (Tensor0SBundle.normSq0S (I := AmbModel) g x 2
    (k.toTensor0SField x))
    ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := AmbModel) (M := M) g)

/-- Proposition `prop:uniform-stable-areas` (`paper/generic-type-i.tex`, lines 27580--27595):
uniform `L¹` bounds for the area covectors of later stable minimal surfaces, and separation of
an earlier area functional from all later stable surfaces. -/
def PropUniformStableAreasStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
    IsSolutionOn (I := AmbModel) (M := M) S →
    ∀ (a a' A0 : ℝ),
    0 ≤ a → a < a' → a' < T → 0 < A0 →
    ∀ (U : ℝ → ℝ → SymmTensor02Field AmbModel M → SymmTensor02Field AmbModel M),
      IsLinearizedRicciPropagator (M := M) S U →
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ b ∈ Set.Ico a' T, ∀ (Sf : Type*) [TopologicalSpace Sf]
          [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf]
          [IsManifold SurfModel ∞ Sf] [IsManifold SurfModel 1 Sf]
          [CompactSpace Sf] [T2Space Sf] [ConnectedSpace Sf]
          (D : MinimalSurfaceData (M := M) (S := Sf) (S.base.metric b)),
          IsStableMinimal (M := M) (S := Sf) (S.base.metric b) D →
          appSurfaceArea (M := M) (S.base.metric b) D.iota D.locDiff D.injective ≤ A0 →
          ∀ k : SymmTensor02Field AmbModel M,
            |areaCovector (M := M) (S.base.metric b) (S := Sf) D (U b a k)| ≤
              C * tensorL1Norm (M := M) (S.base.metric a) k) ∧
        (∀ (Sf : Type*) [TopologicalSpace Sf]
          [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf]
          [IsManifold SurfModel ∞ Sf] [IsManifold SurfModel 1 Sf]
          [CompactSpace Sf] [T2Space Sf] [ConnectedSpace Sf]
          (D : MinimalSurfaceData (M := M) (S := Sf) (S.base.metric a)),
          ∃ v : SymmTensor02Field AmbModel M,
            ∀ b ∈ Set.Ico a' T, ∀ (Sf' : Type*) [TopologicalSpace Sf']
              [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf']
              [IsManifold SurfModel ∞ Sf'] [IsManifold SurfModel 1 Sf']
              [CompactSpace Sf'] [T2Space Sf'] [ConnectedSpace Sf']
              (D' : MinimalSurfaceData (M := M) (S := Sf') (S.base.metric b)),
              IsStableMinimal (M := M) (S := Sf') (S.base.metric b) D' →
              appSurfaceArea (M := M) (S.base.metric b) D'.iota D'.locDiff D'.injective ≤ A0 →
                areaCovector (M := M) (S.base.metric a) (S := Sf) D (U a 0 v) -
                  areaCovector (M := M) (S.base.metric b) (S := Sf') D' (U b 0 v) ≥ 1)

end AppendixC

/-! ## Appendix D: the shrinking-cylinder model, terminal covers, and quotients -/

section AppendixD

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M]

local instance appLocalInst3 : MeasurableSpace M := GenericTypeI.instMeasurableSpace_genericTypeI
local instance appLocalInst4 : BorelSpace M := ⟨rfl⟩

/-- Two smooth metrics on a closed three-manifold are isometric when a smooth bijection pulls one
back to the other. -/
def AreIsometricMetrics (g g' : SmoothRiemannianMetric AmbModel M) : Prop :=
  ∃ Φ : M → M, Function.Bijective Φ ∧ ContMDiff AmbModel AmbModel ∞ Φ ∧
    ∀ (x : M) (v w : TangentSpace AmbModel x),
      g'.inner (Φ x) (mfderiv AmbModel AmbModel Φ x v) (mfderiv AmbModel AmbModel Φ x w) =
        g.inner x v w

/-- The pointed Bryant blow-up data of `HasBryantBlowUp`, with the soliton model and the
basepoint fixed. This is the same definition as
`DifferentialGeometry.RicciFlow.HasBryantBlowUp` with the existential model extracted, so that
two flows can be compared at the same model and basepoint. -/
def HasBryantBlowUpWithModel
    (g0 : SmoothRiemannianMetric AmbModel M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
    (hB : IsBryantSoliton h f) (p : BryantSpace) : Prop :=
  maximalTime g0 < ⊤ ∧
    ∃ (t : ℕ → ℝ) (x : ℕ → M) (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
      (φ : ℕ → PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞),
      (∀ i, 0 ≤ t i ∧ ENNReal.ofReal (t i) < maximalTime g0) ∧
      Tendsto t atTop (𝓝 (maximalTime g0).toReal) ∧
      Tendsto Q atTop atTop ∧
      ExhaustsByOpen (fun i => (φ i).source) ∧
      (∀ i, p ∈ (φ i).source ∧ φ i p = x i) ∧
      ∀ (K : Set BryantSpace), IsCompact K → ∀ A : ℝ, 0 < A →
        ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          Icc (t i - A / Q i) (t i) ⊆ Ico 0 (maximalTime g0).toReal ∧
          K ⊆ (φ i).source ∧
          Nonempty (MetricComparisonOn
            (fun s => steadyFlow h f hB.1 s)
            (fun s => scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
            (φ i) K (Icc (-A) 0) k η)

/-- Two flows have the same Bryant blow-up after rescaling when they have pointed Bryant
blow-ups with the same soliton model and the same basepoint (`paper/generic-type-i.tex`,
lines 28211--28213). -/
def HasSameBryantBlowUpAfterRescaling
    (g0 g1 : SmoothRiemannianMetric AmbModel M) : Prop :=
  ∃ (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
    (hB : IsBryantSoliton h f) (p : BryantSpace),
    HasBryantBlowUpWithModel (M := M) g0 h f hB p ∧
      HasBryantBlowUpWithModel (M := M) g1 h f hB p

/-- Proposition `prop:orbit` (`paper/generic-type-i.tex`, lines 28209--28215). -/
def PropOrbitStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (g0 : SmoothRiemannianMetric AmbModel M),
    HasBryantBlowUp g0 →
      ∃ (ε : ℝ) (g : ℝ → SmoothRiemannianMetric AmbModel M),
        0 < ε ∧ ε ≤ (maximalTime g0).toReal ∧ g 0 = g0 ∧
        SmoothMetricFamily (M := M) g ∧
        (∀ r ∈ Set.Ico 0 ε,
          HasSameBryantBlowUpAfterRescaling (M := M) g0 (g r) ∧
            maximalTime (g r) = maximalTime g0) ∧
        (∀ r ∈ Set.Ico 0 ε, ∀ s ∈ Set.Ico 0 ε, r ≠ s →
          ¬ AreIsometricMetrics (M := M) (g r) (g s) ∧
            ∀ (c : ℝ) (hc : 0 < c),
              ¬ AreIsometricMetrics (M := M) (g r) (scaleMetric c hc (g s)))

/-- Pushforward of a probability measure along a deck transformation, with explicit instance
arguments. -/
noncomputable def terminalDeckPushforward {Mt : Type u} [TopologicalSpace Mt]
    (instMt : MeasurableSpace Mt) (γ : Mt → Mt)
    (μ : @MeasureTheory.ProbabilityMeasure Mt instMt) :
    @MeasureTheory.ProbabilityMeasure Mt instMt :=
  @MeasureTheory.ProbabilityMeasure.map Mt Mt instMt instMt μ γ

/-- Pushforward of a probability measure from an arbitrary `MeasurableSpace` on `Mt` to the
fixed `MeasurableSpace` on `M` used by `TerminalKernel`. The instance arguments are explicit so
that the relation typechecks across the two spaces. -/
noncomputable def terminalPushforward {Mt : Type u} [TopologicalSpace Mt]
    (instMt : MeasurableSpace Mt) (π : Mt → M)
    (μ : @MeasureTheory.ProbabilityMeasure Mt instMt) :
    @MeasureTheory.ProbabilityMeasure M GenericTypeI.instMeasurableSpace_genericTypeI :=
  @MeasureTheory.ProbabilityMeasure.map Mt M instMt
    GenericTypeI.instMeasurableSpace_genericTypeI μ π

/-- A covering is regular when its deck group acts transitively on fibres. -/
def IsRegularCover {Mt : Type u} [TopologicalSpace Mt] (π : Mt → M) : Prop :=
  IsCoveringMap π ∧ ∀ x y : Mt, π x = π y → ∃ γ : coveringDeckGroup π, γ • x = y

/-- The upstairs metric family is the pullback of the downstairs one under `π`. -/
def IsCoveringPullbackMetric {T : ℝ} {hT : 0 < T}
    {Mt : Type u} [TopologicalSpace Mt]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
    [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
    (π : Mt → M)
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)) : Prop :=
  ∀ t ∈ Set.Ico 0 T, ∀ (x : Mt) (v w : TangentSpace AmbModel x),
    (St.base.metric t).inner x v w =
      (S.base.metric t).inner (π x) (mfderiv AmbModel AmbModel π x v)
        (mfderiv AmbModel AmbModel π x w)

/-- The upstairs heat kernel is the pullback of the downstairs one. -/
def IsLiftedHeatKernel {Mt : Type u} [TopologicalSpace Mt] (π : Mt → M)
    (K : M → ℝ → M → ℝ → ℝ) (Kt : Mt → ℝ → Mt → ℝ → ℝ) : Prop :=
  ∀ (x : Mt) (s : ℝ) (y : Mt) (t : ℝ), Kt x s y t = K (π x) s (π y) t

/-- Rapid exponential decay of the pointed `W`-entropy deficit. -/
def HasRapidDeficitDecay {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K)) : Prop :=
  ∃ c C S0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < S0 ∧
    ∀ s : ℝ, S0 ≤ s → entropyDeficit (S := S) (K := K) z s ≤ C * Real.exp (-(c * s))

/-- The slow expansion `D_z(s) = 1/(6s^3) + O_η(s^{-4+η})` of the entropy deficit. -/
def HasSlowDeficitExpansion {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K)) : Prop :=
  ∃ C η S0 : ℝ, 0 < C ∧ 0 < η ∧ 0 < S0 ∧
    ∀ s : ℝ, S0 ≤ s →
      |entropyDeficit (S := S) (K := K) z s - 1 / (6 * s ^ 3)| ≤
        C * s ^ (-(4 : ℝ) + η)

/-- The data of `prop:terminal-deck-entropy`: a finite regular cover of a closed flow, an
upstairs terminal kernel, its pushforward, and the subgroup of the deck group preserving it. -/
structure TerminalDeckEntropyData (Mt : Type u) [TopologicalSpace Mt]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
    [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
    [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt]
    [MeasurableSpace Mt] [BorelSpace Mt] where
  T : ℝ
  hT : 0 < T
  S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)
  maximalTime_eq : maximalTime (S.base.metric 0) = ENNReal.ofReal T
  K : M → ℝ → M → ℝ → ℝ
  hS : IsClosedRicciFlowHeatKernel (I := AmbModel) (M := M) (S := S) (K := K)
  π : Mt → M
  smoothPi : ContMDiff AmbModel AmbModel ∞ π
  isCovering : IsCoveringMap π
  regular : IsRegularCover (M := M) π
  St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)
  maximalTime_eq_t : maximalTime (St.base.metric 0) = ENNReal.ofReal T
  metric_lift : IsCoveringPullbackMetric (M := M) π S St
  Kt : Mt → ℝ → Mt → ℝ → ℝ
  kernel_lift : IsLiftedHeatKernel (M := M) π K Kt
  hSt : IsClosedRicciFlowHeatKernel (I := AmbModel) (M := Mt) (S := St) (K := Kt)
  zt : TerminalKernel (S := St) (K := Kt)
  z : TerminalKernel (S := S) (K := K)
  density_zt : HasSmoothDensity (S := St) (K := Kt) zt
  density_z : HasSmoothDensity (S := S) (K := K) z
  density_pos_zt : ∀ s : ℝ, s ∈ Set.Ico 0 T → ∀ x : Mt,
    0 < terminalKernelDensity (S := St) (K := Kt) zt s x
  density_pos_z : ∀ s : ℝ, s ∈ Set.Ico 0 T → ∀ x : M,
    0 < terminalKernelDensity (S := S) (K := K) z s x
  pushforward : ∀ s : Set.Ico 0 T,
    z.measure s = terminalPushforward (M := M)
      GenericTypeI.instMeasurableSpace_genericTypeI π (zt.measure s)
  H : Subgroup (coveringDeckGroup π)
  finiteH : Fintype ↥H
  finiteDeck : Fintype (coveringDeckGroup π)
  preserves : ∀ γ : coveringDeckGroup π, γ ∈ H → ∀ s : Set.Ico 0 T,
    zt.measure s =
      terminalDeckPushforward GenericTypeI.instMeasurableSpace_genericTypeI
        (fun (x : Mt) => γ • x) (zt.measure s)
  maximal : ∀ γ : coveringDeckGroup π,
    (∀ s : Set.Ico 0 T, zt.measure s =
      terminalDeckPushforward GenericTypeI.instMeasurableSpace_genericTypeI
        (fun (x : Mt) => γ • x) (zt.measure s)) → γ ∈ H


/-- Proposition `prop:terminal-deck-entropy` (`paper/generic-type-i.tex`, lines 28438--28452),
including the exact zero case `H = G` and the one-deck-orbit assertion. -/
def PropTerminalDeckEntropyStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M]
    (Mt : Type u) [TopologicalSpace Mt]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
    [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
    [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt]
    [MeasurableSpace Mt] [BorelSpace Mt]
    (D : TerminalDeckEntropyData (M := M) Mt),
      letI := D.finiteH
      letI := D.finiteDeck
      (∃ c C θ0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ0 ∧ θ0 ≤ D.T ∧
        ∀ θ ∈ Set.Ioo 0 θ0,
          0 ≤ terminalNashEntropy (S := D.St) (K := D.Kt) D.zt θ -
              Real.log (Fintype.card D.H) -
              terminalNashEntropy (S := D.S) (K := D.K) D.z θ ∧
          terminalNashEntropy (S := D.St) (K := D.Kt) D.zt θ -
              Real.log (Fintype.card D.H) -
              terminalNashEntropy (S := D.S) (K := D.K) D.z θ ≤ C * Real.exp (-(c / θ))) ∧
      (D.H = ⊤ → ∀ θ ∈ Set.Ioo 0 D.T,
        terminalNashEntropy (S := D.St) (K := D.Kt) D.zt θ -
            Real.log (Fintype.card (coveringDeckGroup D.π)) -
            terminalNashEntropy (S := D.S) (K := D.K) D.z θ = 0) ∧
      (∀ z' : TerminalKernel (S := D.St) (K := D.Kt),
        (∀ s : Set.Ico 0 D.T,
          D.z.measure s = terminalPushforward (M := M)
            GenericTypeI.instMeasurableSpace_genericTypeI D.π (z'.measure s)) →
        ∃ γ : coveringDeckGroup D.π, ∀ s : Set.Ico 0 D.T,
          z'.measure s = terminalDeckPushforward
            GenericTypeI.instMeasurableSpace_genericTypeI
            (fun (x : Mt) => γ • x) (D.zt.measure s)) ∧
      (HasRapidDeficitDecay (S := D.S) (K := D.K) D.z ↔
        HasRapidDeficitDecay (S := D.St) (K := D.Kt) D.zt) ∧
      (HasSlowDeficitExpansion (S := D.S) (K := D.K) D.z ↔
        HasSlowDeficitExpansion (S := D.St) (K := D.Kt) D.zt)
/-- A pointed smooth tangent of a terminal kernel to the shrinking cylinder: a sequence of
scales `τ i ↓ 0`, basepoints `x i`, and partial diffeomorphisms from the cylinder whose sources
exhaust it, such that the `τ i⁻¹`-rescaled flow converges to the round cylinder on compact
negative-time sets (`paper/generic-type-i.tex`, lines 28598--28612 and 29325--29335). -/
structure AppHasCylindricalTangent {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) where
  tau : ℕ → ℝ
  tau_pos : ∀ i, 0 < tau i
  tau_tendsto : Tendsto tau atTop (𝓝 0)
  x : ℕ → M
  φ : ℕ → PartialDiffeomorph SpatialNeckCylinderModel AmbModel SpatialNeckCylinder M ∞
  exhausts : ExhaustsByOpen (fun i => (φ i).source)
  base : SpatialNeckCylinder
  base_mem : ∀ i, base ∈ (φ i).source
  base_map : ∀ i, φ i base = x i
  metric_limit : ∀ (Kc : Set SpatialNeckCylinder), IsCompact Kc →
    ∀ A : ℝ, 0 < A → ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      Kc ⊆ (φ i).source ∧
        Nonempty (MetricComparisonOn
          (fun _ : ℝ => scalarOneShrinkingCylinderMetric 0 (by norm_num))
          (fun s : ℝ => scaleMetric (tau i)⁻¹ (inv_pos.mpr (tau_pos i))
            (S.base.metric (T + s * tau i)))
          (φ i) Kc (Set.Icc (-A) 0) k η)

/-- The model of the reflected cylinder: the shrinking cylinder `ℝ × S²` modulo the **diagonal**
antipodal action `(ω,x) ↦ (-ω,-x)`.  DG's `CylinderDiagonalQuotient` is the quotient by
`Geometry.cylinderDiagonal`, i.e. by `Marking.reflectedMap`, and
`cylinderDiagonalQuotientMetric` is the descended round shrinking-cylinder metric
(`paper/generic-type-i.tex`, lines 28907--28918: "the shrinking cylinder modulo
`(ω,x) ↦ (-ω,-x)`"). -/
abbrev AppDiagonalCyl : Type := DifferentialGeometry.Geometry.CylinderDiagonalQuotient

/-- The untwisted antipodal quotient `RP² × ℝ`, the quotient by `(ω,x) ↦ (-ω,x)`
(`Marking.projectiveMap`), one of the three cylindrical models of `cor:any-cyl-kernel`
(paper line 29339). -/
abbrev AppAntipodalCyl : Type := DifferentialGeometry.Geometry.CylinderAntipodalQuotient

/-- The model with corners of both quotient cylinders. -/
abbrev AppQuotientCylModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

/-- The descended round shrinking-cylinder metric on the diagonal quotient. -/
noncomputable def appDiagonalCylinderMetric :
    SmoothRiemannianMetric AppQuotientCylModel AppDiagonalCyl :=
  DifferentialGeometry.Geometry.cylinderDiagonalQuotientMetric

/-- The descended round shrinking-cylinder metric on the untwisted antipodal quotient. -/
noncomputable def appAntipodalCylinderMetric :
    SmoothRiemannianMetric AppQuotientCylModel AppAntipodalCyl :=
  DifferentialGeometry.Geometry.cylinderAntipodalQuotientMetric

/-- A pointed tangent of a terminal kernel to the reflected cylinder, i.e. the shrinking cylinder
modulo the diagonal antipodal action.  The partial diffeomorphisms are defined on
`CylinderDiagonalQuotient` and converge to the descended round shrinking-cylinder metric
(`paper/generic-type-i.tex`, lines 28907--28918 and 29029--29047). -/
structure AppHasReflectedCylindricalTangent {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) where
  tau : ℕ → ℝ
  tau_pos : ∀ i, 0 < tau i
  tau_tendsto : Tendsto tau atTop (𝓝 0)
  x : ℕ → M
  φ : ℕ → PartialDiffeomorph AppQuotientCylModel AmbModel AppDiagonalCyl M ∞
  exhausts : ExhaustsByOpen (fun i => (φ i).source)
  base : AppDiagonalCyl
  base_mem : ∀ i, base ∈ (φ i).source
  base_map : ∀ i, φ i base = x i
  metric_limit : ∀ (Kc : Set AppDiagonalCyl), IsCompact Kc →
    ∀ A : ℝ, 0 < A → ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      Kc ⊆ (φ i).source ∧
        Nonempty (MetricComparisonOn
          (fun _ : ℝ => appDiagonalCylinderMetric)
          (fun s : ℝ => scaleMetric (tau i)⁻¹ (inv_pos.mpr (tau_pos i))
            (S.base.metric (T + s * tau i)))
          (φ i) Kc (Set.Icc (-A) 0) k η)

/-- A pointed tangent to the untwisted antipodal quotient `RP² × ℝ`, the second degree-two
cylindrical model of `cor:any-cyl-kernel` (paper line 29339). -/
structure AppHasAntipodalCylindricalTangent {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) where
  tau : ℕ → ℝ
  tau_pos : ∀ i, 0 < tau i
  tau_tendsto : Tendsto tau atTop (𝓝 0)
  x : ℕ → M
  φ : ℕ → PartialDiffeomorph AppQuotientCylModel AmbModel AppAntipodalCyl M ∞
  exhausts : ExhaustsByOpen (fun i => (φ i).source)
  base : AppAntipodalCyl
  base_mem : ∀ i, base ∈ (φ i).source
  base_map : ∀ i, φ i base = x i
  metric_limit : ∀ (Kc : Set AppAntipodalCyl), IsCompact Kc →
    ∀ A : ℝ, 0 < A → ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      Kc ⊆ (φ i).source ∧
        Nonempty (MetricComparisonOn
          (fun _ : ℝ => appAntipodalCylinderMetric)
          (fun s : ℝ => scaleMetric (tau i)⁻¹ (inv_pos.mpr (tau_pos i))
            (S.base.metric (T + s * tau i)))
          (φ i) Kc (Set.Icc (-A) 0) k η)

/-- The three cylindrical models of `cor:any-cyl-kernel` (paper line 29339): the ordinary
round cylinder, its untwisted antipodal quotient `RP² × ℝ`, and its diagonal quotient. -/
def AppCylindricalModelTangent {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (z : TerminalKernel (S := S) (K := K)) : Prop :=
  Nonempty (AppHasCylindricalTangent (M := M) S K z) ∨
    Nonempty (AppHasAntipodalCylindricalTangent (M := M) S K z) ∨
      Nonempty (AppHasReflectedCylindricalTangent (M := M) S K z)

/-- A degree-two cylindrical tangent: a pointed cylindrical tangent whose limiting entropy is
`-1`, the value of the degree-two cylinder among three-dimensional shrinkers. -/
def HasDegreeTwoCylindricalTangent {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (z : TerminalKernel (S := S) (K := K)) : Prop :=
  Nonempty (AppHasCylindricalTangent (M := M) S K z) ∧ terminalEntropyLimit z = -1

/-- A central projective plane in `M`, with a chosen generator of its fundamental group. -/
structure CentralProjectivePlane where
  P : Type u
  topP : TopologicalSpace P
  chartP : ChartedSpace (EuclideanSpace ℝ (Fin 2)) P
  smoothP : IsManifold (𝓡 2) ∞ P
  smoothP1 : IsManifold (𝓡 2) 1 P
  compactP : CompactSpace P
  t2P : T2Space P
  connectedP : ConnectedSpace P
  iota : P → M
  continuous_iota : Continuous iota
  locDiff : IsLocalDiffeomorph (𝓡 2) AmbModel ∞ iota
  injective : Function.Injective iota
  p₀ : P
  loop : FundamentalGroup P p₀

/-- The image in `M` of the generator of the central projective plane, as a class in
`π₁(M, x₀)`. -/
noncomputable def CentralProjectivePlane.ellClass (C : CentralProjectivePlane (M := M))
    (x₀ : M) (hx : C.iota C.p₀ = x₀) : FundamentalGroup M x₀ :=
  letI := C.topP
  letI := C.chartP
  letI := C.smoothP
  letI := C.smoothP1
  letI := C.t2P
  FundamentalGroup.mapOfEq ⟨C.iota, C.continuous_iota⟩ hx C.loop

/-- A double cover is a product over `U` when `π ⁻¹' U` is homeomorphic to `U × Bool` over
`U`. -/
def IsProductDoubleCoverOver {Mt : Type u} [TopologicalSpace Mt] (π : Mt → M)
    (U : Set M) : Prop :=
  ∃ e : π ⁻¹' U ≃ₜ U × Bool, ∀ x : π ⁻¹' U, (e x).1 = π x

/-- The data of `lem:unrolling-cover`: a degree-two cylindrical terminal kernel, the central
projective plane, its generator class, the character of the unrolling double cover, the cover
itself, the lifted terminal kernel, and the potential/entropy identities. -/
structure UnrollingCoverData (Mt : Type u) [TopologicalSpace Mt]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
    [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
    [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt] where
  T : ℝ
  hT : 0 < T
  S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)
  maximalTime_eq : maximalTime (S.base.metric 0) = ENNReal.ofReal T
  K : M → ℝ → M → ℝ → ℝ
  hS : IsClosedRicciFlowHeatKernel (I := AmbModel) (M := M) (S := S) (K := K)
  z : TerminalKernel (S := S) (K := K)
  degreeTwoTangent : HasDegreeTwoCylindricalTangent (M := M) z
  π : Mt → M
  smoothPi : ContMDiff AmbModel AmbModel ∞ π
  isCovering : IsCoveringMap π
  regular : IsRegularCover (M := M) π
  finiteDeck : Fintype (coveringDeckGroup π)
  twoSheet : @Fintype.card (coveringDeckGroup π) finiteDeck = 2
  productOver : ∀ y : M, ∃ U : Set M, U ∈ 𝓝 y ∧ IsProductDoubleCoverOver (M := M) π U
  St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)
  maximalTime_eq_t : maximalTime (St.base.metric 0) = ENNReal.ofReal T
  metric_lift : IsCoveringPullbackMetric (M := M) π S St
  Kt : Mt → ℝ → Mt → ℝ → ℝ
  kernel_lift : IsLiftedHeatKernel (M := M) π K Kt
  hSt : IsClosedRicciFlowHeatKernel (I := AmbModel) (M := Mt) (S := St) (K := Kt)
  zt : TerminalKernel (S := St) (K := Kt)
/-- Lemma `lem:unrolling-cover` (`paper/generic-type-i.tex`, lines 28598--28612). -/
def LemUnrollingCoverStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (Mt : Type u) [TopologicalSpace Mt]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
    [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
    [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt]
    (D : UnrollingCoverData (M := M) Mt),
      (∀ s : Set.Ico 0 D.T,
        D.z.measure s = terminalPushforward (M := M)
          GenericTypeI.instMeasurableSpace_genericTypeI D.π (D.zt.measure s)) ∧
      (∀ γ : coveringDeckGroup D.π, γ ≠ 1 → ∀ s : Set.Ico 0 D.T,
        D.zt.measure s = terminalDeckPushforward
          GenericTypeI.instMeasurableSpace_genericTypeI
          (fun (x : Mt) => γ • x) (D.zt.measure s)) ∧
      (∀ z' : TerminalKernel (S := D.St) (K := D.Kt),
        (∀ s : Set.Ico 0 D.T, D.z.measure s = terminalPushforward (M := M)
          GenericTypeI.instMeasurableSpace_genericTypeI D.π (z'.measure s)) →
        z' = D.zt) ∧
      (∀ s : ℝ, terminalKernelPotential (S := D.St) (K := D.Kt) D.zt s =
        fun x : Mt => terminalKernelPotential (S := D.S) (K := D.K) D.z s (D.π x) +
          Real.log 2) ∧
      (∀ θ : ℝ, terminalNashEntropy (S := D.St) (K := D.Kt) D.zt θ =
        terminalNashEntropy (S := D.S) (K := D.K) D.z θ + Real.log 2) ∧
      (∀ θ : ℝ, terminalWEntropy (S := D.St) (K := D.Kt) D.zt θ =
        terminalWEntropy (S := D.S) (K := D.K) D.z θ + Real.log 2) ∧
      (∀ s : ℝ, entropyDeficit (S := D.St) (K := D.Kt) D.zt s =
        entropyDeficit (S := D.S) (K := D.K) D.z s) ∧
      (∀ s : ℝ, solitonDefect (S := D.St) (K := D.Kt) D.zt s =
        solitonDefect (S := D.S) (K := D.K) D.z s) ∧
      terminalEntropyLimit D.zt = Real.log 2 - 1

/-- The unit three-sphere as the spatial manifold of the AIK solution. -/
abbrev Sph3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- An even warped-product representation of a metric on `S^3`: a smooth injective local
diffeomorphism from `R × S^2` whose pullback metric is `dl^2 + ψ(l)^2 g_{S^2(1)}`
(`paper/generic-type-i.tex`, lines 28908--28914). -/
structure EvenWarpedProductData
    (g : SmoothRiemannianMetric (𝓡 3) Sph3) (ψ : ℝ → ℝ) (L : ℝ) where
  Φ : ℝ × SpatialNeckSphere → Sph3
  cont : ContMDiff ((𝓘(ℝ, ℝ)).prod SurfModel) (𝓡 3) ∞ Φ
  locDiff : IsLocalDiffeomorphOn ((𝓘(ℝ, ℝ)).prod SurfModel) (𝓡 3) ∞ Φ
    {q : ℝ × SpatialNeckSphere | |q.1| < L}
  injective : Set.InjOn Φ {q : ℝ × SpatialNeckSphere | |q.1| < L}
  metric_eq : ∀ (q : ℝ × SpatialNeckSphere), |q.1| < L →
    ∀ (v w : TangentSpace ((𝓘(ℝ, ℝ)).prod SurfModel) q),
    g.inner (Φ q) (mfderiv ((𝓘(ℝ, ℝ)).prod SurfModel) (𝓡 3) Φ q v)
      (mfderiv ((𝓘(ℝ, ℝ)).prod SurfModel) (𝓡 3) Φ q w) =
      v.1 * w.1 + ψ q.1 ^ 2 *
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner q.2 v.2 w.2

/-- The antipodal quotient flow on `RP^3`: the quotient map is a local isometry at every time
(`paper/generic-type-i.tex`, lines 28917--28925). -/
def IsAntipodalQuotientFlow {T : ℝ} {hT : 0 < T}
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) Sph3)
    (Sq : SolutionOn (I := 𝓡 3) (M := RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))
      (RealTimeInterval.closedOpen 0 T hT)) : Prop :=
  ∀ t ∈ Set.Ico 0 T, ∀ (y : Sph3) (v w : TangentSpace (𝓡 3) y),
    (Sq.base.metric t).inner (realProjectiveSpaceQuotientMap y)
      (mfderiv (𝓡 3) (𝓡 3) realProjectiveSpaceQuotientMap y v)
      (mfderiv (𝓡 3) (𝓡 3) realProjectiveSpaceQuotientMap y w) = (g t).inner y v w

/-- The probability measure on a fixed past slice obtained from the heat kernel based at a
pole `(x,t)`. -/
noncomputable def poleKernelMeasure {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (x : M) (t : ℝ) (s : Set.Ico 0 T) : Measure M :=
  (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
    (I := AmbModel) (M := M) (S.base.metric s.1)).withDensity
      (fun y => ENNReal.ofReal (K x t y s.1))

/-- A terminal kernel is a limit of the heat kernels based at a pole sequence `(x i, t i)`
on every fixed past slice, tested against continuous functions. -/
def IsLimitOfPoleKernels {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (x : ℕ → M) (t : ℕ → ℝ)
    (z : TerminalKernel (S := S) (K := K)) : Prop :=
  ∀ s : Set.Ico 0 T, ∀ f : M → ℝ, Continuous f →
    Tendsto (fun i : ℕ => ∫ y, f y ∂(poleKernelMeasure (M := M) S K (x i) (t i) s))
      atTop (𝓝 (∫ y, f y ∂(z.measure s).toMeasure))

/-- The data of `prop:real-reflected`: an even `k=4` AIK solution, its two-sided trapping
hypothesis, the antipodal quotient flow, and the quotient heat kernel. The field
`aikTrapping` is the precise (but not fully formalized) hypothesis that the solution stays in
the AIK two-sided trapping region; it is the open item of the project brief (b), not a conclusion. -/
structure AikEvenTrappedData [ConnectedSpace (RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))] where
  g : ℝ → SmoothRiemannianMetric (𝓡 3) Sph3
  T : ℝ
  hT : 0 < T
  S : SolutionOn (I := 𝓡 3) (M := Sph3)
    (RealTimeInterval.closedOpen 0 T hT)
  isSolution : IsSolutionOn (I := 𝓡 3) (M := Sph3) S
  metric_eq : ∀ t ∈ Set.Ico 0 T, S.base.metric t = g t
  L : ℝ
  hL : 0 < L
  ψ : ℝ → ℝ → ℝ
  evenWarping : ∀ l : ℝ, ψ 0 (-l) = ψ 0 l
  psi_pos : ∀ t : ℝ, ∀ l : ℝ, |l| < L → 0 < ψ t l
  psi_zero_pos : ∀ t : ℝ, ψ t L = 0
  psi_zero_neg : ∀ t : ℝ, ψ t (-L) = 0
  warped : ∀ t ∈ Set.Ico 0 T, EvenWarpedProductData (g t) (ψ t) L
  Sq : SolutionOn (I := 𝓡 3) (M := RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))
    (RealTimeInterval.closedOpen 0 T hT)
  quotient : IsAntipodalQuotientFlow (T := T) (hT := hT) g Sq
  Kq : RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)) → ℝ →
    RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)) → ℝ → ℝ
  hKq : IsClosedRicciFlowHeatKernel (I := 𝓡 3)
    (M := RealProjectiveSpace (EuclideanSpace ℝ (Fin 4))) (S := Sq) (K := Kq)
  tipPole : ℕ → RealProjectiveSpace (EuclideanSpace ℝ (Fin 4))
  tipTime : ℕ → ℝ
  tipTime_mem : ∀ i, tipTime i ∈ Set.Ico 0 T
  tipTime_tendsto : Tendsto tipTime atTop (𝓝 T)
  tip_curvature : Tendsto (fun i =>
    curvatureNormAt (Sq.base.metric 0) (tipTime i) (tipPole i)) atTop atTop

/-- A concrete two-sided barrier condition for the AIK `k=4` profile: the warping function is
pinched between two positive multiples of `(T-t)^{1/2}` on the open collar. This records the
part of the AIK trapping estimates that is expressible without the full profile theory; the
remaining barrier inequalities are the open item. -/
def IsAikK4TrappingRegion [ConnectedSpace (RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))]
    (D : AikEvenTrappedData) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
    ∀ t ∈ Set.Ico 0 D.T, ∀ l : ℝ, |l| ≤ D.L / 2 →
      A * (D.T - t) ^ (1 / 2 : ℝ) ≤ D.ψ t l ∧
        D.ψ t l ≤ B * (D.T - t) ^ (1 / 2 : ℝ)

/-- Proposition `prop:real-reflected` (`paper/generic-type-i.tex`, lines 28907--28918), with
the open AIK trapping hypothesis.  The terminal tangent is the shrinking cylinder modulo the
diagonal antipodal action `(ω,x) ↦ (-ω,-x)`, encoded by
`AppHasReflectedCylindricalTangent` on DG's diagonal quotient `CylinderDiagonalQuotient`
(the quotient by `(ω,x) ↦ (-ω,-x)`, not the untwisted `RP² × ℝ` quotient); the entropy is the
degree-two value `-1`. -/
def PropRealReflectedStatement : Prop :=
  ∀ [ConnectedSpace (RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))]
    (D : AikEvenTrappedData),
    IsAikK4TrappingRegion D →
      maximalTime (D.S.base.metric 0) = ENNReal.ofReal D.T ∧
      maximalTime (D.Sq.base.metric 0) = ENNReal.ofReal D.T ∧
      HasBryantBlowUp (D.Sq.base.metric 0) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Set.Ico 0 D.T,
        c * (D.T - t) ^ (-(3 : ℝ) / 2) ≤ curvatureMax (D.Sq.base.metric 0) t ∧
        curvatureMax (D.Sq.base.metric 0) t ≤ C * (D.T - t) ^ (-(3 : ℝ) / 2)) ∧
      ∃ z : TerminalKernel (S := D.Sq) (K := D.Kq),
        IsLimitOfPoleKernels (M := RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))
          D.Sq D.Kq D.tipPole D.tipTime z ∧
        Nonempty (AppHasReflectedCylindricalTangent
          (M := RealProjectiveSpace (EuclideanSpace ℝ (Fin 4))) D.Sq D.Kq z) ∧
        terminalEntropyLimit z = -1

/-- The closed unit disk in `ℝ²`. -/
abbrev AppDClosedDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The boundary circle of the closed unit disk. -/
abbrev AppDBoundaryCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The point `(cos s, sin s)` of the boundary circle. -/
noncomputable def appDCirclePoint (s : ℝ) : AppDBoundaryCircle :=
  ⟨(!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  ⟩

/-- The boundary circle as a subset of the closed disk. -/
noncomputable def appDBoundaryToDisk (p : AppDBoundaryCircle) : AppDClosedDisk :=
  ⟨p.1, by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp : ‖p.1‖ = 1 := by
      rw [← dist_zero_right]
      exact p.2
    rw [hp]
  ⟩

/-- A continuous circle map has degree one when it admits a continuous angular lift
`θ` with `θ (s + 2π) = θ s + 2π` and `π (cos s, sin s) = (cos (θ s), sin (θ s))`. -/
def HasCircleDegreeOne (proj : AppDBoundaryCircle → AppDBoundaryCircle) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧
    (∀ s : ℝ, θ (s + 2 * Real.pi) = θ s + 2 * Real.pi) ∧
    ∀ s : ℝ, (proj (appDCirclePoint s) : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (θ s), Real.sin (θ s)]

/-- The parametrization `s ↦ (cos s, sin s)` really lies on the unit circle. -/
theorem appDCirclePoint_norm (s : ℝ) :
    ‖(appDCirclePoint s : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← dist_zero_right]
  exact (appDCirclePoint s).2

/-- The identity circle map has degree one, so `HasCircleDegreeOne` is not vacuous. -/
theorem hasCircleDegreeOne_id : HasCircleDegreeOne id := by
  refine ⟨fun s : ℝ => s, continuous_id, fun s => by ring, fun s => rfl⟩

/-- Normalize the lower-mode amplitude of boundary data to the unit circle. -/
noncomputable def appDNormalizedLowerMode
    (mode : AppDClosedDisk → ℝ → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (hR : 0 < R)
    (h : ∀ p : AppDBoundaryCircle, ‖mode (appDBoundaryToDisk p) 0‖ = R) :
    AppDBoundaryCircle → AppDBoundaryCircle :=
  fun p => ⟨R⁻¹ • mode (appDBoundaryToDisk p) 0, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), h p, inv_mul_cancel₀ (ne_of_gt hR)]
  ⟩

/-- The AIK `k = 4` formal profile in the parabolic region, with the free AIK coefficient
`b₄ e^{-τ}` retained as `b` (`AIK`, §3.4; `paper/generic-type-i.tex`, line 28930).  In
the coordinates `u = ψ / √(2(n-1)(T-t))`, `σ = l / √(T-t)` of `AIK` (3.1)--(3.3), the
`n = 2` (three-dimensional) formal solution is `u = 1 + b₄ e^{-τ} h₄(σ) + ...` with
`h₄(σ) = σ⁴ - 12σ² + 12`; the rescaled warping profile
`v = (T-t)^{-1/2} ψ = √2 u` therefore has cylinder value `√2`, and at `b = 1` this is
`√2 (1 + h₄(y))`. -/
noncomputable def aikK4FormalProfileWithCoeff (b : ℝ) (y : ℝ) : ℝ :=
  Real.sqrt 2 * (1 + b * (y ^ 4 - 12 * y ^ 2 + 12))

/-- The normalized AIK `k = 4` reference profile (`b = 1` in
`aikK4FormalProfileWithCoeff`).  Changing `b` adds a multiple of `h₄`, which is
`L²(dγ)`-orthogonal to the lower modes `h₀` and `h₂`, so the reference value of `b`
does not change `aikLowerModeAmplitude`. -/
noncomputable def aikK4FormalProfile (y : ℝ) : ℝ :=
  aikK4FormalProfileWithCoeff 1 y

/-- The rescaled warping profile `v(y) = scale⁻¹ ψ(scale y)` at `scale = √(T-t)`,
matching `v(τ,y) = (T-t)^{-1/2} ψ(t, y √(T-t))` (`AIK`, §3.4;
`paper/generic-type-i.tex`, line 28930). -/
noncomputable def aikK4RescaledProfile (ψ : ℝ → ℝ) (scale : ℝ) : ℝ → ℝ :=
  fun y => scale⁻¹ * ψ (scale * y)

/-- The part of the rescaled warping profile below the AIK `k = 4` formal profile:
`v - √2 (1 + h₄)`.  Its `h₀` and `h₂` components are the lower even Hermite modes of
`paper/generic-type-i.tex`, line 28930. -/
noncomputable def aikK4LowerProfile (ψ : ℝ → ℝ) (scale : ℝ) : ℝ → ℝ :=
  fun y => aikK4RescaledProfile ψ scale y - aikK4FormalProfile y

/-- The Gaussian-weighted Hermite projections of a profile `f` onto the lower even modes
`h₀(y) = 1` and `h₂(y) = y² - 2`, for the probability measure
`dγ = (4π)^{-1/2} e^{-y²/4} dy` of `DGExt/Analysis/Gaussian/Hermite.lean`
(`AIK`, (3.5)--(3.6); `paper/generic-type-i.tex`, line 28930).  The coordinates are the
orthogonal projection coefficients: `∫ h₀² dγ = 1` and `∫ h₂² dγ = 8`, so the second
coordinate is divided by `8`. -/
noncomputable def aikHermiteProjection (f : ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[∫ y, f y ∂rfGaussianMeasure,
     (∫ y, f y * (y ^ 2 - 2) ∂rfGaussianMeasure) / 8]

/-- The Hermite projection written literally as an integral against the density
`(4π)^{-1/2} e^{-y²/4}` of the Gaussian measure. -/
theorem aikHermiteProjection_eq_density (f : ℝ → ℝ) :
    aikHermiteProjection f =
      !₂[∫ y, f y * rfGaussianDensity y,
         (∫ y, f y * (y ^ 2 - 2) * rfGaussianDensity y) / 8] := by
  unfold aikHermiteProjection
  rw [integral_rfGaussian_eq_integral_density,
    integral_rfGaussian_eq_integral_density]

/-- The Hermite projection with the weight written out explicitly as
`(4π)^{-1/2} e^{-y²/4}`, the normalization requested by the packet and recorded in
`DGExt/Analysis/Gaussian/Hermite.lean`. -/
theorem aikHermiteProjection_eq_explicit (f : ℝ → ℝ) :
    aikHermiteProjection f =
      !₂[∫ y, f y * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4)),
         (∫ y, f y * (y ^ 2 - 2) *
            ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4))) / 8] := by
  rw [aikHermiteProjection_eq_density]
  rfl

/-- At zero coefficient the AIK `k = 4` formal profile is the cylinder profile `√2`
(`u = 1` in `AIK`, §3.4). -/
theorem aikK4FormalProfileWithCoeff_zero (y : ℝ) :
    aikK4FormalProfileWithCoeff 0 y = Real.sqrt 2 := by
  unfold aikK4FormalProfileWithCoeff
  ring

/-- The `k = 4` Hermite perturbation `h₄ = y⁴ - 12y² + 12` has zero projection onto the
lower modes `h₀` and `h₂`.  Hence changing the free AIK coefficient `b` in
`aikK4FormalProfileWithCoeff` does not change `aikLowerModeAmplitude`, as asserted in the
docstring of `aikK4FormalProfile`. -/
theorem aikHermiteProjection_h4 (c : ℝ) :
    aikHermiteProjection (fun y => c * (y ^ 4 - 12 * y ^ 2 + 12)) = 0 := by
  unfold aikHermiteProjection
  have h0 : (∫ y, c * (y ^ 4 - 12 * y ^ 2 + 12) ∂rfGaussianMeasure) = 0 := by
    have hfun : (fun y : ℝ => c * (y ^ 4 - 12 * y ^ 2 + 12)) =
        fun y => c * (rfHermite 4).eval y := by
      funext y
      rw [rfHermite_four]
      norm_num
    rw [hfun, integral_const_mul,
      integral_rfHermite_eq_zero_of_pos (by norm_num : 0 < 4)]
    ring
  have h2 : (∫ y, c * (y ^ 4 - 12 * y ^ 2 + 12) * (y ^ 2 - 2)
      ∂rfGaussianMeasure) = 0 := by
    have hfun : (fun y : ℝ => c * (y ^ 4 - 12 * y ^ 2 + 12) * (y ^ 2 - 2)) =
        fun y => c * ((rfHermite 2).eval y * (rfHermite 4).eval y) := by
      funext y
      rw [rfHermite_four, rfHermite_two]
      norm_num
      ring
    rw [hfun]
    rw [show (fun y : ℝ => c * ((rfHermite 2).eval y * (rfHermite 4).eval y)) =
        fun y => c * ((rfHermite 4).eval y * (rfHermite 2).eval y) by
      funext y
      ring]
    rw [integral_const_mul, integral_rfHermite_mul_rfGaussian]
    norm_num
  rw [h0, h2]
  simp

/-- The lower even Hermite amplitudes `(a₀, a₂)` of the warping profile `ψ` at scale
`scale = √(T-t)`: the literal Gaussian-weighted Hermite projections of
`aikK4LowerProfile ψ scale` onto `h₀ = 1` and `h₂ = y² - 2` (`AIK`, §3.4;
`paper/generic-type-i.tex`, line 28930).  These amplitudes are computed from `ψ`, not
chosen freely. -/
noncomputable def aikLowerModeAmplitude (ψ : ℝ → ℝ) (scale : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  aikHermiteProjection (aikK4LowerProfile ψ scale)

/-- The lower-mode amplitude of the disk point `p` at time `t`, with scale
`√(T_flow p - t)` and warping profile `ψ p t`. -/
noncomputable def aikDiskLowerMode (ψ : AppDClosedDisk → ℝ → ℝ → ℝ)
    (T_flow : AppDClosedDisk → ℝ) (p : AppDClosedDisk) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  aikLowerModeAmplitude (ψ p t) (Real.sqrt (T_flow p - t))

/-- The AIK `k = 4` formal profile is the image of the monic Hermite polynomial
`h₄ = rfHermite 4` under the rescaled coordinate. -/
theorem aikK4FormalProfile_eq (y : ℝ) :
    aikK4FormalProfile y = Real.sqrt 2 * (1 + (rfHermite 4).eval y) := by
  rw [rfHermite_four]
  unfold aikK4FormalProfile aikK4FormalProfileWithCoeff
  norm_num

/-- The AIK `k = 4` formal profile is even, as used for the equatorial symmetry of the
even trapped solution (`paper/generic-type-i.tex`, lines 28920--28925). -/
theorem aikK4FormalProfile_even (y : ℝ) :
    aikK4FormalProfile (-y) = aikK4FormalProfile y := by
  unfold aikK4FormalProfile aikK4FormalProfileWithCoeff
  ring

/-- A warping profile that equals the AIK `k = 4` formal profile has zero lower-mode
amplitude: the projection is not vacuous and removes exactly the cylinder and `h₄`
components. -/
theorem aikLowerModeAmplitude_formalProfile {scale : ℝ} (hscale : scale ≠ 0) :
    aikLowerModeAmplitude (fun l => scale * aikK4FormalProfile (l / scale)) scale = 0 := by
  unfold aikLowerModeAmplitude aikHermiteProjection aikK4LowerProfile aikK4RescaledProfile
  have h : ∀ y : ℝ, scale⁻¹ * (scale * aikK4FormalProfile (scale * y / scale)) -
      aikK4FormalProfile y = 0 := by
    intro y
    field_simp [hscale]
    ring
  simp only [h]
  simp

/-- The closed-disk even `k = 4` trapping data of the paragraph "The even trapping problem"
(`paper/generic-type-i.tex`, lines 28920--28945).  A point `p` of the disk carries an even
initial warping profile `ψ₀ p` and initial metric `g₀ p`, an even warping flow `ψ p t` with
existence horizon `T_flow p` and meridional half-length `L_flow p t`, one set of AIK
trapping constants whose strict intermediate and tip barriers and central `C¹` bound hold
on the whole disk up to the lower-mode exit, a transverse lower-mode exit with degree-one
normalized boundary projection, and the consequence that a datum which never exits yields
an even trapped solution.  The lower-mode amplitudes are not free fields: at every disk
point and time they are the Gaussian-weighted Hermite projections
`aikDiskLowerMode ψ T_flow p t` of the warping profile (`AIK`, §3.4;
`paper/generic-type-i.tex`, line 28930). -/
structure AikEvenK4TrappingDisk
    [ConnectedSpace (RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))] where
  /-- The even initial warping profile, in meridional arclength. -/
  ψ₀ : AppDClosedDisk → ℝ → ℝ
  even_ψ₀ : ∀ (p : AppDClosedDisk) (l : ℝ), ψ₀ p (-l) = ψ₀ p l
  continuous_ψ₀ : Continuous (fun q : AppDClosedDisk × ℝ => ψ₀ q.1 q.2)
  /-- The initial metric on `S³`. -/
  g₀ : AppDClosedDisk → SmoothRiemannianMetric (𝓡 3) Sph3
  continuous_g₀ : ∀ (x : Sph3) (v w : TangentSpace (𝓡 3) x),
    Continuous (fun p : AppDClosedDisk => (g₀ p).inner x v w)
  /-- The maximal flow of the initial metric. -/
  flow : AppDClosedDisk → ℝ → SmoothRiemannianMetric (𝓡 3) Sph3
  flow_eq_maximal : ∀ (p : AppDClosedDisk) (t : ℝ), 0 ≤ t →
    ENNReal.ofReal t < maximalTime (g₀ p) → flow p t = maximalFlowMetric (g₀ p) t
  /-- The flow starts at the initial metric. -/
  flow_zero : ∀ p : AppDClosedDisk, flow p 0 = g₀ p
  /-- The existence horizon of the even warping flow. -/
  T_flow : AppDClosedDisk → ℝ
  hT_flow : ∀ p : AppDClosedDisk, 0 < T_flow p
  T_flow_le_maximal : ∀ p : AppDClosedDisk,
    ENNReal.ofReal (T_flow p) ≤ maximalTime (g₀ p)
  /-- The even warping flow of the disk point. -/
  ψ : AppDClosedDisk → ℝ → ℝ → ℝ
  even_ψ : ∀ (p : AppDClosedDisk) (t l : ℝ), ψ p t (-l) = ψ p t l
  /-- The warping flow is continuous on its existence domain. -/
  continuous_ψ : ContinuousOn
    (fun q : AppDClosedDisk × ℝ × ℝ => ψ q.1 q.2.1 q.2.2)
    {q : AppDClosedDisk × ℝ × ℝ | 0 ≤ q.2.1 ∧ q.2.1 < T_flow q.1}
  /-- The warping flow starts at the even initial profile `ψ₀ p`. -/
  psi_zero : ∀ (p : AppDClosedDisk) (l : ℝ), ψ p 0 l = ψ₀ p l
  /-- The meridional half-length at time `t`; it is positive on the interval on which
  the barriers are asserted. -/
  L_flow : AppDClosedDisk → ℝ → ℝ
  /-- One common intermediate-barrier lower constant. -/
  c_int : ℝ
  /-- One common intermediate-barrier upper constant. -/
  C_int : ℝ
  /-- One common tip-barrier lower constant. -/
  c_tip : ℝ
  /-- One common tip-barrier upper constant. -/
  C_tip : ℝ
  /-- One common central `C¹` bound. -/
  C_c1 : ℝ
  /-- One common lower-mode exit radius. -/
  R_mode : ℝ
  c_int_pos : 0 < c_int
  c_int_lt_C_int : c_int < C_int
  C_int_pos : 0 < C_int
  c_tip_pos : 0 < c_tip
  c_tip_lt_C_tip : c_tip < C_tip
  C_tip_pos : 0 < C_tip
  C_c1_pos : 0 < C_c1
  R_mode_pos : 0 < R_mode
  /-- The time of transverse lower-mode exit. -/
  exitTime : AppDClosedDisk → ℝ
  /-- Whether the datum exits through the lower-mode boundary in finite time. -/
  exits : AppDClosedDisk → Prop
  /-- The half-length is positive on the interval on which the barriers are required:
  up to the exit time for an exiting datum, and up to the horizon otherwise. -/
  L_flow_pos : ∀ (p : AppDClosedDisk) (t : ℝ), 0 ≤ t → t < T_flow p →
    (exits p → t ≤ exitTime p) → 0 < L_flow p t
  /-- The warped-product representation of the metric flow at every time before the
  horizon. -/
  warped : ∀ (p : AppDClosedDisk) (t : ℝ), 0 ≤ t → t < T_flow p →
    EvenWarpedProductData (flow p t) (ψ p t) (L_flow p t)
  /-- The exit time is a genuine time before the horizon at which the lower-mode
  amplitude reaches the common exit radius. -/
  exit_spec : ∀ p : AppDClosedDisk, exits p →
    0 ≤ exitTime p ∧ exitTime p < T_flow p ∧
      ‖aikDiskLowerMode ψ T_flow p (exitTime p)‖ = R_mode
  /-- The lower-mode boundary crossing is unique before the horizon. -/
  exit_unique : ∀ (p : AppDClosedDisk) (t : ℝ), exits p → 0 ≤ t →
    t < T_flow p → ‖aikDiskLowerMode ψ T_flow p t‖ = R_mode → t = exitTime p
  /-- Before the exit time the lower-mode amplitude stays strictly inside the boundary;
  the only possible exit is transverse across that boundary. -/
  mode_inside : ∀ (p : AppDClosedDisk) (t : ℝ), 0 ≤ t →
    t < T_flow p → (exits p → t < exitTime p) →
      ‖aikDiskLowerMode ψ T_flow p t‖ < R_mode
  /-- The exit is transverse: the squared lower-mode radius has a strictly positive
  derivative at the exit time. -/
  exit_transverse : ∀ p : AppDClosedDisk, exits p →
    ∃ r : ℝ, 0 < r ∧
      HasDerivAt (fun t : ℝ => ‖aikDiskLowerMode ψ T_flow p t‖ ^ 2) r (exitTime p)
  /-- Every boundary datum exits immediately, at time zero. -/
  boundary_exits : ∀ p : AppDBoundaryCircle,
    exits (appDBoundaryToDisk p) ∧ exitTime (appDBoundaryToDisk p) = 0
  /-- The lower-mode amplitude of every boundary datum has the exit radius at time zero. -/
  boundary_norm : ∀ p : AppDBoundaryCircle,
    ‖aikDiskLowerMode ψ T_flow (appDBoundaryToDisk p) 0‖ = R_mode
  /-- The normalized lower-mode projection on the initial boundary circle has degree one,
  as in `paper/generic-type-i.tex`, lines 28935--28943. -/
  degree_one : HasCircleDegreeOne
    (appDNormalizedLowerMode (fun p t => aikDiskLowerMode ψ T_flow p t)
      R_mode R_mode_pos boundary_norm)
  /-- The strict two-sided AIK intermediate barrier, stated directly on the warping profile
  up to the exit time (`AIK`, §3.4; `paper/generic-type-i.tex`, lines 28930--28933). -/
  intermediate_barrier : ∀ (p : AppDClosedDisk) (t : ℝ), 0 ≤ t →
    t < T_flow p → (exits p → t ≤ exitTime p) → ∀ l : ℝ,
      |l| ≤ L_flow p t / 2 →
        c_int * Real.sqrt (T_flow p - t) < ψ p t l ∧
        ψ p t l < C_int * Real.sqrt (T_flow p - t)
  /-- The strict two-sided AIK tip barrier, stated directly on the warping profile up to
  the exit time (`AIK`, §3.4; `paper/generic-type-i.tex`, lines 28930--28933). -/
  tip_barrier : ∀ (p : AppDClosedDisk) (t : ℝ), 0 ≤ t →
    t < T_flow p → (exits p → t ≤ exitTime p) → ∀ l : ℝ,
      L_flow p t / 2 ≤ |l| → |l| < L_flow p t →
        c_tip * Real.sqrt (L_flow p t - |l|) < ψ p t l ∧
        ψ p t l < C_tip * Real.sqrt (L_flow p t - |l|)
  /-- The common central `C¹` bound on the warping profile up to the exit time
  (`paper/generic-type-i.tex`, lines 28930--28933). -/
  central_c1 : ∀ (p : AppDClosedDisk) (t : ℝ), 0 ≤ t →
    t < T_flow p → (exits p → t ≤ exitTime p) → ∀ l : ℝ,
      |l| ≤ L_flow p t / 4 →
        |ψ p t l| ≤ C_c1 ∧
        |deriv (fun l' : ℝ => ψ p t l') l| ≤ C_c1
  /-- A datum that never exits yields an even trapped solution with the prescribed initial
  warping profile and metric, lying in a single AIK `k = 4` trapping region.  This is the
  only place where `AikEvenTrappedData` is required; exiting data need not carry trapped
  solution data (`paper/generic-type-i.tex`, lines 28940--28945). -/
  non_exiting_trapped : ∀ p : AppDClosedDisk, ¬ exits p →
    ∃ D : AikEvenTrappedData,
      (∀ l : ℝ, D.ψ 0 l = ψ₀ p l) ∧ D.g 0 = g₀ p ∧ IsAikK4TrappingRegion D


section AppDDiskVerification

variable [ConnectedSpace (RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))]

/-- The open closed-disk even-trapping verification of `paper/generic-type-i.tex`, lines
28920--28945.  It is the existence of one continuous closed disk of even `k = 4` initial
data with the simultaneous strict intermediate/tip barriers, central `C¹` bound, transverse
lower-mode exit and degree-one boundary projection described above.  This is the outstanding
verification of the manuscript, left open (status `O` in `the project notes`), and is kept
separate from the conditional quotient statement `PropRealReflectedStatement`. -/
def AppDEvenTrappingDiskVerificationStatement : Prop :=
  Nonempty AikEvenK4TrappingDisk

end AppDDiskVerification

/-- A sequence of poles `(x i, t i)` with curvature scales `Q i → ∞` violating the Type I
bound at the finite singular time `T` (`paper/generic-type-i.tex`, lines 28809--28850). -/
def HasTypeIIPoleViolation {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (Q : ℕ → ℝ) : Prop :=
  Tendsto t atTop (𝓝 T) ∧ Tendsto Q atTop atTop ∧
    Tendsto (fun i : ℕ => (T - t i) * Q i) atTop atTop ∧
    ∀ i : ℕ, 0 ≤ t i ∧ t i < T ∧ 0 < Q i ∧
      Q i = curvatureNormAt (S.base.metric 0) (t i) (x i)

/-- A closed Ricci flow normalized to lifespan one, with its heat kernel. -/
structure UnitFlowKernel (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] where
  S : SolutionOn (I := AmbModel) (M := M)
    (RealTimeInterval.closedOpen 0 1 (by norm_num))
  K : M → ℝ → M → ℝ → ℝ
  hS : IsClosedRicciFlowHeatKernel (I := AmbModel) (M := M) (S := S) (K := K)
  maximalTime_eq : maximalTime (S.base.metric 0) = ENNReal.ofReal 1
  hasTypeII : HasTypeIISingularity (S.base.metric 0)

/-- The open uniform-rate assertion at the hypertarget `unmarked-rate`
(`paper/generic-type-i.tex`, lines 28809--28850), in the normalized-lifespan setting `T = 1`
and with the Type II pole hypothesis. -/
def UnmarkedRateStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (F : ℕ → UnitFlowKernel M)
    (z : ∀ i, TerminalKernel (S := (F i).S) (K := (F i).K)),
    (∀ i, HasDegreeTwoCylindricalTangent (M := M) (z i)) →
    ∀ (x : ∀ i, ℕ → M) (t : ∀ i, ℕ → ℝ) (Q : ∀ i, ℕ → ℝ),
      (∀ i, HasTypeIIPoleViolation (M := M) (T := 1) (hT := by norm_num)
        (F i).S (x i) (t i) (Q i)) →
      (∀ i, IsLimitOfPoleKernels (M := M) (T := 1) (hT := by norm_num)
        (F i).S (F i).K (x i) (t i) (z i)) →
      ∃ p C S0 : ℝ, 0 < p ∧ 0 < C ∧ 0 < S0 ∧
        ∀ i : ℕ, ∀ s : ℝ, S0 ≤ s →
          entropyDeficit (S := (F i).S) (K := (F i).K) (z i) s ≤ C * s ^ (-p)

end AppendixD

/-! ## Appendix E: spectral collars, mixed kernels, and limiting energy -/

section AppendixE

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

abbrev AppCyl := SpatialNeckCylinder

local instance appLocalInst5 : MeasurableSpace AppCyl :=
  DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1

/-- The round product metric `\bar g = dx² + g_S`, `g_S = 2g_{S²(1)}`, on the cylinder
(`paper/generic-type-i.tex`, line 29123). -/
noncomputable def appCylMetric : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl :=
  scalarOneShrinkingCylinderMetric 0 (by norm_num)

/-- The volume measure of the round product cylinder. -/
noncomputable def cylVolume : Measure AppCyl :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
    (I := SpatialNeckCylinderModel) (M := AppCyl) appCylMetric

/-- The axial reflection `(x,p) ↦ (-x,-p)` on the cylinder (`paper/generic-type-i.tex`, line
29211). -/
def cylReflection (q : AppCyl) : AppCyl := (-q.1, -q.2)

/-- The drift Laplacian `Δ_f u = Δu - ⟨∇f,∇u⟩` on the round cylinder. -/
noncomputable def cylDriftLaplacian (f u : AppCyl → ℝ) (x : AppCyl) : ℝ :=
  laplacian (I := SpatialNeckCylinderModel)
      (DifferentialGeometry.Geometry.Curvature.metricCov (I := SpatialNeckCylinderModel)
        appCylMetric) appCylMetric u x -
    appCylMetric.inner x (gradFun (I := SpatialNeckCylinderModel) appCylMetric f x)
      (gradFun (I := SpatialNeckCylinderModel) appCylMetric u x)

/-- The squared norm of the Hessian of `u` on the round cylinder. -/
noncomputable def cylHessianNormSq (u : AppCyl → ℝ) (x : AppCyl) : ℝ :=
  Tensor0SBundle.normSq0S (I := SpatialNeckCylinderModel) appCylMetric x 2
    (hessianTensorAt (I := SpatialNeckCylinderModel) (M := AppCyl) appCylMetric u x)

/-- The soliton defect norm of `f` for an arbitrary metric `g` on the cylinder. -/
noncomputable def defectNormSqOf (g : SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl)
    (f : AppCyl → ℝ) (x : AppCyl) : ℝ :=
  Tensor0SBundle.normSq0S (I := SpatialNeckCylinderModel) g x 2
    ((1 / 2 : ℝ) • DifferentialGeometry.Geometry.Operator.metricTensor0S
        (I := SpatialNeckCylinderModel) (M := AppCyl) g x -
      DifferentialGeometry.Geometry.Curvature.metricRicciAt (I := SpatialNeckCylinderModel)
        (M := AppCyl) g x -
      hessianTensorAt (I := SpatialNeckCylinderModel) (M := AppCyl) g f x)

/-- The shrinking-cylinder metric `g(-θ) = dx² + θ g_S` at backward time `θ > 0`. -/
noncomputable def shrinkingCylMetric (θ : ℝ) (hθ : 0 < θ) :
    SmoothRiemannianMetric SpatialNeckCylinderModel AppCyl :=
  scalarOneShrinkingCylinderMetric (1 - θ) (by linarith)

/-- The volume measure of the shrinking cylinder at backward time `θ`. -/
noncomputable def shrinkingCylVolume (θ : ℝ) (hθ : 0 < θ) : Measure AppCyl :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
    (I := SpatialNeckCylinderModel) (M := AppCyl) (shrinkingCylMetric θ hθ)

/-- The squared norm of the soliton defect `Φ = \bar g/2 - Ric(\bar g) - ∇² f` of `f` on the
round cylinder. -/
noncomputable def cylDefectNormSq (f : AppCyl → ℝ) (x : AppCyl) : ℝ :=
  defectNormSqOf appCylMetric f x

/-- The probability density `(4π)^{-3/2} e^{-f} dV` on the round cylinder. -/
noncomputable def cylWeightedDensity (f : AppCyl → ℝ) (x : AppCyl) : ℝ :=
  (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(f x))

/-- The scalar potential `φ = x²/4 - f` whose Hessian is the soliton defect of `f`
(`paper/generic-type-i.tex`, line 29169: `Φ_L = (1/2)ḡ - Ric(ḡ) - ∇² f_L`; on the round
cylinder `(1/2)ḡ - Ric(ḡ) = ∇²(x²/4)`). -/
noncomputable def collarPotential (f : AppCyl → ℝ) (q : AppCyl) : ℝ :=
  q.2 ^ 2 / 4 - f q

/-- The smooth `(0,2)`-tensor field `Φ = (1/2)ḡ - Ric(ḡ) - ∇²f`, realized as the Hessian
`∇²φ` of `φ = x²/4 - f`. This is the defect tensor whose iterated covariant derivatives are
estimated in the `C^k` defect bound of `paper/generic-type-i.tex`, line 29169. -/
noncomputable def collarDefectField (f : AppCyl → ℝ)
    (hf : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ f) :
    DifferentialGeometry.Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
      (I := SpatialNeckCylinderModel) (M := AppCyl) (n := (∞ : WithTop ℕ∞)) 2 :=
  CheegerGromovCompactness.iterCov (I := SpatialNeckCylinderModel) appCylMetric 0
    (DifferentialGeometry.Tensor0SBundle.Tensor0SField.fromScalarField (𝕜 := ℝ)
      (I := SpatialNeckCylinderModel) (M := AppCyl)
      (n := (∞ : WithTop ℕ∞)) (collarPotential f) (by
        unfold collarPotential
        exact ((contMDiff_snd.pow 2).div_const 4).sub hf)) 2

/-- The squared `C^k` norm of the soliton defect at `x`: the squared norm of the `k`-th
iterated covariant derivative of the `(0,2)` defect tensor `Φ`, evaluated in the round metric
`ḡ` with `Tensor0SBundle.normSq0S`. -/
noncomputable def collarDefectCNormSq (f : AppCyl → ℝ)
    (hf : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ f) (k : ℕ) (x : AppCyl) : ℝ :=
  Tensor0SBundle.normSq0S (I := SpatialNeckCylinderModel) appCylMetric x (2 + k)
    (CheegerGromovCompactness.iterCov (I := SpatialNeckCylinderModel) appCylMetric 2
      (collarDefectField f hf) k x)

/-- The weighted probability measure `dν_f = (4π)^{-3/2} e^{-f} dV_{ḡ}` of the spectral
collar. -/
noncomputable def cylWeightedMeasure (f : AppCyl → ℝ) : Measure AppCyl :=
  cylVolume.withDensity (fun x => ENNReal.ofReal (cylWeightedDensity f x))

/-- Proposition `prop:spectral-collar` (`paper/generic-type-i.tex`, lines 29166--29175):
for every `0 < δ < 1/32` there are constants `C, c, a, b > 0` and, for each `k`, a constant
`C_k > 0` such that for all sufficiently large `L` there are a smooth even potential `f_L` and
a smooth odd axial function `u_L` on the round cylinder with total mass one,
`Δ_{f_L} u_L = -u_L/2`, `u_L = x` off the collar `{L < |x| < L+1}`, defect supported in that
collar, the stated Gaussian energy and pointwise Hessian bounds, the all-orders covariant
derivative bound `‖Φ_L‖_{C^k} ≤ C_k (1+L) e^{-δL²}` of line 29169, the `L²(dν_L)` norm
bounded above and away from zero, and the spectral assertion of line 29174: on the product
cover `u_L` spans the first positive eigenspace of `-Δ_{f_L}` (every nonzero smooth
`L²(dν_L)` eigenfunction with positive eigenvalue `μ` either has `μ = 1/2` and is a scalar
multiple of `u_L`, or has `μ > 1/2`). -/
def PropSpectralCollarStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 32 →
    ∃ (C c a b : ℝ) (Ck : ℕ → ℝ),
      0 < C ∧ 0 < c ∧ 0 < a ∧ 0 < b ∧ (∀ k : ℕ, 0 < Ck k) ∧
      ∀ᶠ L in Filter.atTop,
        ∃ (f u : AppCyl → ℝ) (hf : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ f),
          ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u ∧
          (∀ x, f (cylReflection x) = f x) ∧
          (∀ x, u (cylReflection x) = - u x) ∧
          (∫ x, cylWeightedDensity f x ∂cylVolume = 1) ∧
          (∀ x, cylDriftLaplacian f u x = - u x / 2) ∧
          (∀ (p q : SpatialNeckSphere) (z : ℝ), u (p, z) = u (q, z)) ∧
          (∀ x, |x.2| ≤ L → u x = x.2) ∧
          (∀ x, L + 1 ≤ |x.2| → u x = x.2) ∧
          (a ≤ ∫ x, (u x) ^ 2 ∂(cylWeightedMeasure f) ∧
            ∫ x, (u x) ^ 2 ∂(cylWeightedMeasure f) ≤ b) ∧
          (∀ x, cylDefectNormSq f x ≠ 0 → L < |x.2| ∧ |x.2| < L + 1) ∧
          (∫ x, (cylHessianNormSq u x + cylDefectNormSq f x) *
              cylWeightedDensity f x ∂cylVolume ≤
            C * (1 + L) ^ 2 * Real.exp (-(1 / 4 + 2 * δ) * L ^ 2)) ∧
          (∃ x : AppCyl, L < |x.2| ∧ |x.2| < L + 1 ∧
            c * Real.exp (-(δ * L ^ 2)) ≤ Real.sqrt (cylHessianNormSq u x)) ∧
          (∀ (k : ℕ) (x : AppCyl),
            Real.sqrt (collarDefectCNormSq f hf k x) ≤
              Ck k * (1 + L) * Real.exp (-(δ * L ^ 2))) ∧
          (∀ (v : AppCyl → ℝ) (μ : ℝ),
            ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ v →
            Integrable (fun x => (v x) ^ 2) (cylWeightedMeasure f) →
            v ≠ 0 →
            0 < μ →
            (∀ x, cylDriftLaplacian f v x = - μ * v x) →
            (μ = 1 / 2 ∧ ∃ c₀ : ℝ, ∀ x, v x = c₀ * u x) ∨ 1 / 2 < μ)

/-- The two-point axial density of the mixed kernel example
(`paper/generic-type-i.tex`, lines 29240--29248): with `p = e^{-(1/4+δ)L²}`,
`K_θ(x) = (1-p)G_θ(x) + (p/2)G_θ(x-L) + (p/2)G_θ(x+L)` (the reflected case) and the
density is `K_θ/(8πθ)` relative to `dV_{g(-θ)}` (the sphere factor has area `8πθ`). -/
noncomputable def mixedDensity (δ : ℝ) (L θ : ℝ) (x : AppCyl) : ℝ :=
  let p : ℝ := Real.exp (-(1 / 4 + δ) * L ^ 2)
  let G : ℝ → ℝ := fun y => (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(y ^ 2) / (4 * θ))
  ((1 - p) * G x.2 + (p / 2) * G (x.2 - L) + (p / 2) * G (x.2 + L)) /
    (8 * Real.pi * θ)

/-- The conjugate heat probability measure of the mixed kernel. -/
noncomputable def mixedMeasure (δ L θ : ℝ) : Measure AppCyl :=
  if hθ : 0 < θ then
    (shrinkingCylVolume θ hθ).withDensity
      (fun x => ENNReal.ofReal (mixedDensity δ L θ x))
  else 0

/-- The defect of the mixed-kernel potential with the paper's rescaling
`g(-θ)/(2θ) - Ric(g(-θ)) - ∇² f`, obtained by scaling the metric by `1/θ` (which leaves the
Levi-Civita connection, Ricci tensor and Hessian unchanged). -/
noncomputable def mixedDefectNormSq (θ : ℝ) (hθ : 0 < θ) (f : AppCyl → ℝ) (x : AppCyl) : ℝ :=
  defectNormSqOf (scaleMetric (θ⁻¹) (inv_pos.mpr hθ) (shrinkingCylMetric θ hθ)) f x

/-- The entropy dissipation `D_L` of the mixed kernel
(`paper/generic-type-i.tex`, lines 29237--29244), written with the density `e^{-f}` relative to
`dV_{g(-θ)}` and the potential `f_θ = -log K_θ`. -/
noncomputable def mixedDissipation (δ : ℝ) (L : ℝ) : ℝ :=
  ∫ θ in (1 / 2 : ℝ)..2, 2 * θ *
    ∫ x, (if hθ : 0 < θ then
        mixedDefectNormSq θ hθ
          (fun y => - Real.log (mixedDensity δ L θ y)) x else 0)
      ∂(mixedMeasure δ L θ)

/-- Weights `1 - p_L, p_L/2, p_L/2` of the reflected three-point terminal mixture, with
`p_L = e^{-(1/4+δ)L²}` (`paper/generic-type-i.tex`, lines 29256--29258). -/
noncomputable def mixedWeights (δ L : ℝ) : Fin 3 → ℝ
  | 0 => 1 - Real.exp (-(1 / 4 + δ) * L ^ 2)
  | 1 => Real.exp (-(1 / 4 + δ) * L ^ 2) / 2
  | 2 => Real.exp (-(1 / 4 + δ) * L ^ 2) / 2

/-- Centers `0, L, -L` of the reflected three-point terminal mixture. -/
def mixedCenters (L : ℝ) : Fin 3 → ℝ
  | 0 => 0
  | 1 => L
  | 2 => -L

/-- The open slab neighborhood `S² × (-2, L+2)` of the slab `S² × [0,L]` (for `L ≥ 0`) on
which the splitting obstruction of `prop:mixed-kernel` is tested. -/
def mixedSlab (L : ℝ) : Set AppCyl := Set.univ ×ˢ Set.Ioo (-2 : ℝ) (L + 2)

/-- A splitting function that is smooth on the open slab neighborhood `S² × (-2, L+2)`.
This is the "smooth function on `[0,L] × S²`" of `paper/generic-type-i.tex`, line 29246,
formulated on an open neighborhood so that it can be restricted from the whole cylinder. -/
def mixedSlabSmooth (L : ℝ) (u : ℝ → ℝ → SpatialNeckSphere → ℝ) : Prop :=
  ContMDiffOn SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ (fun q : AppCyl => u L q.2 q.1)
    (mixedSlab L)

/-- The pointwise splitting inequality `eq:mixed-splitting` of
`paper/generic-type-i.tex`, line 29247, at `θ = 1`, with error `e_L`. -/
def mixedSplittingInequality (δ L eL : ℝ)
    (u : ℝ → ℝ → SpatialNeckSphere → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ p : SpatialNeckSphere,
    |appCylMetric.inner (p, x)
        (gradFun (I := SpatialNeckCylinderModel) appCylMetric
          (fun q : AppCyl => u L q.2 q.1) (p, x))
        (gradFun (I := SpatialNeckCylinderModel) appCylMetric
          (fun q : AppCyl => u L q.2 q.1) (p, x)) - 1| +
      Real.sqrt (cylHessianNormSq (fun q : AppCyl => u L q.2 q.1) (p, x)) +
      |2 * appCylMetric.inner (p, x)
          (gradFun (I := SpatialNeckCylinderModel) appCylMetric
            (fun q : AppCyl => - Real.log (mixedDensity δ L 1 q)) (p, x))
          (gradFun (I := SpatialNeckCylinderModel) appCylMetric
            (fun q : AppCyl => u L q.2 q.1) (p, x)) - u L x p| ≤ eL

/-- Proposition `prop:mixed-kernel` (`paper/generic-type-i.tex`, lines 29236--29252): for every
`0 < δ < 1/32` there is `C > 0` such that the reflected three-point mixture of conjugate heat
kernels has the following properties. Its entropy dissipation is at most
`C L⁴ e^{-(1/4+δ)L²}`; every density `k_θ = mixedDensity δ L θ` is smooth and positive for
`θ > 0`, has unit mass, is invariant under `(x,p) ↦ (-x,-p)`, and solves the conjugate heat
equation `∂_θ k = Δ_{g(-θ)} k - R_{g(-θ)} k`; its terminal axial marginals converge weakly as
`θ ↓ 0` to `(1-p_L)δ_0 + (p_L/2)δ_L + (p_L/2)δ_{-L}`; the terminal axial variance is positive
for every `L > 0`; and for every error sequence `e_L = o(L⁻¹ e^{-δL²})`, for all sufficiently
large `L` no splitting function smooth on the slab `S² × [0,L]` satisfies the pointwise
inequality `eq:mixed-splitting` with error `e_L`. -/
def PropMixedKernelStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 32 →
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ L in Filter.atTop,
        mixedDissipation δ L ≤ C * L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2)) ∧
      (∀ (L : ℝ) (p : SpatialNeckSphere),
        ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => mixedDensity δ L z.1 (p, z.2))
          (Set.Ioi 0 ×ˢ Set.univ)) ∧
      (∀ (L θ : ℝ) (hθ : 0 < θ), ∀ q : AppCyl,
        HasDerivAt (fun θ' : ℝ => mixedDensity δ L θ' q)
          (DifferentialGeometry.Geometry.Operator.laplacian
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection
                (shrinkingCylMetric θ hθ))
              (shrinkingCylMetric θ hθ) (mixedDensity δ L θ) q -
            DifferentialGeometry.Geometry.Curvature.metricScalarAt
              (shrinkingCylMetric θ hθ) q * mixedDensity δ L θ q) θ) ∧
      (∀ (L θ : ℝ) (_hθ : 0 < θ), ∀ q : AppCyl, 0 < mixedDensity δ L θ q) ∧
      (∀ (L θ : ℝ) (_hθ : 0 < θ), mixedMeasure δ L θ Set.univ = 1) ∧
      (∀ (L θ : ℝ) (q : AppCyl),
        mixedDensity δ L θ (cylReflection q) = mixedDensity δ L θ q) ∧
      (∀ (L : ℝ) (φ : ℝ → ℝ) (B : ℝ),
        Continuous φ → (∀ x : ℝ, |φ x| ≤ B) →
        Tendsto (fun θ : ℝ => ∫ q : AppCyl, φ q.2 ∂(mixedMeasure δ L θ)) (𝓝[>] 0)
          (𝓝 (∑ i : Fin 3, mixedWeights δ L i * φ (mixedCenters L i)))) ∧
      (∀ L : ℝ, 0 < L →
        0 < ∑ i : Fin 3, mixedWeights δ L i * (mixedCenters L i - 0) ^ 2) ∧
      (∀ e : ℝ → ℝ,
        Tendsto (fun L : ℝ => e L / (L⁻¹ * Real.exp (-(δ * L ^ 2))))
          Filter.atTop (𝓝 0) →
        ∀ᶠ L in Filter.atTop,
          ∀ u : ℝ → ℝ → SpatialNeckSphere → ℝ,
            mixedSlabSmooth L u → ¬ mixedSplittingInequality δ L (e L) u)
/-- The forward heat solution `u_f(t) = P_{a,t} f` driven by the heat kernel `K`. -/
noncomputable def forwardHeatSolution {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (a : ℝ) (f : M → ℝ) (t : ℝ) : M → ℝ :=
  fun x => ∫ y, K y a x t * f y
    ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := AmbModel) (M := M) (S.base.metric a))

/-- The unnumbered theorem "Limiting energy of forward heat solutions"
(`paper/generic-type-i.tex`, lines 29325--29335): the positive semidefinite bilinear form
`E_z(f,h) = lim_{t↑T} ∫ ⟨∇u_f,∇u_h⟩ dν_t = lim Cov(u_f,u_h)/(2(T-t))` exists, has rank at most
one for a cylindrical tangent, rank zero on the reflected quotient, and the rescaled joint laws
converge to the centered Gaussian with covariance `2E_z`. -/
def AppELimitingEnergyForwardHeatStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M],
  letI : MeasurableSpace M := GenericTypeI.instMeasurableSpace_genericTypeI
  ∀ {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ),
    IsClosedRicciFlowHeatKernel (I := AmbModel) (M := M) (S := S) (K := K) →
    ∀ z : TerminalKernel (S := S) (K := K),
      ∀ (a : ℝ) (_ha : a ∈ Set.Ico 0 T),
      ∃ E : (M → ℝ) → (M → ℝ) → ℝ,
        (∀ f : C^∞⟮AmbModel, M; ℝ⟯, 0 ≤ E (fun x => f x) (fun x => f x)) ∧
        (∀ f h : M → ℝ, E f h = E h f) ∧
        (∀ (a b : ℝ) (f g h : C^∞⟮AmbModel, M; ℝ⟯),
          E (fun x => a * f x + b * g x) (fun x => h x) =
            a * E (fun x => f x) (fun x => h x) +
              b * E (fun x => g x) (fun x => h x)) ∧
        (AppCylindricalModelTangent (M := M) (S := S) (K := K) z →
          ∀ f h : C^∞⟮AmbModel, M; ℝ⟯,
            (E (fun x => f x) (fun x => h x)) ^ 2 =
              E (fun x => f x) (fun x => f x) * E (fun x => h x) (fun x => h x)) ∧
        (Nonempty (AppHasReflectedCylindricalTangent (M := M) S K z) →
          ∀ f h : C^∞⟮AmbModel, M; ℝ⟯, E (fun x => f x) (fun x => h x) = 0) ∧
        (∀ (k : ℕ) (f : Fin k → C^∞⟮AmbModel, M; ℝ⟯),
          ∀ (φ : EuclideanSpace ℝ (Fin k) → ℝ), Continuous φ →
            (∃ B : ℝ, ∀ y : EuclideanSpace ℝ (Fin k), |φ y| ≤ B) →
              Tendsto (fun t : ℝ => ∫ x, φ ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin k)).symm
                  (fun i : Fin k =>
                    (forwardHeatSolution (M := M) S K a (fun y => f i y) t x -
                      ∫ y, f i y ∂(if ha : a ∈ Set.Ico 0 T then
                        ((z.measure (⟨a, ha⟩ : Set.Ico 0 T)) : Measure M) else 0)) /
                    Real.sqrt (T - t)))
                ∂(if ht : t ∈ Set.Ico 0 T then
                    ((z.measure (⟨t, ht⟩ : Set.Ico 0 T)) : Measure M) else 0))
              (𝓝[<] T)
              (𝓝 (∫ y, φ y ∂(ProbabilityTheory.multivariateGaussian
                (0 : EuclideanSpace ℝ (Fin k))
                (Matrix.of (fun i j : Fin k => 2 * E (fun x => f i x) (fun x => f j x))))))) ∧
        (∀ f h : C^∞⟮AmbModel, M; ℝ⟯,
          Tendsto (fun t : ℝ => ∫ x,
              (S.base.metric t).inner x (gradFun (I := AmbModel) (S.base.metric t)
                (forwardHeatSolution (M := M) S K a (fun y => f y) t) x)
                (gradFun (I := AmbModel) (S.base.metric t)
                  (forwardHeatSolution (M := M) S K a (fun y => h y) t) x)
              ∂(if ht : t ∈ Set.Ico 0 T then
                  ((z.measure (⟨t, ht⟩ : Set.Ico 0 T)) : Measure M) else 0))
            (𝓝[<] T) (𝓝 (E (fun x => f x) (fun x => h x)))) ∧
        (∀ f h : C^∞⟮AmbModel, M; ℝ⟯,
          Tendsto (fun t : ℝ =>
              ((∫ x, forwardHeatSolution (M := M) S K a (fun y => f y) t x *
                  forwardHeatSolution (M := M) S K a (fun y => h y) t x
                  ∂(if ht : t ∈ Set.Ico 0 T then
                      ((z.measure (⟨t, ht⟩ : Set.Ico 0 T)) : Measure M) else 0)) -
                (∫ x, forwardHeatSolution (M := M) S K a (fun y => f y) t x
                  ∂(if ht : t ∈ Set.Ico 0 T then
                      ((z.measure (⟨t, ht⟩ : Set.Ico 0 T)) : Measure M) else 0)) *
                (∫ x, forwardHeatSolution (M := M) S K a (fun y => h y) t x
                  ∂(if ht : t ∈ Set.Ico 0 T then
                      ((z.measure (⟨t, ht⟩ : Set.Ico 0 T)) : Measure M) else 0))) /
              (2 * (T - t)))
            (𝓝[<] T) (𝓝 (E (fun x => f x) (fun x => h x))))

end AppendixE

end GenericTypeI
