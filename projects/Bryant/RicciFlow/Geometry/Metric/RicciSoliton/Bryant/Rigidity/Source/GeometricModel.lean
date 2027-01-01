/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.TerminalPoint
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.LimitUniverse
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RoundCylinder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.PositiveMass

/-! # The original geometric data and the two pointed limits

In the time-independent soliton coordinates the metric is fixed. Writing the canonical
flow as the pullback by the flow of minus the potential gradient turns the ordinary heat
equation into the heat equation with drift plus the potential gradient. Both the metric
distance and this drifted heat operator are used below.
-/

open Bundle Set Filter Manifold Bamler
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
noncomputable section
namespace BryantBlueprint
universe u v

/-- The carrier of a closed four-dimensional source can be presented in any universe. -/
theorem ClosedFlowSource.small_carrier (S : ClosedFlowSource.{u}) : Small.{v} S.Space := by
  let : TopologicalSpace S.Space := S.topology
  let : T2Space S.Space := S.hausdorff
  let t : Ico (0 : ℝ) S.endTime := ⟨0, le_rfl, S.positiveTime⟩
  let : SecondCountableTopology S.Space := (S.coords t).isEmbedding.secondCountableTopology
  exact LimitUniverse.small_carrier S.Space

/-- The negative-time pointed limit pair in BCDMZ Definition 1.1, with one
tangent-flow blow-down. The blow-ups of the closed source carry the kernels of
their actual basepoints, and the limit retains its distinguished conjugate flow. -/
def CylindricalSourceData (X : Type u) [TopologicalSpace X] (d : X → X → ℝ≥0∞)
    (smooth : (X → ℝ) → Prop) (L : (X → ℝ) → X → ℝ) : Prop :=
  ∃ P : MetricFlowPair.{u} (Iio (0 : ℝ)),
    IsClosedFlowBlowup P ∧
      (∃ (s : P.times) (q : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
        P.IsTangentFlowAtInfinity s q Q ∧ HasRoundThreeCylinderSlices Q) ∧
      ∃ (h : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates X (P.flow.restrict h)),
        IsGeometricPresentation e (fun _ => d) smooth (fun _ => L)

/-- A measured identification with the shrinking cylinder implies the geometric
source condition. The distinguished heat kernels are retained in both limits. -/
theorem CylindricalSourceData.of_measured {X : Type u} [TopologicalSpace X]
    {d : X → X → ℝ≥0∞} {smooth : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (F : MetricFlow.{u} (Iic (0 : ℝ))) (p : F.Slice ⟨0, self_mem_Iic⟩)
    (hB : IsClosedFlowBlowup (negativeTimePair F p))
    {s : (negativeTimePair F p).times} {q : (negativeTimePair F p).flow.Slice s}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : (negativeTimePair F p).IsTangentFlowAtInfinity s q Q) (hQ : IsRoundShrinkingCylinder Q)
    (e : SliceCoordinates X ((negativeTimePair F p).flow.restrict
      (negativeTimePair_fullyDefined F p)))
    (he : IsGeometricPresentation e (fun _ => d) smooth (fun _ => L)) :
    CylindricalSourceData X d smooth L :=
  ⟨negativeTimePair F p, hB, ⟨s, q, Q, hT, hQ.roundSlices⟩, negativeTimePair_fullyDefined F p,
    e, he⟩

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M]

/-- The unnormalized smooth singularity model in the sign convention Ric = Hess f.
No curvature inequality or bound on the topology of the compact core is imposed. -/
structure SmoothCylindricalModel (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) : Prop where
  connected : ConnectedSpace M
  noncompact : NoncompactSpace M
  complete : RiemannianMetricComplete g
  steady : gradientRicciSoliton g (-f) 0
  nontrivial : ¬∃ E : M ≃ₘ⟮I₄, I₄⟯ Euc 4, Diffeomorph.pullbackMetricCross
    (euclideanMetric (E := Euc 4)) E = g
  limits : CylindricalSourceData M (riemannianEDistOf (I := I₄) g)
    (fun u => ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ u)
    (fun u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x))

end BryantBlueprint

namespace BryantOrbifold
open BryantBlueprint
universe u
variable {X : Type u} [MetricSpace X] {A : Atlas X}

/-- Spatial smoothness through an isolated orbifold point is tested on its entire uniformizer. -/
def SmoothOnLifts (A : Atlas X) (u : X → ℝ) : Prop :=
  ∀ p, ContMDiff model 𝓘(ℝ, ℝ) ∞ (u ∘ (A.chart p).project)

/-- The time-independent generator is evaluated in centered uniformizing charts. -/
def driftedHeatOperator (g : RiemannianMetric A) (f : SmoothFunction A) (u : X → ℝ) (p : X) :=
  let q := (A.chart p).origin
  let v := u ∘ (A.chart p).project
  laplacian (LeviCivita (g.lift p)) (g.lift p) v q +
    (g.lift p).inner q (gradFun (g.lift p) (f.lift p) q) (gradientFun (g.lift p) v q)

/-- Initial effective orbifold data, with its given intrinsic length metric.
Scalar positivity, normalization, end charts and Euclidean rigidity are downstream. -/
structure CylindricalModel (g : RiemannianMetric A) (f : SmoothFunction A) : Prop where
  connected : ConnectedSpace X
  noncompact : NoncompactSpace X
  complete : CompleteSpace X
  length : ∀ x y, edist x y = g.lengthEDist x y
  steady : ∀ p, gradientRicciSoliton (g.lift p) (-(f.lift p)) 0
  nontrivial : IsEmpty (EuclideanIsometry g)
  limits : CylindricalSourceData X g.lengthEDist (SmoothOnLifts A) (driftedHeatOperator g f)

end BryantOrbifold
