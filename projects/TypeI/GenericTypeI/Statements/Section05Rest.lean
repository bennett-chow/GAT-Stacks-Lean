/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.TerminalKernels
public import GenericTypeI.Defs.Blackbox4Preview
public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Correspondence
public import GenericTypeI.Statements.Section05Early
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.BlowUp
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotients
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
public import DifferentialGeometry.Geometry.Comparison.Soul.EmbeddedSlice
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Analysis.Calculus.CInfConvergence
public import DifferentialGeometry.Geometry.Metric.OnDomain
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Metric.Pullback.CarrierRechart
public import DifferentialGeometry.Topology.Manifold.LinearRechart
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SourceTarget
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Remaining Section 5 statements, and the cylindrical model data they use

This file states, as `def ... : Prop` (not as assumed declarations and not proved), the
seven remaining manuscript results of Sections 1 and 5 requested by the packet:

* `TopologicalExclusionStatement` (lines 310--331);
* `PropBrQualitativeEntryStatement` (lines 997--1108);
* `CorAnyCylKernelStatement` (lines 1109--1115);
* `Sec05Unnumbered1246Statement` (lines 1244--1543);
* `Sec05Unnumbered1544Statement` (lines 1544--1854);
* `ThmQualitativeCoherentCylinderStatement` (lines 1855--1988);
* `CorQualitativeMaterialSurfaceStatement` (lines 1989--2130).

The supporting definitions of the round cylinder, its two free quotient actions, the
normalized potentials, the weighted model measures, and the chart families are in this file.
The conventions are those of the manuscript: `g_S = 2 g_{S^2(1)}` (DG's
`roundThreeCylinderShrinkerMetric`), `g_cyl = dx^2 + g_S`, `f = x^2/4 + log(2/|Gamma|)`,
and `dmu = (4 pi)^{-3/2} e^{-f} dV`.  On the cover DG's `roundThreeCylinderShrinkerPotential`
equals `1 + x^2/4`, so the potential below is shifted by `1 - log(2/|Gamma|)`.

Two layers of model data are used.

* `Sec05RestCylinderModel` and `IsCanonicalCylinderModel` pin the *slice* model at the reference
  backward time `1`: the metric `dx^2 + 2 g_{S^2(1)}`, the potential `x^2/4 + log(2/d)`, and
  the absolute axial coordinate.  They are the models of the smooth chart convergence in
  `thm:qualitative-coherent-cylinder`.
* `IsStandardWeightedCylinderPair` pins a *metric-flow pair* on the open negative-time
  interval `Set.Iio 0` to one of the three actual shrinking-cylinder flows
  `g(t) = dx^2 + 2(-t) g_{S^2(1)}` (or its two quotients), with the standard Gaussian
  conjugate heat flow `(4 pi (-t))^{-3/2} e^{-|x|^2/(4(-t)) - log(2/d)}`.  This is the model
  of the pointed metric-flow tangent in `prop:br-qualitative-entry`.

The pole hypotheses are kept apart: `HasCurvatureBlowUpPoles` is the UNSCALED hypothesis of
line 997 (`|Rm|(x_i,t_i) -> infinity`), while `HasScaledCurvatureBlowUpPoles` is the Type II
hypothesis of line 1856 (`(T - t_i) |Rm|(p_i,t_i) -> infinity`).  Terminal kernels are
indexed on `Set.Ico 0 T`; every slice evaluation goes through `TerminalKernel.measureVal`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

/-- The unit round two-sphere `S^2(1) subset R^3`, the spherical factor of the cylinder. -/
abbrev SphereTwo : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The product model with corners for `S^2 x R` and its two quotients. -/
abbrev CylinderI := (𝓡 2).prod 𝓘(ℝ, ℝ)

/-- The Euclidean three-space model. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The identity model with corners on `E3`. -/
abbrev Sec05RestI3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

/-- The round cylinder cover `S^2(1) x R` (manuscript lines 1080--1100). -/
abbrev CylinderCover : Type := SphereTwo × ℝ

/-- A choice of pole of `S^2(1)`, used only to fix a basepoint of the weighted models. -/
noncomputable def spherePole : SphereTwo :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The three weighted models in Proposition `prop:br-qualitative-entry`: the round cylinder
`R x S^2(sqrt 2)`, its quotient by `(p,x) ~ (-p,x)` (product `RP^2 x R`), and its quotient by
`(p,x) ~ (-p,-x)` (the orientable reflected quotient). -/
inductive CylinderKind
  | cover
  | antipodal
  | diagonal
  deriving DecidableEq, Repr

namespace CylinderKind

/-- The carrier of the model: the cover, the antipodal quotient, or the diagonal quotient. -/
def Carrier : CylinderKind → Type
  | cover => CylinderCover
  | antipodal => CylinderAntipodalQuotient
  | diagonal => CylinderDiagonalQuotient

/-- The order `|Gamma|` of the deck group: `1`, `2`, `2`. -/
def groupOrder : CylinderKind → ℕ
  | cover => 1
  | antipodal => 2
  | diagonal => 2

/-- The projection from the cover to the model (`id` on the cover, the quotient map otherwise). -/
noncomputable def projection : (k : CylinderKind) → CylinderCover → Carrier k
  | cover => fun z => z
  | antipodal => fun z => cylinderAntipodalQuotientMap z
  | diagonal => fun z => cylinderDiagonalQuotientMap z

/-- The deck involution of the cover (`id`, `(p,x) -> (-p,x)`, `(p,x) -> (-p,-x)`). -/
noncomputable def deckMap : (k : CylinderKind) → CylinderCover → CylinderCover
  | cover => fun z => z
  | antipodal => fun z => (-z.1, z.2)
  | diagonal => fun z => (-z.1, -z.2)

/-- The basepoint of the model. -/
noncomputable def basepoint : (k : CylinderKind) → Carrier k
  | cover => (spherePole, 0)
  | antipodal => cylinderAntipodalQuotientMap (spherePole, 0)
  | diagonal => cylinderDiagonalQuotientMap (spherePole, 0)

end CylinderKind

/-- The absolute axial coordinate on the antipodal quotient `(p,x) ~ (-p,x)`. -/
noncomputable def antipodalAbsAxial : CylinderAntipodalQuotient → ℝ :=
  Quotient.lift (fun z : CylinderCover => |z.2|) (by
    intro a b h
    have hmap : cylinderAntipodalQuotientMap a = cylinderAntipodalQuotientMap b :=
      Quotient.sound h
    rcases cylinderAntipodalQuotientMap_eq_iff.mp hmap with rfl | hab
    · rfl
    · rw [hab, cylinderAntipodalDiffeomorph_apply, cylinderAntipodal_apply])

/-- The absolute axial coordinate on the diagonal quotient `(p,x) ~ (-p,-x)`. -/
noncomputable def diagonalAbsAxial : CylinderDiagonalQuotient → ℝ :=
  Quotient.lift (fun z : CylinderCover => |z.2|) (by
    intro a b h
    have hmap : cylinderDiagonalQuotientMap a = cylinderDiagonalQuotientMap b :=
      Quotient.sound h
    rcases cylinderDiagonalQuotientMap_eq_iff.mp hmap with rfl | hab
    · rfl
    · rw [hab, cylinderDiagonalDiffeomorph_apply, cylinderDiagonal_apply]
      exact abs_neg b.2)

/-- The structure carrying a concrete cylinder model with all manifold instances.  This is the
`Z_Gamma` of `thm:qualitative-coherent-cylinder`; the instances are fields because the three
carriers are different types. -/
structure Sec05RestCylinderModel where
  /-- Which quotient of the round cylinder is used. -/
  kind : CylinderKind
  /-- The underlying manifold. -/
  Carrier : Type u
  /-- Its topology. -/
  top : TopologicalSpace Carrier
  /-- Its smooth atlas. -/
  charted : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) Carrier
  /-- Its smooth structure. -/
  smooth : IsManifold CylinderI ∞ Carrier
  /-- Sigma compactness. -/
  sigma : SigmaCompactSpace Carrier
  /-- Hausdorffness. -/
  t2 : T2Space Carrier
  /-- Hausdorffness of the tangent bundle. -/
  t2tan : T2Space (TangentBundle CylinderI Carrier)
  /-- The round product metric `g_S + dx^2` (or its quotient metric). -/
  metric : letI := top; letI := charted; letI := smooth
    SmoothRiemannianMetric CylinderI Carrier
  /-- The probability-normalized potential `x^2/4 + log(2/|Gamma|)` (or its quotient). -/
  potential : Carrier → ℝ
  /-- The absolute axial coordinate `|x|`, used to define the chart balls. -/
  absAxial : Carrier → ℝ
  /-- The basepoint used for pointed weighted convergence. -/
  basepoint : Carrier

namespace Sec05RestCylinderModel

/-- The weighted density `(4 pi)^{-3/2} e^{-f}` of the model probability measure. -/
noncomputable def density (Z : Sec05RestCylinderModel.{u}) (z : Z.Carrier) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(Z.potential z)))

/-- The normalized weighted model measure `(4 pi)^{-3/2} e^{-f} dV_{bar g}`. -/
noncomputable def measure (Z : Sec05RestCylinderModel.{u}) :
    letI := Z.top
    @Measure Z.Carrier (borel Z.Carrier) := by
  letI := Z.top
  letI := Z.charted
  letI := Z.smooth
  letI := Z.sigma
  letI := Z.t2
  letI : MeasurableSpace Z.Carrier := borel Z.Carrier
  exact (riemannianVolumeMeasure (I := CylinderI) (M := Z.Carrier) Z.metric).withDensity
    (fun z => Z.density z)

end Sec05RestCylinderModel

/-- The cover model: `Z = S^2(sqrt 2) x R`, `bar f = x^2/4 + log 2`. -/
noncomputable def coverModel : Sec05RestCylinderModel where
  kind := CylinderKind.cover
  Carrier := CylinderCover
  top := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigma := inferInstance
  t2 := inferInstance
  t2tan := inferInstance
  metric := Geometry.roundThreeCylinderShrinkerMetric
  potential := fun z => z.2 ^ 2 / 4 + Real.log 2
  absAxial := fun z => |z.2|
  basepoint := (spherePole, 0)

/-- The product quotient `RP^2 x R`: `bar f = x^2/4 + log 2` pulled back from the cover. -/
noncomputable def antipodalModel : Sec05RestCylinderModel where
  kind := CylinderKind.antipodal
  Carrier := CylinderAntipodalQuotient
  top := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigma := inferInstance
  t2 := inferInstance
  t2tan := inferInstance
  metric := Geometry.cylinderAntipodalQuotientMetric
  potential := fun q =>
    (Geometry.cylinderAntipodalQuotientPotential : CylinderAntipodalQuotient → ℝ) q - 1
  absAxial := antipodalAbsAxial
  basepoint := CylinderKind.basepoint CylinderKind.antipodal

/-- The reflected (diagonal) quotient: `bar f = x^2/4` pulled back from the cover. -/
noncomputable def diagonalModel : Sec05RestCylinderModel where
  kind := CylinderKind.diagonal
  Carrier := CylinderDiagonalQuotient
  top := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigma := inferInstance
  t2 := inferInstance
  t2tan := inferInstance
  metric := Geometry.cylinderDiagonalQuotientMetric
  potential := fun q =>
    (Geometry.cylinderDiagonalQuotientPotential : CylinderDiagonalQuotient → ℝ) q - 1
  absAxial := diagonalAbsAxial
  basepoint := CylinderKind.basepoint CylinderKind.diagonal

/-- The concrete model associated with a `CylinderKind`. -/
noncomputable def cylinderModel : CylinderKind → Sec05RestCylinderModel
  | CylinderKind.cover => coverModel
  | CylinderKind.antipodal => antipodalModel
  | CylinderKind.diagonal => diagonalModel

namespace Sec05RestCylinderModel

instance instTopologicalSpace (Z : Sec05RestCylinderModel.{u}) : TopologicalSpace Z.Carrier := Z.top
instance instChartedSpace (Z : Sec05RestCylinderModel.{u}) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) Z.Carrier := Z.charted
instance instIsManifold (Z : Sec05RestCylinderModel.{u}) :
    IsManifold CylinderI ∞ Z.Carrier := Z.smooth
instance instSigmaCompactSpace (Z : Sec05RestCylinderModel.{u}) :
    SigmaCompactSpace Z.Carrier := Z.sigma
instance instT2Space (Z : Sec05RestCylinderModel.{u}) : T2Space Z.Carrier := Z.t2
instance instT2TangentBundle (Z : Sec05RestCylinderModel.{u}) :
    T2Space (TangentBundle CylinderI Z.Carrier) := Z.t2tan
instance instMeasurableSpace (Z : Sec05RestCylinderModel.{u}) :
    MeasurableSpace Z.Carrier := borel Z.Carrier
instance instBorelSpace (Z : Sec05RestCylinderModel.{u}) : BorelSpace Z.Carrier := ⟨rfl⟩

end Sec05RestCylinderModel

/-- `Z` is isometric, as a weighted axial model, to the concrete model of `kind`.  The three
branches use the concrete carriers at their own universe, so the ambient `Z.Carrier` may live in
a larger universe. -/
def IsCanonicalCylinderModel (Z : Sec05RestCylinderModel.{u}) (kind : CylinderKind) : Prop :=
  match kind with
  | CylinderKind.cover =>
      Z.kind = CylinderKind.cover ∧
        ∃ e : Z.Carrier ≃ₘ⟮CylinderI, CylinderI⟯ CylinderCover,
          (∀ (z : Z.Carrier) (v w : TangentSpace CylinderI z),
            Z.metric.inner z v w =
              coverModel.metric.inner (e z) (mfderiv CylinderI CylinderI e z v)
                (mfderiv CylinderI CylinderI e z w)) ∧
          (∀ z : Z.Carrier, Z.potential z = coverModel.potential (e z)) ∧
          (∀ z : Z.Carrier, Z.absAxial z = coverModel.absAxial (e z))
  | CylinderKind.antipodal =>
      Z.kind = CylinderKind.antipodal ∧
        ∃ e : Z.Carrier ≃ₘ⟮CylinderI, CylinderI⟯ CylinderAntipodalQuotient,
          (∀ (z : Z.Carrier) (v w : TangentSpace CylinderI z),
            Z.metric.inner z v w =
              antipodalModel.metric.inner (e z) (mfderiv CylinderI CylinderI e z v)
                (mfderiv CylinderI CylinderI e z w)) ∧
          (∀ z : Z.Carrier, Z.potential z = antipodalModel.potential (e z)) ∧
          (∀ z : Z.Carrier, Z.absAxial z = antipodalModel.absAxial (e z))
  | CylinderKind.diagonal =>
      Z.kind = CylinderKind.diagonal ∧
        ∃ e : Z.Carrier ≃ₘ⟮CylinderI, CylinderI⟯ CylinderDiagonalQuotient,
          (∀ (z : Z.Carrier) (v w : TangentSpace CylinderI z),
            Z.metric.inner z v w =
              diagonalModel.metric.inner (e z) (mfderiv CylinderI CylinderI e z v)
                (mfderiv CylinderI CylinderI e z w)) ∧
          (∀ z : Z.Carrier, Z.potential z = diagonalModel.potential (e z)) ∧
          (∀ z : Z.Carrier, Z.absAxial z = diagonalModel.absAxial (e z))

/-- Sanity: a canonical cover model carries the cover label. -/
example (Z : Sec05RestCylinderModel.{u}) (h : IsCanonicalCylinderModel Z CylinderKind.cover) :
    Z.kind = CylinderKind.cover := h.1

/-- The cover potential `x^2/4 + log(2/|Gamma|)`, used for chart families on the cover. -/
noncomputable def cylinderCoverPotential (k : CylinderKind) (z : CylinderCover) : ℝ :=
  z.2 ^ 2 / 4 + Real.log (2 / (CylinderKind.groupOrder k : ℝ))

/-- The cover metric `dx^2 + g_S` with `g_S = 2 g_{S^2(1)}`. -/
noncomputable def cylinderCoverMetric : SmoothRiemannianMetric CylinderI CylinderCover :=
  Geometry.roundThreeCylinderShrinkerMetric

/-- The open model cylinder `{|x| < L}` on the cover. -/
def cylinderCoverBall (L : ℝ) : Set CylinderCover :=
  {z | |z.2| < L}

/-- The central section `{x = 0}` of the cover. -/
def cylinderCoverCentral : Set CylinderCover :=
  {z | z.2 = 0}

/-- A chart family `F_s` from the expanding cylinder ball to `M` is equivariant for the deck
action of `Gamma`, so it descends to the quotient `Z_Gamma`.  The source is `{|x| < L s}`. -/
def IsEquivariantChartFamily {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    (k : CylinderKind) (L : ℝ → ℝ)
    (F : ℝ → PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞) :
    Prop :=
  (∀ s, (F s).source = cylinderCoverBall (L s)) ∧
    ∀ s z, z ∈ (F s).source → CylinderKind.deckMap k z ∈ (F s).source →
      F s (CylinderKind.deckMap k z) = F s z


section Section05Models

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05RestLocalInst1 : MeasurableSpace M := borel M
local instance sec05RestLocalInst2 : BorelSpace M := ⟨rfl⟩

/-- The norm `|Rm|` of the Riemann tensor at a point. -/
noncomputable def riemannNormAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g x 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04At
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g x))

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
  (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-- The `C^k` jet norm of a scalar function on the cylinder at a point, measured in the
product chart centred at that point. -/
noncomputable def sec05RestScalarJetNormAt (k : ℕ) (f : CylinderCover → ℝ)
    (x : CylinderCover) : ℝ :=
  sSup { ‖iteratedFDeriv ℝ r (fun z => f ((extChartAt CylinderI x).symm z))
      (extChartAt CylinderI x x)‖ | (r : ℕ) (_hr : r ≤ k) }

/-- The `C^k` norm of a scalar function on a compact subset of the cylinder. -/
noncomputable def scalarCkNormOn (K : Set CylinderCover) (k : ℕ)
    (f : CylinderCover → ℝ) : ℝ :=
  sSup { sec05RestScalarJetNormAt k f x | x ∈ K }

/-- The open source of a chart as an `Opens`. -/
noncomputable def sourceOpens
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞) :
    TopologicalSpace.Opens CylinderCover :=
  ⟨F.source, F.open_source⟩

/-- The open target of a chart as an `Opens`. -/
noncomputable def targetOpens
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞) :
    TopologicalSpace.Opens M :=
  ⟨F.target, F.open_target⟩

/-- Restriction of the round cylinder metric to an open subset. -/
noncomputable def restrictCoverMetric (U : TopologicalSpace.Opens CylinderCover) :
    SmoothRiemannianMetric CylinderI U :=
  (DifferentialGeometry.Geometry.Metric.SmoothRiemannianMetricOn.ofMetric
    (I := CylinderI) cylinderCoverMetric U).restrictOpen U (le_refl U)

/-- Restriction of an ambient metric on `M` to an open subset. -/
noncomputable def restrictTargetMetric (g : SmoothRiemannianMetric
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (U : TopologicalSpace.Opens M) :
    SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U :=
  (DifferentialGeometry.Geometry.Metric.SmoothRiemannianMetricOn.ofMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g U).restrictOpen U (le_refl U)

/-- The pullback of an ambient metric to the source of a chart. -/
noncomputable def pullbackMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞) :
    SmoothRiemannianMetric CylinderI (sourceOpens F) :=
  Diffeomorph.pullbackMetricCross (restrictTargetMetric g (targetOpens F))
    F.sourceTargetDiffeomorph

/-- The normalized pullback metric `tau^{-1} F^* g`. -/
noncomputable def scaledPullbackMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞)
    (τ : ℝ) : SmoothRiemannianMetric CylinderI (sourceOpens F) := by
  classical
  exact if h : 0 < τ then scaleMetric (τ⁻¹) (inv_pos.mpr h) (pullbackMetric g F)
    else pullbackMetric g F

/-- The compact part of a chart source lying over a compact set `K` of the cover. -/
noncomputable def compactSubset
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞)
    (K : Set CylinderCover) : Set (sourceOpens F) :=
  {x | (x : CylinderCover) ∈ K}

/-- The `C^k` error of the normalized pullback metric against the round cylinder metric on a
compact set. -/
noncomputable def metricChartError
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞)
    (τ : ℝ) (k : ℕ) (K : Set CylinderCover) : ℝ :=
  CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderI) (compactSubset F K) k
    (scaledPullbackMetric g F τ)
    (restrictCoverMetric (sourceOpens F)) (restrictCoverMetric (sourceOpens F))

/-- The pulled-back potential, extended by zero off the chart source. -/
noncomputable def pulledBackPotential (f : M → ℝ)
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞)
    (kind : CylinderKind) (z : CylinderCover) : ℝ := by
  classical
  exact if _h : z ∈ F.source then f (F z) - cylinderCoverPotential kind z else 0

/-- The `C^k` error of the pulled-back terminal potential against the model potential on a
compact set. -/
noncomputable def potentialChartError (f : M → ℝ)
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞)
    (kind : CylinderKind) (k : ℕ) (K : Set CylinderCover) : ℝ :=
  scalarCkNormOn K k (pulledBackPotential f F kind)

/-- The round shrinking-cylinder family `2(-t) g_{S^2} + dx^2` on negative times, realized as
`shrinkingCylinderFamily 1 (1+t)` (for `t < 0` the scale is `-2t`). -/
noncomputable def coverModelFlow (t : ℝ) : SmoothRiemannianMetric CylinderI CylinderCover :=
  shrinkingCylinderFamily 1 (by norm_num) (1 + t)

/-- The antipodal quotient of the round shrinking-cylinder family on negative times. -/
noncomputable def antipodalModelFlow (t : ℝ) :
    SmoothRiemannianMetric CylinderI CylinderAntipodalQuotient :=
  descendedShrinkingCylinder cylinderAntipodalQuotientMap
    cylinderAntipodalQuotientMap_isLocalDiffeomorph
    cylinderAntipodalQuotientMap_surjective 1 (by norm_num) (1 + t)
    (metricFiberCompatible_shrinkingCylinderFamily_antipodal 1 (by norm_num) (1 + t))

/-- The diagonal quotient of the round shrinking-cylinder family on negative times. -/
noncomputable def diagonalModelFlow (t : ℝ) :
    SmoothRiemannianMetric CylinderI CylinderDiagonalQuotient :=
  descendedShrinkingCylinder cylinderDiagonalQuotientMap
    cylinderDiagonalQuotientMap_isLocalDiffeomorph
    cylinderDiagonalQuotientMap_surjective 1 (by norm_num) (1 + t)
    (metricFiberCompatible_shrinkingCylinderFamily_diagonal 1 (by norm_num) (1 + t))

/-- The absolute axial coordinate `|x|` on the concrete carrier of a cylinder kind. -/
noncomputable def modelAbsAxial : (kind : CylinderKind) →
    CylinderKind.Carrier kind → ℝ
  | CylinderKind.cover => fun z => |z.2|
  | CylinderKind.antipodal => antipodalAbsAxial
  | CylinderKind.diagonal => diagonalAbsAxial

/-- The Gaussian potential `f_t = |x|^2/(4(-t)) + log(2/|Gamma|)` of the weighted model at
negative time `t`. -/
noncomputable def modelFlowPotential (kind : CylinderKind) (t : ℝ) :
    CylinderKind.Carrier kind → ℝ :=
  fun q => (modelAbsAxial kind q) ^ 2 / (4 * (-t)) +
    Real.log (2 / (CylinderKind.groupOrder kind : ℝ))

/-- Sanity: at backward time `1` the cover model flow is exactly DG's round cylinder
shrinker metric `g = 2 g_{S^2(1)} + dx^2`. -/
theorem coverModelFlow_neg_one : coverModelFlow (-1) = roundThreeCylinderShrinkerMetric := by
  rw [coverModelFlow, show (1 : ℝ) + (-1) = 0 by norm_num]
  exact shrinkingCylinderFamily_one_zero

/-- Sanity: at backward time `1` the potential of the cover model is `x^2/4 + log 2`, the
manuscript's `bar f = x^2/4 + log(2/|Gamma|)`. -/
theorem modelFlowPotential_cover_neg_one (z : CylinderCover) :
    modelFlowPotential CylinderKind.cover (-1) z = z.2 ^ 2 / 4 + Real.log 2 := by
  simp [modelFlowPotential, modelAbsAxial, CylinderKind.groupOrder]

/-- Sanity: at backward time `1` the antipodal model flow is DG's antipodal quotient metric. -/
theorem antipodalModelFlow_neg_one :
    antipodalModelFlow (-1) = cylinderAntipodalQuotientMetric := by
  unfold antipodalModelFlow
  norm_num
  exact descendedShrinkingCylinder_antipodal_one_zero_unconditional

/-- Sanity: at backward time `1` the diagonal model flow is DG's diagonal quotient metric. -/
theorem diagonalModelFlow_neg_one :
    diagonalModelFlow (-1) = cylinderDiagonalQuotientMetric := by
  unfold diagonalModelFlow
  norm_num
  exact descendedShrinkingCylinder_diagonal_one_zero_unconditional

/-- The density `(4 pi (-t))^{-3/2} e^{-f_t}` of the standard Gaussian conjugate heat flow of
the weighted cylinder model. -/
noncomputable def modelFlowDensity (kind : CylinderKind) (t : ℝ) :
    CylinderKind.Carrier kind → ℝ≥0∞ :=
  fun q => ENNReal.ofReal ((4 * Real.pi * (-t)) ^ (-(3 : ℝ) / 2) *
    Real.exp (-(modelFlowPotential kind t q)))

/-- The standard weighted measure of the cover model at negative time `t`. -/
noncomputable def coverModelFlowMeasure (t : ℝ) :
    @Measure CylinderCover (borel CylinderCover) := by
  letI : MeasurableSpace CylinderCover := borel CylinderCover
  exact (riemannianVolumeMeasure (I := CylinderI) (M := CylinderCover)
    (coverModelFlow t)).withDensity (modelFlowDensity CylinderKind.cover t)

/-- The standard weighted measure of the antipodal quotient model at negative time `t`. -/
noncomputable def antipodalModelFlowMeasure (t : ℝ) :
    @Measure CylinderAntipodalQuotient (borel CylinderAntipodalQuotient) := by
  letI : MeasurableSpace CylinderAntipodalQuotient := borel CylinderAntipodalQuotient
  exact (riemannianVolumeMeasure (I := CylinderI) (M := CylinderAntipodalQuotient)
    (antipodalModelFlow t)).withDensity (modelFlowDensity CylinderKind.antipodal t)

/-- The standard weighted measure of the diagonal quotient model at negative time `t`. -/
noncomputable def diagonalModelFlowMeasure (t : ℝ) :
    @Measure CylinderDiagonalQuotient (borel CylinderDiagonalQuotient) := by
  letI : MeasurableSpace CylinderDiagonalQuotient := borel CylinderDiagonalQuotient
  exact (riemannianVolumeMeasure (I := CylinderI) (M := CylinderDiagonalQuotient)
    (diagonalModelFlow t)).withDensity (modelFlowDensity CylinderKind.diagonal t)

/-- `Q` is the standard weighted metric-flow pair of the cover model
`(R x S^2(sqrt 2), 2(-t) g_{S^2} + dx^2, (4 pi (-t))^{-3/2} e^{-x^2/(4(-t))} dV)` on the open
negative-time interval `(-infinity, 0)`.  The metric, the potential (through the density) and
the conjugate heat-flow measures are pinned to the actual model; `Q.X.nu` is Bamler's
auxiliary heat kernel of the metric flow. -/
def IsStandardCoverPair (Q : MetricFlowPair.{u}) : Prop := by
  letI : MeasurableSpace CylinderCover := borel CylinderCover
  exact
    Q.I = Set.Iio 0 ∧ Q.X.I = Set.Iio 0 ∧
      ∃ e : Q.X.X ≃ {q : ℝ × CylinderCover // q.1 ∈ Set.Iio 0},
        (∀ x : Q.X.X, Q.X.tf x = (e x).1.1) ∧
        (∀ (t : ℝ) (_ht : t ∈ Q.X.I) (x y : Q.X.Slice t),
          ENNReal.ofReal (dist x y) =
            riemannianEDistOf (I := CylinderI) (coverModelFlow t)
              (e x.1).1.2 (e y.1).1.2) ∧
        (∀ (t : ℝ) (ht : t ∈ Q.X.I),
          Measure.map (fun x : Q.X.Slice t => (e x.1).1.2)
              (Q.mu t ht : Measure (Q.X.Slice t)) = coverModelFlowMeasure t)

/-- `Q` is the standard weighted metric-flow pair of the antipodal quotient model
`(R x RP^2(sqrt 2), descended metric, descended Gaussian flow)`. -/
def IsStandardAntipodalPair (Q : MetricFlowPair.{u}) : Prop := by
  letI : MeasurableSpace CylinderAntipodalQuotient := borel CylinderAntipodalQuotient
  exact
    Q.I = Set.Iio 0 ∧ Q.X.I = Set.Iio 0 ∧
      ∃ e : Q.X.X ≃ {q : ℝ × CylinderAntipodalQuotient // q.1 ∈ Set.Iio 0},
        (∀ x : Q.X.X, Q.X.tf x = (e x).1.1) ∧
        (∀ (t : ℝ) (_ht : t ∈ Q.X.I) (x y : Q.X.Slice t),
          ENNReal.ofReal (dist x y) =
            riemannianEDistOf (I := CylinderI) (antipodalModelFlow t)
              (e x.1).1.2 (e y.1).1.2) ∧
        (∀ (t : ℝ) (ht : t ∈ Q.X.I),
          Measure.map (fun x : Q.X.Slice t => (e x.1).1.2)
              (Q.mu t ht : Measure (Q.X.Slice t)) = antipodalModelFlowMeasure t)

/-- `Q` is the standard weighted metric-flow pair of the diagonal quotient model
`(the orientable reflected quotient, descended metric, descended Gaussian flow)`. -/
def IsStandardDiagonalPair (Q : MetricFlowPair.{u}) : Prop := by
  letI : MeasurableSpace CylinderDiagonalQuotient := borel CylinderDiagonalQuotient
  exact
    Q.I = Set.Iio 0 ∧ Q.X.I = Set.Iio 0 ∧
      ∃ e : Q.X.X ≃ {q : ℝ × CylinderDiagonalQuotient // q.1 ∈ Set.Iio 0},
        (∀ x : Q.X.X, Q.X.tf x = (e x).1.1) ∧
        (∀ (t : ℝ) (_ht : t ∈ Q.X.I) (x y : Q.X.Slice t),
          ENNReal.ofReal (dist x y) =
            riemannianEDistOf (I := CylinderI) (diagonalModelFlow t)
              (e x.1).1.2 (e y.1).1.2) ∧
        (∀ (t : ℝ) (ht : t ∈ Q.X.I),
          Measure.map (fun x : Q.X.Slice t => (e x.1).1.2)
              (Q.mu t ht : Measure (Q.X.Slice t)) = diagonalModelFlowMeasure t)

/-- `Q` is one of the three actual weighted cylinder models on `(-infinity, 0)`. -/
def IsStandardWeightedCylinderPair (kind : CylinderKind) (Q : MetricFlowPair.{u}) : Prop :=
  match kind with
  | CylinderKind.cover => IsStandardCoverPair Q
  | CylinderKind.antipodal => IsStandardAntipodalPair Q
  | CylinderKind.diagonal => IsStandardDiagonalPair Q

/-- Measure-preserving flow isometry of two metric-flow pairs on the open negative-time
interval `(-infinity, 0)` (Bamler, Definition 5.1). -/
def ModelPairIsometricOnNeg (P Q : MetricFlowPair.{u}) : Prop :=
  ∃ (hP : Set.Iio 0 ⊆ P.X.I) (hQ : Set.Iio 0 ⊆ Q.X.I)
    (φ : (P.X.restrict (Set.Iio 0) hP).X → (Q.X.restrict (Set.Iio 0) hQ).X),
    MetricFlowPair.IsAlmostAlwaysIsometry P Q (Set.Iio 0) (Set.Iio 0) hP hQ φ

/-- Symmetry of `ModelPairIsometricOnNeg`: if `P` is measure-preservingly flow-isometric to `Q`
on `(-∞, 0)`, then `Q` is measure-preservingly flow-isometric to `P` on `(-∞, 0)`. -/
theorem ModelPairIsometricOnNeg.symm {P Q : MetricFlowPair.{u}}
    (h : ModelPairIsometricOnNeg P Q) : ModelPairIsometricOnNeg Q P := by
  obtain ⟨hP, hQ, φ, hIso⟩ := h
  let hF := hIso.isAEFlowIsometry.isFlowIsometry
  let e := hF.equiv
  have hF_symm : IsFlowIsometry (Q.X.restrict (Set.Iio 0) hQ)
      (P.X.restrict (Set.Iio 0) hP) e.symm := hF.symm
  refine ⟨hQ, hP, e.symm, ?_⟩
  refine
    { subset_J := Subset.rfl
      isAEFlowIsometry :=
        { measure_diff_left := hIso.isAEFlowIsometry.measure_diff_right
          measure_diff_right := hIso.isAEFlowIsometry.measure_diff_left
          isFlowIsometry := hF_symm }
      map_mu := fun t ht => ?_ }
  let rP := P.X.restrictSliceEquiv (Set.Iio 0) t ht
  let rQ := Q.X.restrictSliceEquiv (Set.Iio 0) t ht
  let f : P.X.Slice t → Q.X.Slice t := rQ ∘ hF.time_preserving.sliceMap t ∘ rP.symm
  let g : Q.X.Slice t → P.X.Slice t := rP ∘ hF_symm.time_preserving.sliceMap t ∘ rQ.symm
  have hf_iso : Isometry f := by
    have h1 := (hF.slice_isometry t ht).1
    intro a b
    exact h1 (rP.symm a) (rP.symm b)
  have hg_iso : Isometry g := by
    have h1 := (hF_symm.slice_isometry t ht).1
    intro a b
    exact h1 (rQ.symm a) (rQ.symm b)
  have hcomp : g ∘ f = _root_.id := by
    funext x
    apply Subtype.ext
    exact congrArg (fun z : (P.X.restrict (Set.Iio 0) hP).X => z.1)
      (e.symm_apply_apply ⟨x.1, x.2.symm ▸ ht⟩)
  rw [← hIso.map_mu t ht]
  change ((P.mu t (hP ht) : Measure (P.X.Slice t)).map f).map g = _
  rw [Measure.map_map hg_iso.continuous.measurable hf_iso.continuous.measurable, hcomp,
    Measure.map_id]

/-- Transitivity of `ModelPairIsometricOnNeg`. -/
theorem ModelPairIsometricOnNeg.trans {P Q R : MetricFlowPair.{u}}
    (h₁ : ModelPairIsometricOnNeg P Q) (h₂ : ModelPairIsometricOnNeg Q R) :
    ModelPairIsometricOnNeg P R := by
  obtain ⟨hP, hQ₁, φ, hIso₁⟩ := h₁
  obtain ⟨hQ₂, hR, ψ, hIso₂⟩ := h₂
  have hF₁ := hIso₁.isAEFlowIsometry.isFlowIsometry
  have hF₂ := hIso₂.isAEFlowIsometry.isFlowIsometry
  have hF₁₂ : IsFlowIsometry (P.X.restrict (Set.Iio 0) hP)
      (R.X.restrict (Set.Iio 0) hR) (ψ ∘ φ) := hF₂.trans hF₁
  refine ⟨hP, hR, ψ ∘ φ, ?_⟩
  refine
    { subset_J := Subset.rfl
      isAEFlowIsometry :=
        { measure_diff_left := hIso₁.isAEFlowIsometry.measure_diff_left
          measure_diff_right := hIso₂.isAEFlowIsometry.measure_diff_right
          isFlowIsometry := hF₁₂ }
      map_mu := fun t ht => ?_ }
  let rP := P.X.restrictSliceEquiv (Set.Iio 0) t ht
  let rQ := Q.X.restrictSliceEquiv (Set.Iio 0) t ht
  let rR := R.X.restrictSliceEquiv (Set.Iio 0) t ht
  let f : P.X.Slice t → Q.X.Slice t := rQ ∘ hF₁.time_preserving.sliceMap t ∘ rP.symm
  let g : Q.X.Slice t → R.X.Slice t := rR ∘ hF₂.time_preserving.sliceMap t ∘ rQ.symm
  have hf_iso : Isometry f := by
    have h1 := (hF₁.slice_isometry t ht).1
    intro a b
    exact h1 (rP.symm a) (rP.symm b)
  have hg_iso : Isometry g := by
    have h1 := (hF₂.slice_isometry t ht).1
    intro a b
    exact h1 (rQ.symm a) (rQ.symm b)
  have hcomp : g ∘ f = rR ∘ hF₁₂.time_preserving.sliceMap t ∘ rP.symm := by
    funext x
    rfl
  rw [← hIso₂.map_mu t ht, ← hIso₁.map_mu t ht]
  change (P.mu t (hP ht) : Measure (P.X.Slice t)).map (g ∘ f) =
    ((P.mu t (hP ht) : Measure (P.X.Slice t)).map f).map g
  rw [Measure.map_map hg_iso.continuous.measurable hf_iso.continuous.measurable]

/-- `P` is the parabolically rescaled terminal-kernel flow pair at scale `lam`, on the time
interval `(-lam T, 0)`: the metric is `lam g(T + t/lam)`, the distinguished measures are the
rescaled terminal-kernel measures, and Bamler's conjugate heat kernels are the rescaled
heat kernels of the flow. -/
structure IsRescaledTerminalPair {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel S K) (lam : ℝ) (hlam : 0 < lam)
    (P : MetricFlowPair.{u}) : Prop where
  /-- The ambient time domain is `(-lam T, 0)`. -/
  I_eq : P.I = Set.Ioo (-(lam * T)) 0
  /-- The metric flow is fully defined on `(-lam T, 0)`. -/
  X_I_eq : P.X.I = Set.Ioo (-(lam * T)) 0
  /-- A time-preserving identification of the rescaled flow with `(-lam T, 0) x M`. -/
  exists_equiv : ∃ e : P.X.X ≃ {q : ℝ × M // q.1 ∈ Set.Ioo (-(lam * T)) 0},
    (∀ x : P.X.X, P.X.tf x = (e x).1.1) ∧
    (∀ (t : ℝ) (_ht : t ∈ P.X.I) (x y : P.X.Slice t),
      ENNReal.ofReal (dist x y) =
        riemannianEDistOf (I := Sec05RestI3)
          (scaleMetric lam hlam (S.base.metric (T + t / lam)))
          (e x.1).1.2 (e y.1).1.2) ∧
    (∀ (t : ℝ) (ht : t ∈ P.X.I),
      Measure.map (fun x : P.X.Slice t => (e x.1).1.2)
          (P.mu t ht : Measure (P.X.Slice t)) =
        z.measureVal (T + t / lam)) ∧
    (∀ (x : P.X.X) (t : ℝ) (ht : t ∈ P.X.I) (hxt : t ≤ P.X.tf x),
      Measure.map (fun y : P.X.Slice t => (e y.1).1.2)
          (P.X.nu x t ht hxt : Measure (P.X.Slice t)) =
        conjHeatKernelMeasure (S := S) (K := K) (e x).1.2
          (T + P.X.tf x / lam) (T + t / lam))

/-- A parabolic tangent flow of the terminal kernel `z` in Bamler's pointed metric-flow sense:
`F`-convergence on compact negative-time intervals of the parabolically rescaled terminal
pairs to a metric-flow pair on the open negative-time interval `(-infinity, 0)`. -/
def IsParabolicTangentFlowAt (z : TerminalKernel S K) (P : MetricFlowPair.{u}) : Prop :=
  P.I = Set.Iio 0 ∧ P.X.I = Set.Iio 0 ∧
    ∃ (lamseq : ℕ → ℝ) (hlam : ∀ k : ℕ, 0 < lamseq k)
      (P_seq : ℕ → MetricFlowPair.{u}),
      Tendsto lamseq atTop atTop ∧
      (∀ k : ℕ, IsRescaledTerminalPair (S := S) (K := K) (T := T) z
        (lamseq k) (hlam k) (P_seq k)) ∧
      ∃ C : SeqPairCorrespondence P_seq P,
        FConvergesOnCompactIntervalsWithin P_seq P C ∅

/-- The fixed weighted cylinder pair `Q` occurs as a parabolic tangent flow of `z`. -/
def HasCylindricalTangentFlow (z : TerminalKernel S K) (Q : MetricFlowPair.{u}) : Prop :=
  ∃ P : MetricFlowPair.{u}, IsParabolicTangentFlowAt (S := S) (K := K) (T := T) z P ∧
    ModelPairIsometricOnNeg P Q

/-- The terminal kernel `z` has a cylindrical tangent flow of type `kind`: some parabolic
tangent flow is measure-preservingly flow-isometric on `(-infinity, 0)` to the actual weighted
model of that kind. -/
def Sec05RestHasCylindricalTangent (z : TerminalKernel S K) (kind : CylinderKind) : Prop :=
  ∃ Q : MetricFlowPair.{u}, IsStandardWeightedCylinderPair kind Q ∧
    HasCylindricalTangentFlow (S := S) (K := K) (T := T) z Q

/-- Every parabolic tangent flow at `z` is the fixed weighted model `Q` up to a
measure-preserving flow isometry on `(-infinity, 0)` (the first assertion of
`prop:br-qualitative-entry`). -/
def CylindricalTangentsUniqueAt (z : TerminalKernel S K) (Q : MetricFlowPair.{u}) : Prop :=
  ∀ P : MetricFlowPair.{u}, IsParabolicTangentFlowAt (S := S) (K := K) (T := T) z P →
    ModelPairIsometricOnNeg P Q

/-- The terminal kernel `z` has a *unique* cylindrical parabolic tangent flow up to
measure-preserving flow isometry on `(-∞, 0)`, realized by a standard weighted cylinder model
`Q` of the prescribed `kind` (`paper/generic-type-i.tex:14566--14568`).  This captures Bamler
parabolic tangent-flow uniqueness (`CylindricalTangentsUniqueAt`) tied to `kind`, without
imposing uniqueness among coherent chart families. -/
def Sec05RestHasUniqueCylindricalTangent (z : TerminalKernel S K) (kind : CylinderKind) : Prop :=
  ∃ Q : MetricFlowPair.{u},
    IsStandardWeightedCylinderPair kind Q ∧
    HasCylindricalTangentFlow (S := S) (K := K) (T := T) z Q ∧
    CylindricalTangentsUniqueAt (S := S) (K := K) (T := T) z Q

/-- Combining existence of a standard cylindrical tangent of type `kind` with parabolic
tangent-flow uniqueness at some model `Q₀` yields `Sec05RestHasUniqueCylindricalTangent`
tied to `kind` (via symmetry and transitivity of `ModelPairIsometricOnNeg`). -/
theorem sec05RestHasUniqueCylindricalTangent_of_has_and_unique
    {z : TerminalKernel S K} {kind : CylinderKind} {Q₀ : MetricFlowPair.{u}}
    (hHas : Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) z kind)
    (hUniq : CylindricalTangentsUniqueAt (S := S) (K := K) (T := T) z Q₀) :
    Sec05RestHasUniqueCylindricalTangent (S := S) (K := K) (T := T) z kind := by
  obtain ⟨Q, hQ_std, P₀, hP₀_tan, hP₀_Q⟩ := hHas
  have hP₀_Q₀ : ModelPairIsometricOnNeg P₀ Q₀ := hUniq P₀ hP₀_tan
  refine ⟨Q, hQ_std, ⟨P₀, hP₀_tan, hP₀_Q⟩, ?_⟩
  intro P hP_tan
  exact ((hUniq P hP_tan).trans hP₀_Q₀.symm).trans hP₀_Q

/-- A pointed smooth weighted model `(L, μ)` is measure-preservingly isometric to the
concrete slice model `Z` of a cylinder kind.  This is the comparison used for the smooth
slice convergence in the second assertion of `prop:br-qualitative-entry`. -/
def WeightedModelIsometricToCarrier (Z : Sec05RestCylinderModel.{u})
    (L : CheegerGromovCompactness.PointedRiemannianManifold.{u, 0, 0} Sec05RestI3)
    (μ : @Measure L.M (@borel L.M L.topology)) : Prop := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace E3 L.M := L.charted
  letI : IsManifold Sec05RestI3 ∞ L.M := L.smooth
  letI : MeasurableSpace L.M := borel L.M
  letI : TopologicalSpace Z.Carrier := Z.top
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) Z.Carrier := Z.charted
  letI : IsManifold CylinderI ∞ Z.Carrier := Z.smooth
  letI : MeasurableSpace Z.Carrier := borel Z.Carrier
  exact ∃ e : L.M ≃ Z.Carrier,
    (∀ x y : L.M, riemannianEDistOf (I := Sec05RestI3) L.metric x y =
      riemannianEDistOf (I := CylinderI) Z.metric (e x) (e y)) ∧
    Measurable e ∧ Measure.map e μ = Z.measure

/-- For every sequence of backward durations tending to zero there is a subsequence whose
parabolically rescaled terminal pairs `F`-converge on compact negative-time intervals to the
fixed weighted cylinder flow `Q`, and whose normalized slices at `T - τ` converge smoothly
with potential on compact domains to the slice model `Z` of the same kind. -/
def EveryScaleHasCylindricalSubsequence (z : TerminalKernel S K)
    (kind : CylinderKind) (Q : MetricFlowPair.{u}) : Prop :=
  ∀ (τseq : ℕ → ℝ) (hτ : ∀ n, 0 < τseq n ∧ τseq n < T),
    Tendsto τseq atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (P_seq : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
        (C : SeqPairCorrespondence (fun k => P_seq (φ k)) P_lim),
        StrictMono φ ∧
        (∀ k : ℕ, IsRescaledTerminalPair (S := S) (K := K) (T := T) z
          ((τseq (φ k))⁻¹) (inv_pos.mpr (hτ (φ k)).1) (P_seq (φ k))) ∧
        P_lim.I = Set.Iio 0 ∧ P_lim.X.I = Set.Iio 0 ∧
        FConvergesOnCompactIntervalsWithin (fun k => P_seq (φ k)) P_lim C ∅ ∧
        ModelPairIsometricOnNeg P_lim Q ∧
        ∃ (x0 : ℕ → M)
          (Lm : CheegerGromovCompactness.PointedRiemannianManifold.{u, 0, 0} Sec05RestI3)
          (μ : @Measure Lm.M (@borel Lm.M Lm.topology)) (ρ : Lm.M → ℝ)
          (Z : Sec05RestCylinderModel.{u}),
          IsCanonicalCylinderModel Z kind ∧ Z.kind = kind ∧
          SmoothWeightedSliceConverges (S := S) (K := K) z
            (fun k => τseq (φ k)) (fun k => k) x0 Lm μ ρ ∧
          WeightedModelIsometricToCarrier Z Lm μ

/-- The UNSCALED curvature-blow-up hypothesis of `prop:br-qualitative-entry` (line 997):
`t_i -> T` and `|Rm|(x_i,t_i) -> infinity`, with no factor `T - t_i`. -/
def HasCurvatureBlowUpPoles (x : ℕ → M) (t : ℕ → ℝ) : Prop :=
  (∀ i, t i ∈ Set.Ico 0 T) ∧ Tendsto t atTop (𝓝 T) ∧
    Tendsto (fun i => riemannNormAt (S.base.metric (t i)) (x i)) atTop atTop

/-- The SCALED Type II curvature-blow-up hypothesis of line 1856:
`(T - t_i) |Rm|(p_i,t_i) -> infinity`. -/
def HasScaledCurvatureBlowUpPoles (x : ℕ → M) (t : ℕ → ℝ) : Prop :=
  (∀ i, t i ∈ Set.Ico 0 T) ∧ Tendsto t atTop (𝓝 T) ∧
    Tendsto (fun i => (T - t i) * riemannNormAt (S.base.metric (t i)) (x i)) atTop atTop

/-- Regular poles `(x_i,t_i)` whose conjugate heat measures converge to the terminal kernel
`z` on every fixed earlier regular slice (manuscript lines 997--1001 and 1050--1060). -/
def RegularPolesConvergeTo (_h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (x : ℕ → M) (t : ℕ → ℝ) (z : TerminalKernel S K) : Prop :=
  ∃ _ht : ∀ i, t i ∈ Set.Ico 0 T,
    Tendsto t atTop (𝓝 T) ∧
      ∀ (s : ℝ) (_hs : s ∈ Set.Ico 0 T) (u : BoundedContinuousFunction M ℝ),
        Tendsto (fun i => ∫ y, u y ∂conjHeatKernelMeasure (S := S) (K := K) (x i) (t i) s)
          atTop (𝓝 (∫ y, u y ∂(z.measureVal s : Measure M)))

/-- The finite-flow setup used by the Section 5 theorems: `S` is the maximal Ricci flow of
`g0` on `[0,T)` with a smooth positive heat kernel `K`. -/
def IsFiniteFlowSetup (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) : Prop :=
  0 < T ∧ IsClosedRicciFlowHeatKernel (S := S) (K := K) ∧
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 = ENNReal.ofReal T ∧
    (∀ t ∈ Set.Ico 0 T,
      S.base.metric t = maximalFlowMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g0 t)

/-- A pointed smooth Bryant blow-up based at the prescribed regular poles `(x_i,t_i)`.  This is
the `HasBryantBlowUp` definition of `DGExt...Bryant.BlowUp`, with the basepoints and times fixed
by the sequence rather than existentially quantified. -/
def HasBryantBlowUpAlong
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (x : ℕ → M) (t : ℕ → ℝ) : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  maximalTime g0 < ⊤ ∧
    ∃ (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
      (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
      (hB : Soliton.IsBryantSoliton h f)
      (p : BryantSpace)
      (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
      (φ : ℕ → PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞),
      (∀ i, 0 ≤ t i ∧ ENNReal.ofReal (t i) < maximalTime g0) ∧
      Tendsto t atTop (𝓝 (maximalTime g0).toReal) ∧
      Tendsto Q atTop atTop ∧
      CheegerGromovCompactness.ExhaustsByOpen (fun i => (φ i).source) ∧
      (∀ i, p ∈ (φ i).source ∧ φ i p = x i) ∧
      ∀ (Kset : Set BryantSpace), IsCompact Kset → ∀ A : ℝ, 0 < A →
        ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          Icc (t i - A / Q i) (t i) ⊆ Ico 0 (maximalTime g0).toReal ∧
          Kset ⊆ (φ i).source ∧
          Nonempty (DifferentialGeometry.Geometry.Metric.Comparison.MetricComparisonOn
            (fun s => Soliton.steadyFlow h f hB.1 s)
            (fun s => scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
            (φ i) Kset (Icc (-A) 0) k η)

/-- `M` is diffeomorphic to the real projective three-space `RP^3`. -/
def IsDiffeomorphicToRP3 : Prop :=
  Nonempty (M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓡 3⟯
    RealProjectiveSpace (EuclideanSpace ℝ (Fin 4)))

/-- The continuous map `S^2 -> M` obtained by restricting a chart `F` to the central section
`x = 0`. -/
noncomputable def centralSphereMap
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞)
    (h0 : ∀ p : SphereTwo, (p, 0) ∈ F.source) : C(SphereTwo, M) where
  toFun p := F (p, 0)
  continuous_toFun := by
    have hsec : Continuous (fun p : SphereTwo => ((p, 0) : CylinderCover)) :=
      continuous_id.prodMk continuous_const
    exact F.contMDiffOn_toFun.continuousOn.comp_continuous hsec (fun p => h0 p)

/-- The central section of a chart is homotopically nontrivial in the component containing its
image (manuscript lines 1544--1552). -/
def CentralSectionNontrivial
    (F : PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞)
    (h0 : ∀ p : SphereTwo, (p, 0) ∈ F.source) : Prop :=
  ¬ (centralSphereMap F h0).Nullhomotopic

end Section05Models

section Section05Statements

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05RestLocalInst3 : MeasurableSpace M := borel M
local instance sec05RestLocalInst4 : BorelSpace M := ⟨rfl⟩

/-- A Ricci flow on a closed three-manifold together with its smooth positive unit-mass heat
kernel, its finite lifespan, and the assertion that the flow is maximal. -/
structure FlowWithKernel where
  /-- The lifespan. -/
  T : ℝ
  /-- Positivity of the lifespan. -/
  hT : 0 < T
  /-- The flow. -/
  S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)
  /-- The heat kernel. -/
  K : M → ℝ → M → ℝ → ℝ
  /-- The closed-flow heat-kernel hypotheses. -/
  hK : IsClosedRicciFlowHeatKernel (S := S) (K := K)
  /-- Maximality of the lifespan for the initial metric. -/
  maximal : maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (S.base.metric 0) =
    ENNReal.ofReal T

/-- The initial metric of a `FlowWithKernel`. -/
def FlowWithKernel.initialMetric (F : FlowWithKernel (M := M)) :
    SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
  F.S.base.metric 0

/-- A sequence of regular poles for a sequence of flows. -/
structure PoleSequence (Fseq : ℕ → FlowWithKernel (M := M)) where
  /-- The spatial basepoints. -/
  x : ℕ → M
  /-- The regular times. -/
  t : ℕ → ℝ
  /-- Each time lies in the corresponding lifespan. -/
  ht : ∀ i, t i ∈ Set.Ico 0 (Fseq i).T

/-- The conjugate heat measures of a pole sequence converge to the terminal kernel `z` on every
fixed earlier regular slice. -/
def PoleHeatMeasuresConvergeTo {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (Fseq : ℕ → FlowWithKernel (M := M))
    (P : PoleSequence (M := M) Fseq) (z : TerminalKernel S K) : Prop :=
  (∀ i, 0 < (Fseq i).T) ∧
    ∀ (s : ℝ) (_hs : s ∈ Set.Ico 0 T) (u : BoundedContinuousFunction M ℝ),
      Tendsto (fun i => ∫ y, u y ∂conjHeatKernelMeasure (S := (Fseq i).S) (K := (Fseq i).K)
        (P.x i) (P.t i) s) atTop (𝓝 (∫ y, u y ∂(z.measureVal s : Measure M)))

/-- The 2-dimensional Hausdorff (surface) measure of a set in a Riemannian manifold. -/
noncomputable def surfaceArea (g : SmoothRiemannianMetric
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (Ssurface : Set M) : ℝ≥0∞ := by
  letI : MetricSpace M := inducedMetricSpace g
  exact Measure.hausdorffMeasure 2 Ssurface

/-- The sharp Type I bound at a pole sequence: every subsequential limit of
`(T_i - t_i) |Rm|` is at most one. -/
def SharpTypeIBoundAtPoles (_g0 : SmoothRiemannianMetric
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (Fseq : ℕ → FlowWithKernel (M := M))
    (P : PoleSequence (M := M) Fseq) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ((Fseq i).T - P.t i) * riemannNormAt ((Fseq i).S.base.metric (P.t i)) (P.x i) ≤ 1 + ε

/-- The reference-flow equality statement at the terminal kernel: there are regular poles
approaching `z` along which both `(T-t)R` and `(T-t)|Rm|` tend to one. -/
def ReferenceSharpnessAtTerminal {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (z : TerminalKernel S K) : Prop :=
  ∃ (x : ℕ → M) (t : ℕ → ℝ),
    (∀ i, t i ∈ Set.Ico 0 T) ∧ Tendsto t atTop (𝓝 T) ∧
      RegularPolesConvergeTo (S := S) (K := K) (T := T) (hT := hT) h x t z ∧
      Filter.limsup (fun i => (T - t i) *
        DifferentialGeometry.Geometry.Curvature.metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (S.base.metric (t i)) (x i)) atTop = 1 ∧
      Filter.limsup (fun i => (T - t i) * riemannNormAt (S.base.metric (t i)) (x i)) atTop = 1

end Section05Statements

section Section05MoreStatements

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05RestLocalInst5 : MeasurableSpace M := borel M
local instance sec05RestLocalInst6 : BorelSpace M := ⟨rfl⟩

/-- `C^infty` convergence of a sequence of smooth metrics to a limit metric. -/
def SmoothMetricsConverge
    (gseq : ℕ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : Prop :=
  CheegerGromovCompactness.MetricCInfConvergenceOnCompacts (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (M := M) gseq g g

/-- The reference flow starts at `g0` and is its maximal flow. -/
def IsMaximalFlowOf {T : ℝ} {hT : 0 < T}
    (g0 : SmoothRiemannianMetric Sec05RestI3 M)
    (S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) : Prop :=
  ∀ t ∈ Set.Ico 0 T, S.base.metric t = maximalFlowMetric (I := Sec05RestI3) g0 t

/-- `z` has a Type I neighborhood: uniformly over all nearby flows whose regular poles have
heat measures converging to `z`, the curvature product `(T_i - t_i)|Rm|` is bounded by a
constant independent of the flow, the pole and the time. -/
def HasTypeINeighborhoodAt {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel S K) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (Fseq : ℕ → FlowWithKernel (M := M))
    (P : PoleSequence (M := M) Fseq),
    SmoothMetricsConverge (M := M) (fun i => (Fseq i).initialMetric) (S.base.metric 0) →
    Tendsto (fun i => (Fseq i).T) atTop (𝓝 T) →
    Tendsto P.t atTop (𝓝 T) →
    PoleHeatMeasuresConvergeTo (M := M) (T := T) (hT := hT) (S := S) (K := K) Fseq P z →
    ∀ᶠ i in atTop,
      ((Fseq i).T - P.t i) * riemannNormAt ((Fseq i).S.base.metric (P.t i)) (P.x i) ≤ C


/-- The pointwise velocity error `dF_s(-(x/2) partial_x) - partial_s F_s`, measured in the
target chart at `F_s z`.  This is the quantity whose `C^k` norm tends to zero in
`thm:qualitative-coherent-cylinder` (lines 1870--1875), with the sign convention that the
material velocity is `-x/2 partial_x`. -/
noncomputable def chartVelocityError
    (F : ℝ → PartialDiffeomorph CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) CylinderCover M ∞)
    (s : ℝ) (z : CylinderCover) : ℝ :=
  let dF : EuclideanSpace ℝ (Fin 3) :=
    mfderiv CylinderI 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y => F s y) z
      (-(z.2 / 2) • DifferentialGeometry.Geometry.Operator.gradFun (I := CylinderI)
        cylinderCoverMetric (fun y : CylinderCover => y.2) z)
  let dt : EuclideanSpace ℝ (Fin 3) :=
    deriv (fun t : ℝ => extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F s z) (F t z)) s
  ‖dF - dt‖

section QuotientCharts

variable (Z : Sec05RestCylinderModel)
variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel S K}

/-- The `C^k` jet norm of a scalar on `Z.Carrier` at a point. -/
noncomputable def scalarJetNormAtZ (k : ℕ) (f : Z.Carrier → ℝ) (x : Z.Carrier) : ℝ :=
  sSup { ‖iteratedFDeriv ℝ r (fun y => f ((extChartAt CylinderI x).symm y))
      (extChartAt CylinderI x x)‖ | (r : ℕ) (_hr : r ≤ k) }

/-- The `C^k` norm of a scalar on a compact subset of `Z.Carrier`. -/
noncomputable def scalarCkNormOnZ (Kc : Set Z.Carrier) (k : ℕ)
    (f : Z.Carrier → ℝ) : ℝ :=
  sSup { scalarJetNormAtZ Z k f x | x ∈ Kc }

/-- The open target of a chart from `Z.Carrier` to `M`. -/
noncomputable def targetOpensZ
    (F : PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞) : TopologicalSpace.Opens M :=
  ⟨F.target, F.open_target⟩

/-- The open source of a chart from `Z.Carrier` to `M`. -/
noncomputable def sourceOpensZ
    (F : PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞) :
    TopologicalSpace.Opens Z.Carrier :=
  ⟨F.source, F.open_source⟩

/-- Restriction of the model metric `Z.metric` to an open subset. -/
noncomputable def restrictModelMetric (U : TopologicalSpace.Opens Z.Carrier) :
    SmoothRiemannianMetric CylinderI U :=
  (DifferentialGeometry.Geometry.Metric.SmoothRiemannianMetricOn.ofMetric
    (I := CylinderI) Z.metric U).restrictOpen U (le_refl U)

/-- The pullback of an ambient metric to the source of a chart from `Z.Carrier`. -/
noncomputable def pullbackMetricZ
    (g : SmoothRiemannianMetric Sec05RestI3 M)
    (F : PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞) :
    SmoothRiemannianMetric CylinderI (sourceOpensZ Z F) :=
  Diffeomorph.pullbackMetricCross (restrictTargetMetric g (targetOpensZ Z F))
    F.sourceTargetDiffeomorph

/-- The normalized pullback metric `tau^{-1} F^* g`. -/
noncomputable def scaledPullbackMetricZ
    (g : SmoothRiemannianMetric Sec05RestI3 M)
    (F : PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞) (τ : ℝ) :
    SmoothRiemannianMetric CylinderI (sourceOpensZ Z F) := by
  classical
  exact if h : 0 < τ then scaleMetric (τ⁻¹) (inv_pos.mpr h) (pullbackMetricZ Z g F)
    else pullbackMetricZ Z g F

/-- The compact part of a chart source lying over a compact set of `Z.Carrier`. -/
noncomputable def compactSubsetZ
    (F : PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞) (K : Set Z.Carrier) :
    Set (sourceOpensZ Z F) :=
  {x | (x : Z.Carrier) ∈ K}

/-- The `C^k` error of the normalized pullback metric against `Z.metric`. -/
noncomputable def metricChartErrorZ
    (g : SmoothRiemannianMetric Sec05RestI3 M)
    (F : PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞)
    (τ : ℝ) (k : ℕ) (K : Set Z.Carrier) : ℝ :=
  CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderI) (compactSubsetZ Z F K) k
    (scaledPullbackMetricZ Z g F τ)
    (restrictModelMetric Z (sourceOpensZ Z F)) (restrictModelMetric Z (sourceOpensZ Z F))

/-- The pulled-back potential, extended by zero off the chart source. -/
noncomputable def pulledBackPotentialZ (f : M → ℝ)
    (F : PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞) (q : Z.Carrier) : ℝ := by
  classical
  exact if _h : q ∈ F.source then f (F q) - Z.potential q else 0

/-- The `C^k` error of the pulled-back terminal potential against `Z.potential`. -/
noncomputable def potentialChartErrorZ (f : M → ℝ)
    (F : PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞) (k : ℕ) (K : Set Z.Carrier) : ℝ :=
  scalarCkNormOnZ Z K k (pulledBackPotentialZ Z f F)

/-- The axial Euler field `(1/4) grad(|x|^2)`, equal to `(x/2) partial_x` on the cover and
well defined on both quotients. -/
noncomputable def axialEuler (q : Z.Carrier) : TangentSpace CylinderI q :=
  (1 / 4 : ℝ) • DifferentialGeometry.Geometry.Operator.gradFun (I := CylinderI) Z.metric
    (fun y : Z.Carrier => (Z.absAxial y) ^ 2) q

/-- The pointwise velocity error on `Z.Carrier`. -/
noncomputable def chartVelocityErrorZ
    (F : ℝ → PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞) (s : ℝ) (q : Z.Carrier) : ℝ :=
  let dF : E3 :=
    mfderiv CylinderI Sec05RestI3 (fun y => F s y) q (-(axialEuler Z q))
  let dt : E3 :=
    deriv (fun t : ℝ => extChartAt Sec05RestI3 (F s q) (F t q)) s
  ‖dF - dt‖

/-- The chart family in `thm:qualitative-coherent-cylinder`, for a fixed concrete quotient
model `Z`. -/
structure CylinderAsymptoticChart where
  /-- The model is the canonical one. -/
  canonical : IsCanonicalCylinderModel Z Z.kind
  /-- The radius `L(s)` of the chart domain. -/
  L : ℝ → ℝ
  /-- The chart embeddings. -/
  F : ℝ → PartialDiffeomorph CylinderI Sec05RestI3 Z.Carrier M ∞
  /-- `L` is smooth. -/
  smoothL : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ L
  /-- `L` is nondecreasing. -/
  monotoneL : Monotone L
  /-- `L(s) -> infinity`. -/
  tendstoL : Tendsto L atTop atTop
  /-- The source of `F_s` is `{|x| < L(s)}`. -/
  source_eq : ∀ s, (F s).source = {q : Z.Carrier | Z.absAxial q < L s}
  /-- Joint smooth dependence of the chart family on `s`. -/
  joint_smooth : ∀ q : Z.Carrier, ∀ᶠ s in atTop,
    q ∈ (F s).source ∧ ContMDiff 𝓘(ℝ, ℝ) Sec05RestI3 ∞ (fun t => F t q)
  /-- Convergence of the normalized pullback metric. -/
  metric_conv : ∀ (K : Set Z.Carrier), IsCompact K → ∀ k : ℕ,
    Tendsto (fun s => metricChartErrorZ Z (S.base.metric (T - Real.exp (-s))) (F s)
      (Real.exp (-s)) k K) atTop (𝓝 0)
  /-- Convergence of the pulled-back potential. -/
  potential_conv : ∀ (Kc : Set Z.Carrier), IsCompact Kc → ∀ k : ℕ,
    Tendsto (fun s => potentialChartErrorZ Z
      (terminalKernelPotential (S := S) (K := K) z (T - Real.exp (-s))) (F s) k Kc)
      atTop (𝓝 0)
  /-- Convergence of the chart velocity. -/
  velocity_conv : ∀ (K : Set Z.Carrier), IsCompact K → ∀ k : ℕ,
    Tendsto (fun s => scalarCkNormOnZ Z K k
      (fun q => chartVelocityErrorZ Z F s q)) atTop (𝓝 0)
  /-- Weak convergence of the pushed-forward model measures to the terminal measures. -/
  measure_conv : ∀ (u : BoundedContinuousFunction M ℝ),
    Tendsto (fun s => (∫ q, u (F s q) ∂Z.measure) -
      ∫ y, u y ∂(z.measureVal (T - Real.exp (-s)) : Measure M)) atTop (𝓝 0)

end QuotientCharts

/-- Proposition `prop:br-qualitative-entry` (lines 997--1108). -/
def PropBrQualitativeEntryStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K),
    letI : BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M := hSetup.2.1.1
    HasTypeIISingularity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 →
    ∀ (z : TerminalKernel S K) (x : ℕ → M) (t : ℕ → ℝ),
      RegularPolesConvergeTo (S := S) (K := K) (T := T) (hT := hT) hSetup.2.1 x t z →
      HasCurvatureBlowUpPoles (S := S) (T := T) x t →
      ∃ (kind : CylinderKind) (Q : MetricFlowPair.{u}),
        (kind = CylinderKind.cover ∨ kind = CylinderKind.antipodal ∨
          kind = CylinderKind.diagonal) ∧
        IsStandardWeightedCylinderPair kind Q ∧
        CylindricalTangentsUniqueAt (S := S) (K := K) (T := T) z Q ∧
        EveryScaleHasCylindricalSubsequence (S := S) (K := K) (T := T) z kind Q

/-- Corollary `cor:any-cyl-kernel` (lines 1109--1115). -/
def CorAnyCylKernelStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (_hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K)
    (z : TerminalKernel S K) (kind : CylinderKind),
    ∀ Q : MetricFlowPair.{u}, IsStandardWeightedCylinderPair kind Q →
      HasCylindricalTangentFlow (S := S) (K := K) (T := T) z Q →
        CylindricalTangentsUniqueAt (S := S) (K := K) (T := T) z Q ∧
          EveryScaleHasCylindricalSubsequence (S := S) (K := K) (T := T) z kind Q

/-- The sharp Type I bound theorem at a product `RP^2 x R` tangent (lines 1244--1543). -/
def Sec05Unnumbered1246Statement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K)
    (Fseq : ℕ → FlowWithKernel (M := M)) (P : PoleSequence (M := M) Fseq)
    (z : TerminalKernel S K),
    SmoothMetricsConverge (M := M) (fun i => (Fseq i).initialMetric) g0 →
    Tendsto (fun i => (Fseq i).T) atTop (𝓝 T) →
    Tendsto P.t atTop (𝓝 T) →
    PoleHeatMeasuresConvergeTo (M := M) (T := T) (hT := hT) (S := S) (K := K) Fseq P z →
    Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) z CylinderKind.antipodal →
    SharpTypeIBoundAtPoles (M := M) g0 Fseq P ∧
      (¬ HasBryantBlowUpAlong (M := M) g0 P.x P.t) ∧
      HasTypeINeighborhoodAt (S := S) (K := K) z ∧
      ReferenceSharpnessAtTerminal (M := M) (S := S) (K := K) hSetup.2.1 z

/-- Some sequence of normalized tangent charts of `z` has central spheres which are
homotopically nontrivial in their component. -/
def HasEssentialCentralSphere {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel S K) : Prop :=
  ∃ (τseq : ℕ → ℝ) (F : ℕ → PartialDiffeomorph CylinderI Sec05RestI3 CylinderCover M ∞)
    (L : ℕ → ℝ),
    (∀ i, 0 < τseq i ∧ τseq i < T) ∧ Tendsto τseq atTop (𝓝 0) ∧ Tendsto L atTop atTop ∧
      (∀ i, (F i).source = cylinderCoverBall (L i)) ∧
      (∀ (Kc : Set CylinderCover), IsCompact Kc → ∀ k : ℕ,
        Tendsto (fun i => metricChartError (S.base.metric (T - τseq i)) (F i)
          (τseq i) k Kc) atTop (𝓝 0)) ∧
      (∀ (Kc : Set CylinderCover), IsCompact Kc → ∀ k : ℕ,
        Tendsto (fun i => potentialChartError
          (terminalKernelPotential (S := S) (K := K) z (T - τseq i)) (F i)
          CylinderKind.cover k Kc) atTop (𝓝 0)) ∧
      ∃ h0 : ∀ (i : ℕ) (p : SphereTwo), (p, 0) ∈ (F i).source,
        ∀ i, ¬ (centralSphereMap (F i) (h0 i)).Nullhomotopic

/-- The topological alternatives of the Section 1 theorem and of
`Sec05Unnumbered1544Statement`: product `RP^2 x R`, an ordinary cylinder with essential
central sphere, or an axially reflected cylinder on a component not diffeomorphic to `RP^3`. -/
def CylinderTopologyExcludesBryant {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel S K) (kind : CylinderKind) : Prop :=
  (kind = CylinderKind.antipodal) ∨
    (kind = CylinderKind.cover ∧ HasEssentialCentralSphere (S := S) (K := K) z) ∨
    (kind = CylinderKind.diagonal ∧ ¬ IsDiffeomorphicToRP3 (M := M))

/-- Section 1 unnumbered Theorem, lines 310--331: topological exclusion of Bryant blow-ups at a
finite first singular time. -/
def TopologicalExclusionStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K),
    ∀ (z : TerminalKernel S K) (x : ℕ → M) (t : ℕ → ℝ),
      RegularPolesConvergeTo (S := S) (K := K) (T := T) (hT := hT)
        hSetup.2.1 x t z →
      ∀ kind : CylinderKind,
        Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) z kind →
          CylinderTopologyExcludesBryant (S := S) (K := K) (T := T) z kind →
            ¬ HasBryantBlowUpAlong (M := M) g0 x t

/-- The sharp Type I bound theorem at an ordinary essential cylinder or an axially reflected
cylinder on a component not diffeomorphic to `RP^3` (lines 1544--1854). -/
def Sec05Unnumbered1544Statement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (_hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K)
    (Fseq : ℕ → FlowWithKernel (M := M)) (P : PoleSequence (M := M) Fseq)
    (z : TerminalKernel S K) (kind : CylinderKind),
    SmoothMetricsConverge (M := M) (fun i => (Fseq i).initialMetric) g0 →
    Tendsto (fun i => (Fseq i).T) atTop (𝓝 T) →
    Tendsto P.t atTop (𝓝 T) →
    PoleHeatMeasuresConvergeTo (M := M) (T := T) (hT := hT) (S := S) (K := K) Fseq P z →
    Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) z kind →
    ((kind = CylinderKind.cover ∧ HasEssentialCentralSphere (S := S) (K := K) (T := T) z) ∨
      (kind = CylinderKind.diagonal ∧ ¬ IsDiffeomorphicToRP3 (M := M))) →
    SharpTypeIBoundAtPoles (M := M) g0 Fseq P ∧
      ¬ HasBryantBlowUpAlong (M := M) g0 P.x P.t

end Section05MoreStatements

section Section05FinalStatements

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05RestLocalInst7 : MeasurableSpace M := borel M
local instance sec05RestLocalInst8 : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-- The surface is homeomorphic to the round two-sphere. -/
def IsSphereSurface (Ssurface : Set M) : Prop :=
  Nonempty (Ssurface ≃ₜ SphereTwo)

/-- The surface is homeomorphic to the real projective plane. -/
def IsProjectivePlaneSurface (Ssurface : Set M) : Prop :=
  Nonempty (Ssurface ≃ₜ RealProjectivePlane)

/-- The surface has a continuous nonvanishing normal field, i.e. it is two-sided.  This is the
normal-line triviality condition used for the central projective planes: the section
`x ↦ (x, n x)` is continuous *into the tangent bundle* over the surface (not merely its
model-coordinate expression), it is nowhere zero, and it is orthogonal to the velocity of
every smooth curve lying in the surface. -/
def IsTwoSidedSurface (g : SmoothRiemannianMetric Sec05RestI3 M) (Ssurface : Set M) : Prop :=
  ∃ n : (x : M) → TangentSpace Sec05RestI3 x,
    (∀ x ∈ Ssurface, n x ≠ 0) ∧
      ContinuousOn (fun x : M => (⟨x, n x⟩ : TangentBundle Sec05RestI3 M)) Ssurface ∧
      ∀ (γ : ℝ → M) (t : ℝ), ContMDiff 𝓘(ℝ, ℝ) Sec05RestI3 ∞ γ →
        (∀ s : ℝ, γ s ∈ Ssurface) →
        g.inner (γ t) (n (γ t))
          (mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) = 0

/-- The topological type of the material surface for each cylinder model. -/
def SurfaceTopology (g : SmoothRiemannianMetric Sec05RestI3 M) (kind : CylinderKind)
    (Ssurface : Set M) : Prop :=
  match kind with
  | CylinderKind.cover => IsSphereSurface (M := M) Ssurface
  | CylinderKind.antipodal =>
      IsProjectivePlaneSurface (M := M) Ssurface ∧ IsTwoSidedSurface (M := M) g Ssurface
  | CylinderKind.diagonal =>
      IsProjectivePlaneSurface (M := M) Ssurface ∧ ¬ IsTwoSidedSurface (M := M) g Ssurface

/-- A point stays at bounded parabolic distance from a sequence of centers of `z` for all
sufficiently late times. -/
def StaysBoundedFor (z : TerminalKernel S K) (q : M) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T,
    ∃ (_ht0 : 0 < t) (htT : t < T) (o : M),
      IsH3CenterAt (S := S) (K := K) (T := T) z t o ∧
        riemannianEDistOf (I := Sec05RestI3)
          (scaleMetric ((T - t)⁻¹) (inv_pos.mpr (sub_pos.mpr htT)) (S.base.metric t)) q o ≤
            ENNReal.ofReal C

/-- The material surface stays at bounded parabolic distance from a center of `z` for all
sufficiently late times, uniformly in the surface point. -/
def StaysBoundedNearCenters (z : TerminalKernel S K) (Ssurface : Set M) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Ssurface, ∀ᶠ t in 𝓝[<] T,
    ∃ (_ht0 : 0 < t) (htT : t < T) (o : M),
      IsH3CenterAt (S := S) (K := K) (T := T) z t o ∧
        riemannianEDistOf (I := Sec05RestI3)
          (scaleMetric ((T - t)⁻¹) (inv_pos.mpr (sub_pos.mpr htT)) (S.base.metric t)) q o ≤
            ENNReal.ofReal C

/-- The chart conclusion of `thm:qualitative-coherent-cylinder`: a canonical weighted
cylinder model with a smooth family of embeddings `F_s` whose normalized pullback metric,
potential and velocity converge to the model on compact domains, and whose central section
stays within the bounded distance `sqrt(2 H_3) + 1` of every `H_3`-center. -/
def HasQualitativeCylinderChart (z : TerminalKernel S K) : Prop :=
  ∃ Z : Sec05RestCylinderModel.{u}, IsCanonicalCylinderModel Z Z.kind ∧
    (Z.kind = CylinderKind.cover ∨ Z.kind = CylinderKind.antipodal ∨
      Z.kind = CylinderKind.diagonal) ∧
    ∃ Cchart : CylinderAsymptoticChart (T := T) (hT := hT) (S := S) (K := K) (z := z) Z,
      ∀ (s : ℝ) (o : M), 0 < s → T - Real.exp (-s) ∈ Set.Ico 0 T →
        IsH3CenterAt (S := S) (K := K) (T := T) z (T - Real.exp (-s)) o →
          ∃ q : Z.Carrier, Z.absAxial q = 0 ∧
            riemannianEDistOf (I := Sec05RestI3)
              (scaleMetric (Real.exp s) (Real.exp_pos s)
                (S.base.metric (T - Real.exp (-s)))) (Cchart.F s q) o ≤
              ENNReal.ofReal (Real.sqrt (2 * H3Const) + 1)

/-- Theorem `thm:qualitative-coherent-cylinder` (lines 1855--1988). -/
def ThmQualitativeCoherentCylinderStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric Sec05RestI3 M)
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K),
    letI : BoundarylessManifold Sec05RestI3 M := hSetup.2.1.1
    HasTypeIISingularity (I := Sec05RestI3) (M := M) g0 →
    ∀ (z : TerminalKernel S K) (x : ℕ → M) (t : ℕ → ℝ),
      RegularPolesConvergeTo (S := S) (K := K) (T := T) (hT := hT) hSetup.2.1 x t z →
      HasScaledCurvatureBlowUpPoles (S := S) (T := T) x t →
      HasQualitativeCylinderChart (S := S) (K := K) (T := T) z ∧
        ∀ z' : TerminalKernel S K,
          (∃ kind : CylinderKind,
            Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) z' kind) →
            HasQualitativeCylinderChart (S := S) (K := K) (T := T) z'

/-- Corollary `cor:qualitative-material-surface` (lines 1989--2130). -/
def CorQualitativeMaterialSurfaceStatement : Prop :=
  ∀ (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K),
    letI : BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M := hSetup.2.1.1
    HasTypeIISingularity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 →
    ∀ (z : TerminalKernel S K) (kind : CylinderKind),
      Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) z kind →
        ∃ Ssurface : Set M,
          IsEmbeddedSlice (I := Sec05RestI3) 2 Ssurface ∧
            SurfaceTopology (S.base.metric 0) kind Ssurface ∧
            StaysBoundedNearCenters z Ssurface ∧
            (∀ q : M, q ∈ Ssurface ↔ StaysBoundedFor (S := S) (K := K) (T := T) z q) ∧
            Tendsto (fun t : ℝ => (surfaceArea (M := M) (S.base.metric t) Ssurface).toReal /
              (T - t)) (𝓝[<] T) (𝓝 (8 * Real.pi / (CylinderKind.groupOrder kind : ℝ))) ∧
            Tendsto (fun t : ℝ => sSup
              { |(T - t) * metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                  (S.base.metric t) q - 1| | q ∈ Ssurface }) (𝓝[<] T) (𝓝 0) ∧
            ∀ (s : ℝ) (_hs : s ∈ Set.Ico 0 T) (u : BoundedContinuousFunction M ℝ) (ε : ℝ),
              0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ q ∈ Ssurface,
                |∫ y, u y ∂conjHeatKernelMeasure (S := S) (K := K) q t s -
                  ∫ y, u y ∂(z.measureVal s : Measure M)| < ε

end Section05FinalStatements

end GenericTypeI
