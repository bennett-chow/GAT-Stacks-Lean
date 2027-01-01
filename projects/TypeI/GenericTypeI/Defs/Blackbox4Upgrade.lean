module

public import GenericTypeI.Defs.Blackbox4Preview
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Topology.Manifold.ModelHomeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import DifferentialGeometry.Topology.Manifold.LinearRechart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientPullback
public import DifferentialGeometry.Geometry.Metric.ModelChange
public import DifferentialGeometry.Geometry.Curvature.ModelChange
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Black Box 4: universe- and model-polymorphic Brendle Theorem 1.3

This file upgrades the statement of Brendle's Theorem 1.3 from the hard-coded
`PointedFlowData.{0,0,0} (I := CylI)` form in `Blackbox4Preview.lean` to

* an arbitrary universe `u` for the underlying manifold,
* the model `ThreeModel = 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))` used by `Section01.lean`,

and proves that this formulation is equivalent to the `CylI` formulation.

The main mathematical input is that the model spaces `EuclideanSpace ℝ (Fin 3)` and
`EuclideanSpace ℝ (Fin 2) × ℝ` are linearly isometric, and that the product model
`CylI = (𝓡 2).prod 𝓘(ℝ, ℝ)` is the same model with corners as the self model
`𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)` up to a smooth recharting.  Mathlib's product
norm on `EuclideanSpace ℝ (Fin 2) × ℝ` is the supremum norm, so the coordinate map
is *not* a linear isometry for that norm; it is a linear isometry for the Euclidean
(`L²`) product norm and a continuous linear equivalence for the default norm.  The
explicit linear isometry for the `L²` product norm is `threeSpaceEquivCyl`; only the
continuous linear equivalence `threeSpaceEquivCylCL` is needed for the manifold transport.

Sources: Brendle, *Ancient solutions to the Ricci flow in dimension 3*,
Acta Math. 225 (2020), Theorem 1.3 (p. 2), arXiv:1811.02559v3 `main.thm.c`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open _root_.Bundle Set
open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Surgery.Topology
open GenericTypeI.BrendleCylinder
open DifferentialGeometry.RicciFlow.Soliton
open scoped _root_.Manifold ContDiff ENNReal

namespace GenericTypeI

abbrev BB4CylH := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ

/-- The self model with corners on the product space; propositionally equal to `CylI`. -/
abbrev CylSelf := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)

theorem cylI_eq_self : CylI = CylSelf := by
  rw [CylI, CylSelf, modelWithCornersSelf_prod]

/-- The identity homeomorphism between the tagged product `ModelProd` and the product. -/
def cylBridgeHome : BB4CylH ≃ₜ (EuclideanSpace ℝ (Fin 2) × ℝ) := Homeomorph.refl _

/-- Recharting from the product model `CylI` to the self model `CylSelf`. -/
def cylI_to_cylSelf {M : Type*} [TopologicalSpace M]
    [ChartedSpace BB4CylH M] [IsManifold CylI ∞ M] :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) M :=
      ChartedSpace.transHomeomorph (M := M) cylBridgeHome
    M ≃ₘ⟮CylI, CylSelf⟯ M := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) M :=
    ChartedSpace.transHomeomorph (M := M) cylBridgeHome
  letI : IsManifold CylSelf ∞ M :=
    ChartedSpace.isManifold_transHomeomorph (I := CylI) (J := CylSelf)
      cylBridgeHome (by intro x; rfl)
  exact ChartedSpace.transHomeomorphDiffeomorph (M := M) CylI CylSelf
    cylBridgeHome (by intro x; rfl) ∞

/-- Recharting from the self model `CylSelf` to the product model `CylI`. -/
def cylSelf_to_cylI {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) M] [IsManifold CylSelf ∞ M] :
    letI : ChartedSpace BB4CylH M :=
      ChartedSpace.transHomeomorph (M := M) cylBridgeHome.symm
    M ≃ₘ⟮CylSelf, CylI⟯ M := by
  letI : ChartedSpace BB4CylH M :=
    ChartedSpace.transHomeomorph (M := M) cylBridgeHome.symm
  letI : IsManifold CylI ∞ M :=
    ChartedSpace.isManifold_transHomeomorph (I := CylSelf) (J := CylI)
      cylBridgeHome.symm (by intro x; rfl)
  exact ChartedSpace.transHomeomorphDiffeomorph (M := M) CylSelf CylI
    cylBridgeHome.symm (by intro x; rfl) ∞

end GenericTypeI

namespace GenericTypeI

/-- The one-dimensional Euclidean space is linearly isometric to `ℝ`. -/
def euclideanOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The coordinate identification `(x₀,x₁,x₂) ↦ ((x₀,x₁),x₂)`, as a continuous linear
equivalence for the default (supremum) product norm. -/
def threeSpaceEquivCylCL :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (EuclideanSpace.finAddEquivProd (n := 2) (m := 1)).trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _)
      euclideanOneEquivReal)

/-- The inverse coordinate identification, from the product model space to `ℝ³`. -/
def threeSpaceEquivCylInv :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  threeSpaceEquivCylCL.symm

end GenericTypeI

namespace GenericTypeI

universe u

/-- A pointed flow is noncompact, in the topology carried by the `PointedFlowData`. -/
def PointedFlowNoncompactAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  ¬ CompactSpace F.M

/-- Transport a `CylI` flow to the self model `CylSelf` on the product space. -/
def cylSelfOfCylI {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := CylI) D) :
    PointedFlowData.{u, 0, 0} (I := CylSelf) D := by
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace BB4CylH F.M := F.charted
  letI : IsManifold CylI ∞ F.M := F.smooth
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) F.M :=
    ChartedSpace.transHomeomorph (M := F.M) cylBridgeHome
  letI : IsManifold CylSelf ∞ F.M :=
    ChartedSpace.isManifold_transHomeomorph (I := CylI) (J := CylSelf)
      cylBridgeHome (by intro x; rfl)
  exact F.pullback (cylI_to_cylSelf (M := F.M)).symm

/-- Transport a `CylI` flow to `ThreeModel`.  The manifold and the solution are unchanged;
only the model with corners is recharting through the coordinate identification. -/
def threeModelOfCylI {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := CylI) D) :
    PointedFlowData.{u, 0, 0} (I := ThreeModel) D := by
  let G := cylSelfOfCylI F
  letI : TopologicalSpace G.M := G.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) G.M := G.charted
  letI : IsManifold CylSelf ∞ G.M := G.smooth
  letI : SigmaCompactSpace G.M := G.sigmaCompact
  letI : T2Space G.M := G.t2
  letI : T2Space (TangentBundle CylSelf G.M) := G.t2TangentBundle
  letI : ChartedSpace ThreeSpace G.M := linearRechart (M := G.M) threeSpaceEquivCylInv
  letI : IsManifold ThreeModel ∞ G.M :=
    linearRechart_isManifold (M := G.M) threeSpaceEquivCylInv ∞
  exact G.pullback (linearRechartDiffeomorph (M := G.M) threeSpaceEquivCylInv ∞).symm

/-- Transport a `ThreeModel` flow to the self model `CylSelf` on the product space. -/
def cylSelfOfThreeModel {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) D) :
    PointedFlowData.{u, 0, 0} (I := CylSelf) D := by
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace ThreeSpace F.M := F.charted
  letI : IsManifold ThreeModel ∞ F.M := F.smooth
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  letI : T2Space (TangentBundle ThreeModel F.M) := F.t2TangentBundle
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) F.M :=
    linearRechart (M := F.M) threeSpaceEquivCylCL
  letI : IsManifold CylSelf ∞ F.M :=
    linearRechart_isManifold (M := F.M) threeSpaceEquivCylCL ∞
  exact F.pullback (linearRechartDiffeomorph (M := F.M) threeSpaceEquivCylCL ∞).symm

/-- Transport a `ThreeModel` flow to the product model `CylI`. -/
def cylIOfThreeModel {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) D) :
    PointedFlowData.{u, 0, 0} (I := CylI) D := by
  let G := cylSelfOfThreeModel F
  letI : TopologicalSpace G.M := G.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) G.M := G.charted
  letI : IsManifold CylSelf ∞ G.M := G.smooth
  letI : SigmaCompactSpace G.M := G.sigmaCompact
  letI : T2Space G.M := G.t2
  letI : T2Space (TangentBundle CylSelf G.M) := G.t2TangentBundle
  letI : ChartedSpace BB4CylH G.M :=
    ChartedSpace.transHomeomorph (M := G.M) cylBridgeHome.symm
  letI : IsManifold CylI ∞ G.M :=
    ChartedSpace.isManifold_transHomeomorph (I := CylSelf) (J := CylI)
      cylBridgeHome.symm (by intro x; rfl)
  exact G.pullback (cylSelf_to_cylI (M := G.M)).symm

end GenericTypeI

namespace GenericTypeI

universe u

theorem cylSelfOfCylI_noncompact {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := CylI) D)
    (h : PointedFlowNoncompactAt F) :
    PointedFlowNoncompactAt (cylSelfOfCylI F) :=
  letI : TopologicalSpace F.M := F.topology
  (h : ¬ CompactSpace F.M)

theorem cylSelfOfCylI_isAncientKappaSolution {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := CylI) D) {kappa : ℝ}
    (h : IsAncientKappaSolution (I := CylI) kappa F) :
    IsAncientKappaSolution (I := CylSelf) kappa (cylSelfOfCylI F) :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace BB4CylH F.M := F.charted
  letI : IsManifold CylI ∞ F.M := F.smooth
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) F.M :=
    ChartedSpace.transHomeomorph (M := F.M) cylBridgeHome
  letI : IsManifold CylSelf ∞ F.M :=
    ChartedSpace.isManifold_transHomeomorph (I := CylI) (J := CylSelf)
      cylBridgeHome (by intro x; rfl)
  F.pullback_isAncientKappaSolution (cylI_to_cylSelf (M := F.M)).symm h

theorem threeModelOfCylI_noncompact {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := CylI) D)
    (h : PointedFlowNoncompactAt F) :
    PointedFlowNoncompactAt (threeModelOfCylI F) :=
  letI : TopologicalSpace F.M := F.topology
  (h : ¬ CompactSpace F.M)

theorem threeModelOfCylI_isAncientKappaSolution {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := CylI) D) {kappa : ℝ}
    (h : IsAncientKappaSolution (I := CylI) kappa F) :
    IsAncientKappaSolution (I := ThreeModel) kappa (threeModelOfCylI F) :=
  let G := cylSelfOfCylI F
  let hG : IsAncientKappaSolution (I := CylSelf) kappa G :=
    cylSelfOfCylI_isAncientKappaSolution F h
  letI : TopologicalSpace G.M := G.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) G.M := G.charted
  letI : IsManifold CylSelf ∞ G.M := G.smooth
  letI : SigmaCompactSpace G.M := G.sigmaCompact
  letI : T2Space G.M := G.t2
  letI : T2Space (TangentBundle CylSelf G.M) := G.t2TangentBundle
  letI : ChartedSpace ThreeSpace G.M := linearRechart (M := G.M) threeSpaceEquivCylInv
  letI : IsManifold ThreeModel ∞ G.M :=
    linearRechart_isManifold (M := G.M) threeSpaceEquivCylInv ∞
  G.pullback_isAncientKappaSolution
    (linearRechartDiffeomorph (M := G.M) threeSpaceEquivCylInv ∞).symm hG

theorem cylSelfOfThreeModel_noncompact {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) D)
    (h : PointedFlowNoncompactAt F) :
    PointedFlowNoncompactAt (cylSelfOfThreeModel F) :=
  letI : TopologicalSpace F.M := F.topology
  (h : ¬ CompactSpace F.M)

theorem cylSelfOfThreeModel_isAncientKappaSolution {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) D) {kappa : ℝ}
    (h : IsAncientKappaSolution (I := ThreeModel) kappa F) :
    IsAncientKappaSolution (I := CylSelf) kappa (cylSelfOfThreeModel F) :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace ThreeSpace F.M := F.charted
  letI : IsManifold ThreeModel ∞ F.M := F.smooth
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  letI : T2Space (TangentBundle ThreeModel F.M) := F.t2TangentBundle
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) F.M :=
    linearRechart (M := F.M) threeSpaceEquivCylCL
  letI : IsManifold CylSelf ∞ F.M :=
    linearRechart_isManifold (M := F.M) threeSpaceEquivCylCL ∞
  F.pullback_isAncientKappaSolution
    (linearRechartDiffeomorph (M := F.M) threeSpaceEquivCylCL ∞).symm h

theorem cylIOfThreeModel_noncompact {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) D)
    (h : PointedFlowNoncompactAt F) :
    PointedFlowNoncompactAt (cylIOfThreeModel F) :=
  letI : TopologicalSpace F.M := F.topology
  (h : ¬ CompactSpace F.M)

theorem cylIOfThreeModel_isAncientKappaSolution {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) D) {kappa : ℝ}
    (h : IsAncientKappaSolution (I := ThreeModel) kappa F) :
    IsAncientKappaSolution (I := CylI) kappa (cylIOfThreeModel F) :=
  let G := cylSelfOfThreeModel F
  let hG : IsAncientKappaSolution (I := CylSelf) kappa G :=
    cylSelfOfThreeModel_isAncientKappaSolution F h
  letI : TopologicalSpace G.M := G.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) G.M := G.charted
  letI : IsManifold CylSelf ∞ G.M := G.smooth
  letI : SigmaCompactSpace G.M := G.sigmaCompact
  letI : T2Space G.M := G.t2
  letI : T2Space (TangentBundle CylSelf G.M) := G.t2TangentBundle
  letI : ChartedSpace BB4CylH G.M :=
    ChartedSpace.transHomeomorph (M := G.M) cylBridgeHome.symm
  letI : IsManifold CylI ∞ G.M :=
    ChartedSpace.isManifold_transHomeomorph (I := CylSelf) (J := CylI)
      cylBridgeHome.symm (by intro x; rfl)
  G.pullback_isAncientKappaSolution (cylSelf_to_cylI (M := G.M)).symm hG

end GenericTypeI

namespace GenericTypeI

universe u

/-- A flow is isometric to a model flow with target model `I`: a time-independent
diffeomorphism from the model manifold to the underlying manifold pulls back every time
slice of `F` to the corresponding slice of the model metric. -/
def IsFlowIsometricTo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D)
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    (g : ℝ → SmoothRiemannianMetric J N) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace H F.M := F.charted
  letI : IsManifold I ∞ F.M := F.smooth
  letI : T2Space F.M := F.t2
  ∃ Φ : N ≃ₘ⟮J, I⟯ F.M, ∀ t ∈ D.carrier,
    Diffeomorph.pullbackMetricCross (F.S.family.metric t) Φ = g t

/-- The cylinder/quotient alternative of Brendle's Theorem 1.3
(`sources/B/src-1811.02559v3/main.tex`, line 49: "isometric to either a family of shrinking
cylinders (or a quotient thereof)"), for a flow in an arbitrary three-dimensional model `I`:
there exist an extinction parameter `T0 > 0` and a smooth surjective Riemannian covering map
`p : S² × ℝ → F.M` pulling back every time slice `F.S.family.metric t` (`t ∈ D.carrier`) to the
standard shrinking cylinder `2(T0 - t) g_{S²} + dz²`. -/
def IsShrinkingCylinderOrQuotientFlowTo {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace H F.M := F.charted
  letI : IsManifold I ∞ F.M := F.smooth
  letI : T2Space F.M := F.t2
  ∃ (T0 : ℝ) (hT0 : 0 < T0) (p : SpatialNeckCylinder → F.M)
    (hp : IsLocalDiffeomorph CylI I ∞ p),
    IsCoveringMap p ∧ Function.Surjective p ∧
      ∀ t ∈ D.carrier,
        localPullMetric (I := CylI) (J := I) (F.S.family.metric t) p hp =
          shrinkingCylinderFamily T0 hT0 t

/-- The Bryant-soliton alternative of Brendle's Theorem 1.3, for a flow in an arbitrary
three-dimensional model `I`. -/
def IsBryantSolitonFlowTo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D) : Prop :=
  ∃ (h : SmoothRiemannianMetric (𝓘(ℝ, BryantSpace)) BryantSpace)
    (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
    (hBry : IsBryantSoliton h f),
    IsFlowIsometricTo F
      (fun t : ℝ => steadyFlow (I := 𝓘(ℝ, BryantSpace)) h f hBry.1 t)

/-- The cylinder/quotient alternative for a flow in an arbitrary three-dimensional model,
under the name used in the `ThreeModel` statement below.  It is definitionally the same
predicate as `IsShrinkingCylinderOrQuotientFlowTo`. -/
abbrev IsShrinkingCylinderOrQuotientFlowAt {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D) : Prop :=
  IsShrinkingCylinderOrQuotientFlowTo F

/-- The Bryant-soliton alternative for a flow in an arbitrary three-dimensional model,
under the name used in the `ThreeModel` statement below.  It is definitionally the same
predicate as `IsBryantSolitonFlowTo`. -/
abbrev IsBryantSolitonFlowAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D) : Prop :=
  IsBryantSolitonFlowTo F

/-- Brendle, *Ancient solutions to the Ricci flow in dimension 3*, Acta Math. 225 (2020),
Theorem 1.3 (p. 2), in the model `ThreeModel` and at an arbitrary universe `u`. -/
def BrendleThm13StatementAt : Prop :=
  ∀ (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) ancientTimeInterval),
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 →
    PointedFlowNoncompactAt F →
    (∃ κ : ℝ, IsAncientKappaSolution (I := ThreeModel) κ F) →
    IsShrinkingCylinderOrQuotientFlowAt F ∨ IsBryantSolitonFlowAt F

/-- The `CylI` formulation of Brendle's Theorem 1.3 at an arbitrary universe `u`. -/
def BrendleThm13StatementAtCyl : Prop :=
  ∀ (F : PointedFlowData.{u, 0, 0} (I := CylI) ancientTimeInterval),
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 →
    PointedFlowNoncompactAt F →
    (∃ κ : ℝ, IsAncientKappaSolution (I := CylI) κ F) →
    IsShrinkingCylinderOrQuotientFlowAt F ∨ IsBryantSolitonFlowAt F

end GenericTypeI

namespace GenericTypeI

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- Pulling back a cylinder/quotient covering along a model-change diffeomorphism. -/
theorem isShrinkingCylinderOrQuotientFlowTo_of_pullback
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D)
    (G : PointedFlowData.{u, 0, 0} (I := J) D)
    (Phi : F.M ≃ₘ⟮I, J⟯ G.M)
    (hmetric : ∀ t : ℝ, G.S.family.metric t =
      Diffeomorph.pullbackMetricCross (F.S.family.metric t) Phi.symm)
    (hG : IsShrinkingCylinderOrQuotientFlowTo G) :
    IsShrinkingCylinderOrQuotientFlowTo F := by
  obtain ⟨T0, hT0, p, hp, hcov, hsurj, hpull⟩ := hG
  have hcomp_ld : IsLocalDiffeomorph CylI I ∞ ((Phi.symm : G.M → F.M) ∘ p) :=
    DifferentialGeometry.isLocalDiffeomorph_comp Phi.symm.isLocalDiffeomorph hp
  have hcomp_cov : IsCoveringMap ((Phi.symm : G.M → F.M) ∘ p) := fun x => by
    have hx := (hcov (Phi x)).homeomorph_comp Phi.symm.toHomeomorph
    have hpx : Phi.symm.toHomeomorph (Phi x) = x := Phi.symm_apply_apply x
    rw [hpx] at hx
    exact hx.to_isEvenlyCovered_preimage
  refine ⟨T0, hT0, (Phi.symm : G.M → F.M) ∘ p, hcomp_ld, hcomp_cov,
    Phi.symm.surjective.comp hsurj, fun t ht => ?_⟩
  rw [← hpull t ht]
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  rw [localPullMetric_inner, localPullMetric_inner, hmetric t]
  rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric, localPullMetric_inner]
  have hmd1 : MDifferentiableAt J I (Phi.symm : G.M → F.M) (p q) :=
    Phi.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt CylI J p q :=
    hp.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply q hmd1 hmd2 v, mfderiv_comp_apply q hmd1 hmd2 w]
  rfl

/-- Transporting a cylinder/quotient covering forward along a model-change diffeomorphism. -/
theorem isShrinkingCylinderOrQuotientFlowTo_of_pullback_symm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D)
    (G : PointedFlowData.{u, 0, 0} (I := J) D)
    (Phi : F.M ≃ₘ⟮I, J⟯ G.M)
    (hmetric : ∀ t : ℝ, G.S.family.metric t =
      Diffeomorph.pullbackMetricCross (F.S.family.metric t) Phi.symm)
    (hF : IsShrinkingCylinderOrQuotientFlowTo F) :
    IsShrinkingCylinderOrQuotientFlowTo G := by
  obtain ⟨T0, hT0, p, hp, hcov, hsurj, hpull⟩ := hF
  have hcomp_ld : IsLocalDiffeomorph CylI J ∞ ((Phi : F.M → G.M) ∘ p) :=
    DifferentialGeometry.isLocalDiffeomorph_comp Phi.isLocalDiffeomorph hp
  have hcomp_cov : IsCoveringMap ((Phi : F.M → G.M) ∘ p) := fun y => by
    have hy := (hcov (Phi.symm y)).homeomorph_comp Phi.toHomeomorph
    have hpy : Phi.toHomeomorph (Phi.symm y) = y := Phi.apply_symm_apply y
    rw [hpy] at hy
    exact hy.to_isEvenlyCovered_preimage
  refine ⟨T0, hT0, (Phi : F.M → G.M) ∘ p, hcomp_ld, hcomp_cov,
    Phi.surjective.comp hsurj, fun t ht => ?_⟩
  rw [← hpull t ht]
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  rw [localPullMetric_inner, localPullMetric_inner, hmetric t]
  rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric, localPullMetric_inner]
  have hfun : ((Phi.symm : G.M → F.M) ∘ ((Phi : F.M → G.M) ∘ p)) = p := by
    funext z
    exact Phi.symm_apply_apply (p z)
  have hmd_inv : MDifferentiableAt J I (Phi.symm : G.M → F.M) (((Phi : F.M → G.M) ∘ p) q) :=
    Phi.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hmd_comp : MDifferentiableAt CylI J ((Phi : F.M → G.M) ∘ p) q :=
    hcomp_ld.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  rw [← mfderiv_comp_apply q hmd_inv hmd_comp v, ← mfderiv_comp_apply q hmd_inv hmd_comp w]
  change (F.S.family.metric t).inner (((Phi.symm : G.M → F.M) ∘ ((Phi : F.M → G.M) ∘ p)) q)
      (mfderiv CylI I ((Phi.symm : G.M → F.M) ∘ ((Phi : F.M → G.M) ∘ p)) q v)
      (mfderiv CylI I ((Phi.symm : G.M → F.M) ∘ ((Phi : F.M → G.M) ∘ p)) q w) = _
  rw [hfun]

/-- Pulling back a Bryant-soliton isometry along a model-change diffeomorphism. -/
theorem isBryantSolitonFlowTo_of_pullback
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D)
    (G : PointedFlowData.{u, 0, 0} (I := J) D)
    (Phi : F.M ≃ₘ⟮I, J⟯ G.M)
    (hmetric : ∀ t : ℝ, G.S.family.metric t =
      Diffeomorph.pullbackMetricCross (F.S.family.metric t) Phi.symm)
    (hG : IsBryantSolitonFlowTo G) :
    IsBryantSolitonFlowTo F := by
  obtain ⟨h, f, hBry, Psi, hPsi⟩ := hG
  exact ⟨h, f, hBry, Psi.trans Phi.symm, fun t ht => by
    have h := hPsi t ht
    rwa [hmetric t, Diffeomorph.pullbackMetricCross_trans] at h⟩

/-- Transporting a Bryant-soliton isometry forward along a model-change diffeomorphism. -/
theorem isBryantSolitonFlowTo_of_pullback_symm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I) D)
    (G : PointedFlowData.{u, 0, 0} (I := J) D)
    (Phi : F.M ≃ₘ⟮I, J⟯ G.M)
    (hmetric : ∀ t : ℝ, G.S.family.metric t =
      Diffeomorph.pullbackMetricCross (F.S.family.metric t) Phi.symm)
    (hF : IsBryantSolitonFlowTo F) :
    IsBryantSolitonFlowTo G := by
  obtain ⟨h, f, hBry, Psi, hPsi⟩ := hF
  exact ⟨h, f, hBry, Psi.trans Phi, fun t ht => by
    have h := hPsi t ht
    rw [hmetric t, Diffeomorph.pullbackMetricCross_trans]
    convert h using 2
    ext x
    change Phi.symm (Phi (Psi x)) = Psi x
    rw [Diffeomorph.symm_apply_apply]⟩

/-- The `CylI` formulation implies the `ThreeModel` formulation at every universe. -/
theorem brendleThm13_of_cylI (hCyl : BrendleThm13StatementAtCyl.{u}) :
    BrendleThm13StatementAt.{u} := by
  intro F hdim hnc hanc
  let G1 := cylSelfOfThreeModel F
  let G2 := cylIOfThreeModel F
  have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hnc' : PointedFlowNoncompactAt G2 := cylIOfThreeModel_noncompact F hnc
  have hanc' : IsAncientKappaSolution (I := CylI) (Classical.choose hanc) G2 :=
    cylIOfThreeModel_isAncientKappaSolution F (Classical.choose_spec hanc)
  have h2 := hCyl G2 hdim' hnc' ⟨Classical.choose hanc, hanc'⟩
  rcases h2 with h2 | h2
  · left
    have h1 : IsShrinkingCylinderOrQuotientFlowTo G1 :=
      isShrinkingCylinderOrQuotientFlowTo_of_pullback G1 G2
        (cylSelf_to_cylI (M := G1.M)) (fun _ => rfl) h2
    exact isShrinkingCylinderOrQuotientFlowTo_of_pullback F G1
      (linearRechartDiffeomorph (M := F.M) threeSpaceEquivCylCL ∞) (fun _ => rfl) h1
  · right
    have h1 : IsBryantSolitonFlowTo G1 :=
      isBryantSolitonFlowTo_of_pullback G1 G2
        (cylSelf_to_cylI (M := G1.M)) (fun _ => rfl) h2
    exact isBryantSolitonFlowTo_of_pullback F G1
      (linearRechartDiffeomorph (M := F.M) threeSpaceEquivCylCL ∞) (fun _ => rfl) h1

/-- The `ThreeModel` formulation implies the `CylI` formulation at every universe. -/
theorem cylI_of_brendleThm13 (hAt : BrendleThm13StatementAt.{u}) :
    BrendleThm13StatementAtCyl.{u} := by
  intro F hdim hnc hanc
  let G1 := cylSelfOfCylI F
  let G2 := threeModelOfCylI F
  have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
    simp
  have hnc' : PointedFlowNoncompactAt G2 := threeModelOfCylI_noncompact F hnc
  have hanc' : IsAncientKappaSolution (I := ThreeModel) (Classical.choose hanc) G2 :=
    threeModelOfCylI_isAncientKappaSolution F (Classical.choose_spec hanc)
  have h2 := hAt G2 hdim' hnc' ⟨Classical.choose hanc, hanc'⟩
  rcases h2 with h2 | h2
  · left
    have h1 : IsShrinkingCylinderOrQuotientFlowTo G1 :=
      isShrinkingCylinderOrQuotientFlowTo_of_pullback G1 G2
        (linearRechartDiffeomorph (M := G1.M) threeSpaceEquivCylInv ∞) (fun _ => rfl) h2
    exact isShrinkingCylinderOrQuotientFlowTo_of_pullback F G1
      (cylI_to_cylSelf (M := F.M)) (fun _ => rfl) h1
  · right
    have h1 : IsBryantSolitonFlowTo G1 :=
      isBryantSolitonFlowTo_of_pullback G1 G2
        (linearRechartDiffeomorph (M := G1.M) threeSpaceEquivCylInv ∞) (fun _ => rfl) h2
    exact isBryantSolitonFlowTo_of_pullback F G1
      (cylI_to_cylSelf (M := F.M)) (fun _ => rfl) h1

/-- At universe `0`, the `CylI` formulation of the upgraded statement is definitionally the
preview statement `BrendleThm13Statement` of `Blackbox4Preview.lean`; this records that the
upgrade did not change the `CylI`, `Type 0` content. -/
theorem brendleThm13StatementAtCyl_zero_iff :
    BrendleThm13StatementAtCyl.{0} ↔ BrendleThm13Statement := Iff.rfl

/-- The `ThreeModel` and `CylI` formulations are equivalent at every universe. -/
theorem brendleThm13StatementAt_iff_cyl :
    BrendleThm13StatementAt.{u} ↔ BrendleThm13StatementAtCyl.{u} :=
  ⟨cylI_of_brendleThm13, brendleThm13_of_cylI⟩

/-- At universe `0`, the upgraded `ThreeModel` statement is equivalent to the preview
`CylI` statement `BrendleThm13Statement`. -/
theorem brendleThm13StatementAt_zero_iff :
    BrendleThm13StatementAt.{0} ↔ BrendleThm13Statement := by
  constructor
  · intro h
    exact brendleThm13StatementAtCyl_zero_iff.mp (cylI_of_brendleThm13 h)
  · intro h
    exact brendleThm13_of_cylI (brendleThm13StatementAtCyl_zero_iff.mpr h)

end GenericTypeI

namespace GenericTypeI

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- The standard shrinking cylinder, regarded as a `ThreeModel` flow. -/
def cylinderFlowAt : PointedFlowData.{0, 0, 0} (I := ThreeModel) ancientTimeInterval :=
  threeModelOfCylI cylinderFlow

/-- Non-vacuity of the `ThreeModel` formulation: the standard shrinking cylinder is a
noncompact ancient κ-solution. -/
theorem brendle_cylinder_nonvacuity_at :
    PointedFlowNoncompactAt cylinderFlowAt ∧
      ∃ κ : ℝ, 0 < κ ∧
        IsAncientKappaSolution (I := ThreeModel) κ cylinderFlowAt := by
  obtain ⟨κ, hκ, hanc⟩ := brendle_nonvacuity_cylinder.2
  exact ⟨threeModelOfCylI_noncompact cylinderFlow brendle_nonvacuity_cylinder.1,
    κ, hκ, threeModelOfCylI_isAncientKappaSolution cylinderFlow hanc⟩

/-- The `ThreeModel` cylinder flow satisfies the cylinder alternative. -/
theorem isShrinkingCylinderOrQuotientFlow_cylinderFlowAt :
    IsShrinkingCylinderOrQuotientFlowTo cylinderFlowAt := by
  have hCyl : IsShrinkingCylinderOrQuotientFlowTo cylinderFlow :=
    isShrinkingCylinderOrQuotientFlow_cylinderFlow
  have h1 : IsShrinkingCylinderOrQuotientFlowTo (cylSelfOfCylI cylinderFlow) :=
    isShrinkingCylinderOrQuotientFlowTo_of_pullback_symm cylinderFlow
      (cylSelfOfCylI cylinderFlow) (cylI_to_cylSelf (M := cylinderFlow.M))
      (fun _ => rfl) hCyl
  exact isShrinkingCylinderOrQuotientFlowTo_of_pullback_symm
    (cylSelfOfCylI cylinderFlow) cylinderFlowAt
    (linearRechartDiffeomorph (M := (cylSelfOfCylI cylinderFlow).M)
      threeSpaceEquivCylInv ∞) (fun _ => rfl) h1

/-- The full `ThreeModel` statement, applied to the standard cylinder witness, yields the
conclusion disjunction.  This is a non-vacuity check of the statement itself (not only of its
hypotheses): at universe `0` the statement is not a vacuous implication. -/
theorem brendle_cylinder_instantiates_at (h : BrendleThm13StatementAt.{0}) :
    IsShrinkingCylinderOrQuotientFlowAt cylinderFlowAt ∨
      IsBryantSolitonFlowAt cylinderFlowAt := by
  obtain ⟨κ, _hκ, hanc⟩ := brendle_cylinder_nonvacuity_at.2
  exact h cylinderFlowAt (by simp) brendle_cylinder_nonvacuity_at.1 ⟨κ, hanc⟩

end GenericTypeI

namespace GenericTypeI

noncomputable section

/-- The one-dimensional Euclidean space, with its Euclidean (`L²`) norm, is linearly
isometric to `ℝ`. -/
def euclideanOneEquivRealIsometry : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).equiv (OrthonormalBasis.singleton (Fin 1) ℝ)
    (Equiv.refl (Fin 1))

@[simp] theorem euclideanOneEquivRealIsometry_toLp (r : ℝ) :
    euclideanOneEquivRealIsometry (WithLp.toLp 2 (fun _ : Fin 1 => r)) = r := by
  simp [euclideanOneEquivRealIsometry, OrthonormalBasis.equiv,
    OrthonormalBasis.singleton]

/-- Split `ℝ³` into its first two and last coordinates. -/
def threeSpaceSplitLeft :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m := 2) (n := 1)).symm

/-- Identify a sum-index Euclidean space with the `L²` product of its two blocks. -/
def threeSpaceSplitRight :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
  PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin 1 => ℝ)

/-- Replace the one-dimensional last factor by `ℝ` in the `L²` product. -/
def threeSpaceOneSnd :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  LinearIsometryEquiv.withLpProdCongr (p := 2) (𝕜 := ℝ)
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
    euclideanOneEquivRealIsometry

/-- The coordinate identification `(x₀,x₁,x₂) ↦ ((x₀,x₁),x₂)`, as an explicit linear
isometry onto the `L²` product `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`.

The default norm on `EuclideanSpace ℝ (Fin 2) × ℝ` is the supremum norm, for which this
coordinate map is **not** a linear isometry (for example `(1,1,1)` has Euclidean norm
`√3` but product norm `1`).  Hence the `L²` product norm is used in the target here.  The
continuous linear equivalence `threeSpaceEquivCylCL` below is the same coordinate map for
the default supremum norm, and is what the manifold recharting uses. -/
def threeSpaceEquivCyl :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  threeSpaceSplitLeft.trans (threeSpaceSplitRight.trans threeSpaceOneSnd)

/-- Coordinate formula for `threeSpaceEquivCyl` on the first two coordinates. -/
@[simp] theorem threeSpaceEquivCyl_fst_apply (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 2) :
    (threeSpaceEquivCyl x).fst i =
      x (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i)) := by
  change (WithLp.toLp 2 (fun i' : Fin 2 =>
    x (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i')))) i =
      x (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i))
  simp

@[simp] theorem threeSpaceEquivCyl_fst_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (threeSpaceEquivCyl x).fst 0 = x 0 := by
  rw [threeSpaceEquivCyl_fst_apply]
  simp [finSumFinEquiv]

@[simp] theorem threeSpaceEquivCyl_fst_one (x : EuclideanSpace ℝ (Fin 3)) :
    (threeSpaceEquivCyl x).fst 1 = x 1 := by
  rw [threeSpaceEquivCyl_fst_apply]
  simp [finSumFinEquiv]

/-- Coordinate formula for `threeSpaceEquivCyl` on the last coordinate. -/
@[simp] theorem threeSpaceEquivCyl_snd (x : EuclideanSpace ℝ (Fin 3)) :
    (threeSpaceEquivCyl x).snd = x 2 := by
  have h : (fun i' : Fin 1 => x (Fin.natAdd 2 i')) = fun _ => x 2 := by
    funext i
    fin_cases i
    rfl
  change euclideanOneEquivRealIsometry
    (WithLp.toLp 2 (fun i' : Fin 1 => x (Fin.natAdd 2 i'))) = x 2
  rw [h]
  simp

/-- First coordinate of the supremum-norm continuous linear equivalence. -/
theorem threeSpaceEquivCylCL_fst_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (threeSpaceEquivCylCL x).1 0 = x 0 := by
  simp [threeSpaceEquivCylCL, euclideanOneEquivReal, EuclideanSpace.finAddEquivProd,
    EuclideanSpace.sumEquivProd, finSumFinEquiv]

/-- Second coordinate of the supremum-norm continuous linear equivalence. -/
theorem threeSpaceEquivCylCL_fst_one (x : EuclideanSpace ℝ (Fin 3)) :
    (threeSpaceEquivCylCL x).1 1 = x 1 := by
  simp [threeSpaceEquivCylCL, euclideanOneEquivReal, EuclideanSpace.finAddEquivProd,
    EuclideanSpace.sumEquivProd, finSumFinEquiv]

/-- Last coordinate of the supremum-norm continuous linear equivalence. -/
theorem threeSpaceEquivCylCL_snd (x : EuclideanSpace ℝ (Fin 3)) :
    (threeSpaceEquivCylCL x).2 = x 2 := by
  simp [threeSpaceEquivCylCL, euclideanOneEquivReal, EuclideanSpace.finAddEquivProd,
    EuclideanSpace.sumEquivProd, finSumFinEquiv]

end

end GenericTypeI
