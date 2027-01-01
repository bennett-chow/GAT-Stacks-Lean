/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentMetricFrameExistence
public import Smoothability.Topology.IntrinsicSpinFrameCover
public import Smoothability.Topology.MetricChartPullback
public import Smoothability.Topology.SpinRefinementIndependence
public import Smoothability.Topology.TangentThomWuCoefficient
public import Smoothability.Topology.GlobalSpinThomNormalization

/-! # A genuine continuous Spin structure on the original smooth tangent bundle

The data consist of a smooth metric, an actual bundle orientation, normalized
charts of the original tangent bundle, and a genuine continuous Spin cocycle
projecting to those charts' actual transition cochain. Every value gives an
equivariant two-sheeted cover of all intrinsic metric tangent frames.

The Spin transition matrices and the normalized chart sections are only proved
continuous. No smooth principal bundle or smooth matrix-transition assertion is
made here. In particular no old negative-Clifford Spin-c producer is identified
with this positive-Clifford Spin structure.
-/

public section
noncomputable section

open Bundle CategoryTheory TauCeti TopologicalSpace IndexTheory.Donaldson
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff

namespace Smoothability

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H]

/-- A cocycle presentation of a genuine continuous Spin structure for the original
rank-four smooth tangent bundle. The smooth metric is genuine, while the lifted
transition functions and normalized tangent charts are only required continuous. -/
structure TangentSpinLift (I : ModelWithCorners ℝ F H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The original tangent model has rank four, including over an empty base. -/
  modelRank : Module.finrank ℝ F = 4
  /-- One genuine smooth metric on the original tangent bundle. -/
  metric : ContMDiffRiemannianMetric I ∞ F (TangentSpace I : M → Type)
  /-- One actual continuous orientation of the original tangent bundle. -/
  orientation : VectorBundleOrientation F (TangentSpace I : M → Type) (Fin 4)
  /-- An index type for an actual normalized tangent-chart cover. -/
  Index : Type
  /-- The original open cover on which the lifted transitions are defined. -/
  cover : Index → Opens M
  /-- The displayed domains cover the entire original manifold. -/
  isCover : (⋃ i, (cover i : Set M)) = Set.univ
  /-- Normalized charts on the original tangent total space for this same metric. -/
  charts : Index → OrientedMetricBundleChart F (TangentSpace I : M → Type)
    (fun x => (metric.inner x).toBilinForm.toQuadraticMap) orientation
  /-- Each domain lies in its corresponding actual tangent-chart domain. -/
  chart_subset : ∀ i, (cover i : Set M) ⊆ (charts i).chart.baseSet
  /-- Actual continuous positive-Clifford Spin transitions on original overlaps. -/
  spinTransitions : CechContinuousCochain (fun i => (cover i : Set M))
    (spinGroup (realCliffordForm 4 0)) 1
  /-- The genuine Spin cocycle law, in the original principal convention. -/
  spinCocycle : IsCechOneCocycle (fun i => (cover i : Set M)) spinTransitions
  /-- Clifford projection recovers the transitions of those original tangent charts. -/
  projects : ∀ (a : Fin 2 → Index) (x : cechOverlap (fun i => (cover i : Set M)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (spinTransitions a x) =
      OrientedMetricBundleChart.transitionCochain cover charts chart_subset a x

namespace TangentSpinLift

variable {I : ModelWithCorners ℝ F H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V₄" => Fin 4 → ℝ
local notation "Q" => realCliffordForm 4 0
local notation "SpinFour" => spinGroup Q
local notation "o₀" => Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))

/-- The actual principal Spin bundle core constructed from the displayed cocycle. -/
abbrev bundleCore (s : TangentSpinLift I M) : FiberBundleCore s.Index M SpinFour :=
  cechCocycleBundleCore s.cover s.spinTransitions s.spinCocycle s.isCover

/-- The original glued total space of the genuine principal Spin bundle. -/
abbrev TotalSpace (s : TangentSpinLift I M) := s.bundleCore.TotalSpace

/-- All oriented isometric frames of the original tangent fibres, with their
intrinsic topology induced by evaluation in the original tangent total space. -/
abbrev FrameSpace (s : TangentSpinLift I M) :=
  OrientedMetricFrame F (TangentSpace I : M → Type) Q
    (fun x => (s.metric.inner x).toBilinForm.toQuadraticMap) o₀ s.orientation

/-- The actual cover of all intrinsic metric tangent frames. -/
@[expose] def frameProjection (s : TangentSpinLift I M) : C(s.TotalSpace, s.FrameSpace) :=
  OrientedMetricBundleChart.spinFrameProjection s.cover s.isCover s.charts s.chart_subset
    s.spinTransitions s.spinCocycle s.projects

/-- The cover of intrinsic frames retains the original manifold point. -/
theorem frameProjection_proj (s : TangentSpinLift I M) (p : s.TotalSpace) :
    (s.frameProjection p).proj = p.proj := rfl

/-- The map to all original metric tangent frames is a genuine covering map. -/
theorem frameProjection_isCoveringMap (s : TangentSpinLift I M) :
    IsCoveringMap s.frameProjection :=
  OrientedMetricBundleChart.spinFrameProjection_isCoveringMap
    s.cover s.isCover s.charts s.chart_subset s.spinTransitions s.spinCocycle s.projects

/-- Every original intrinsic metric tangent frame has a Spin lift. -/
theorem frameProjection_surjective (s : TangentSpinLift I M) :
    Function.Surjective s.frameProjection :=
  OrientedMetricBundleChart.spinFrameProjection_surjective
    s.cover s.isCover s.charts s.chart_subset s.spinTransitions s.spinCocycle s.projects

/-- Every original intrinsic metric tangent frame has exactly two Spin lifts. -/
theorem frameProjection_card_fiber (s : TangentSpinLift I M) (f : s.FrameSpace) :
    Nat.card {p : s.TotalSpace // s.frameProjection p = f} = 2 :=
  OrientedMetricBundleChart.spinFrameProjection_card_fiber
    s.cover s.isCover s.charts s.chart_subset s.spinTransitions s.spinCocycle s.projects f

/-- The original local principal domains are the domains stored by the structure. -/
theorem bundleCore_baseSet (s : TangentSpinLift I M) (i : s.Index) :
    s.bundleCore.baseSet i = s.cover i := rfl

/-- Frame evaluation has the actual Spin coordinate in every original tangent chart. -/
theorem frameProjection_coordinates (s : TangentSpinLift I M) (i : s.Index)
    (p : s.TotalSpace) (hi : p.proj ∈ s.cover i) (v : V₄) :
    (s.charts i).coordinates p.proj (s.chart_subset i hi)
        ((s.frameProjection p).frame v) = (s.bundleCore.localTriv i p).2 • v :=
  OrientedMetricBundleChart.spinFrameProjection_coordinates
    s.cover s.isCover s.charts s.chart_subset s.spinTransitions s.spinCocycle s.projects
    i p hi v

/-- The actual principal right translation, with the original glued topology. -/
@[expose] def rightTranslation (s : TangentSpinLift I M) (a : SpinFour) :
    s.TotalSpace ≃ₜ s.TotalSpace :=
  cechCocycleBundleRightTranslation s.cover s.isCover s.spinTransitions s.spinCocycle a

/-- The actual principal action is jointly continuous. -/
theorem rightTranslation_continuous (s : TangentSpinLift I M) :
    Continuous (fun p : s.TotalSpace × SpinFour => s.rightTranslation p.2 p.1) :=
  cechCocycleBundleRightTranslation_continuous
    s.cover s.isCover s.spinTransitions s.spinCocycle

/-- The identity fixes each actual Spin point. -/
theorem rightTranslation_one (s : TangentSpinLift I M) (p : s.TotalSpace) :
    s.rightTranslation 1 p = p :=
  cechCocycleBundleRightTranslation_one s.cover s.isCover s.spinTransitions s.spinCocycle p

/-- Successive principal right translations have the actual group multiplication law. -/
theorem rightTranslation_mul (s : TangentSpinLift I M) (a b : SpinFour) (p : s.TotalSpace) :
    s.rightTranslation b (s.rightTranslation a p) = s.rightTranslation (a * b) p :=
  cechCocycleBundleRightTranslation_mul
    s.cover s.isCover s.spinTransitions s.spinCocycle a b p

/-- The actual Clifford vector action is the action covered by principal translation. -/
theorem frameProjection_rightTranslation (s : TangentSpinLift I M) (p : s.TotalSpace)
    (a : SpinFour) (v : V₄) :
    (s.frameProjection (s.rightTranslation a p)).frame v =
      (s.frameProjection p).frame (a • v) :=
  OrientedMetricBundleChart.spinFrameProjection_rightTranslation
    s.cover s.isCover s.charts s.chart_subset s.spinTransitions s.spinCocycle s.projects p a v

/-- Each original base fibre is a torsor for the actual Spin group. -/
theorem existsUnique_rightTranslation (s : TangentSpinLift I M) (p q : s.TotalSpace)
    (h : p.proj = q.proj) : ∃! a : SpinFour, s.rightTranslation a p = q :=
  cechCocycleBundleRightTranslation_existsUnique
    s.cover s.isCover s.spinTransitions s.spinCocycle p q h

/-- An actual tangent Spin lift forces the original canonical Thom square to vanish. -/
theorem canonicalThomSquare_eq_zero [CompactSpace M] (s : TangentSpinLift I M) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    relativeSqTwoFour (thomPair F (TangentSpace I : M → Type))
      (s.modelRank ▸ modTwoThomClass F (TangentSpace I : M → Type)) = 0 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact OrientedMetricBundleChart.relativeSqTwoFour_modTwoThomClass_eq_zero_of_spinCocycle
    s.cover s.isCover s.charts s.chart_subset s.spinTransitions s.spinCocycle s.projects
    s.modelRank

section Construction

variable (hF : Module.finrank ℝ F = 4)
  (g : ContMDiffRiemannianMetric I ∞ F (TangentSpace I : M → Type))
  (o : VectorBundleOrientation F (TangentSpace I : M → Type) (Fin 4))
  {ι : Type} (U : ι → Opens M)
  (e : ι → OrientedMetricBundleChart F (TangentSpace I : M → Type)
    (fun x => (g.inner x).toBilinForm.toQuadraticMap) o)
  (he : ∀ i, (U i : Set M) ⊆ (e i).chart.baseSet)

include hF in
/-- A zero actual refinement obstruction constructs genuine Spin data for the
same original tangent metric and orientation. Compactness is unnecessary when
the actual refinement is already supplied. -/
theorem nonempty_of_spinCoverRefinement_obstruction_eq_zero
    [LocallyPathConnectedSpace M]
    (D : SpinCoverRefinement U 4 (OrientedMetricBundleChart.transitionCochain U e he))
    (hzero : D.obstruction
      (OrientedMetricBundleChart.transitionCochain_isCocycle U e he) = 0) :
    Nonempty (TangentSpinLift I M) := by
  obtain ⟨l, hp, hl⟩ := (D.obstruction_eq_zero_iff
    (OrientedMetricBundleChart.transitionCochain_isCocycle U e he)).mp hzero
  refine ⟨{
    modelRank := hF
    metric := g
    orientation := o
    Index := M
    cover := D.cover
    isCover := D.isCover
    charts := fun x => e (D.index x)
    chart_subset := fun x _ hx => he (D.index x) (D.subset x hx)
    spinTransitions := l
    spinCocycle := hl
    projects := ?_ }⟩
  intro a x
  exact (hp a x).trans (congrArg (fun c => c a x)
    (OrientedMetricBundleChart.transitionCochain_spinCoverRefinement U e he D)).symm

include hF in
/-- Vanishing of the original transition obstruction constructs an actual
tangent Spin lift, on its genuine original-chart refinement. The real chart
model used to construct the obstruction need not be the tangent atlas model. -/
theorem nonempty_of_manifoldSpinTransitionObstruction_eq_zero
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [ChartedSpace A M]
    [T2Space M] [CompactSpace M] (hU : (⋃ i, (U i : Set M)) = Set.univ)
    (hzero : manifoldSpinTransitionObstruction A U 4
      (OrientedMetricBundleChart.transitionCochain U e he)
      (OrientedMetricBundleChart.transitionCochain_isCocycle U e he) hU = 0) :
    Nonempty (TangentSpinLift I M) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace A M
  obtain ⟨D⟩ := nonempty_spinCoverRefinement A U hU 4
    (OrientedMetricBundleChart.transitionCochain U e he)
  have hD : D.obstruction
      (OrientedMetricBundleChart.transitionCochain_isCocycle U e he) = 0 :=
    (manifoldSpinTransitionObstruction_eq A U 4
      (OrientedMetricBundleChart.transitionCochain U e he)
      (OrientedMetricBundleChart.transitionCochain_isCocycle U e he) hU D).symm.trans hzero
  exact nonempty_of_spinCoverRefinement_obstruction_eq_zero hF g o U e he D hD

end Construction
end TangentSpinLift

section OriginalRealModel

open OrientedMetricBundleChart

variable {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold (modelWithCornersSelf ℝ F) ∞ M]
  [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]

local notation "I₀" => modelWithCornersSelf ℝ F
local notation "E" => (TangentSpace I₀ : M → Type)

/-- Original tangent Thom-square vanishing constructs a genuine continuous
tangent Spin structure. The metric, orientation and normalized chart cover are
constructed internally; no orientability or chart-existence grant is required. -/
theorem nonempty_tangentSpinLift_of_tangent_thom_square_zero
    (hF : Module.finrank ℝ F = 4)
    (hzero : let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
      relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = 0) :
    Nonempty (TangentSpinLift I₀ M) := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  obtain ⟨g, o, hc⟩ := exists_tangent_contMDiffRiemannianMetric_orientation_charts
    (I := I₀) (M := M) hF
  choose e he using hc
  let U : M → Opens M := fun x => ⟨(e x).chart.baseSet, (e x).chart.open_baseSet⟩
  have hU : (⋃ x, (U x : Set M)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, he x⟩
  have hsub : ∀ x, (U x : Set M) ⊆ (e x).chart.baseSet := fun _ => Set.Subset.rfl
  have hz : manifoldSpinTransitionObstruction F U 4
      (OrientedMetricBundleChart.transitionCochain U e hsub)
      (OrientedMetricBundleChart.transitionCochain_isCocycle U e hsub) hU = 0 :=
    (relativeSqTwoFour_modTwoThomClass_eq_zero_iff_manifoldSpinTransitionObstruction_eq_zero
      F U hU e hsub hF).mp hzero
  exact TangentSpinLift.nonempty_of_manifoldSpinTransitionObstruction_eq_zero
    hF g o U e hsub F hU hz

end OriginalRealModel

section OriginalFourModel
variable {M : Type} [TopologicalSpace M] [ChartedSpace Model4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]

/-- Whole evenness of the original integral intersection form constructs actual
continuous tangent Spin data. This conclusion includes its original all-frame
cover and principal action through the TangentSpinLift API. -/
theorem nonempty_tangentSpinLift_of_even
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hEven : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    Nonempty (TangentSpinLift (𝓡 4) M) := by
  apply nonempty_tangentSpinLift_of_tangent_thom_square_zero (by simp)
  exact (integralIntersection_even_iff_tangent_thom_square_zero
    (𝓡 4) M (by simp) u hu).mp hEven

/-- Whole original integral evenness is equivalent to existence of actual tangent Spin data. -/
theorem integralIntersection_even_iff_nonempty_tangentSpinLift
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    (∀ a : IntegralH2 M, Even (intersectionForm u a a)) ↔
      Nonempty (TangentSpinLift (𝓡 4) M) := by
  constructor
  · exact nonempty_tangentSpinLift_of_even u hu
  · rintro ⟨s⟩
    apply (integralIntersection_even_iff_tangent_thom_square_zero
      (𝓡 4) M (by simp) u hu).mpr
    exact s.canonicalThomSquare_eq_zero

end OriginalFourModel
end Smoothability
