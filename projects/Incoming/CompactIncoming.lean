/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu point and curve heat distances.
-/
import CompactIncomingInputs
import LocalCurve

/-! # The proper heat supremum on the point and the prescribed curve -/

noncomputable section
open AlgebraicGeometry CategoryTheory Manifold
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints
open Set Filter Metric GromovHausdorff MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "IC" => 𝓘(ℂ, PointModel)
local notation "II" => 𝓘(ℝ, PointModel)

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V N : Type} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [ConnectedSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

variable [TopologicalSpace N]

private theorem marked_extrema {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (ρ : ℝ → N → Measure V)
    {X : Type} [MetricSpace X] (e : X ≃ₜ N) {i : V → X} {q : V → N}
    (hm : nativeDiscMarkedLimit i q T (sliceGap (F := F) g ρ))
    (he : ∀ x, e (i x) = q x)
    (sup : ∀ y z, IsLUB ((fun s => sliceGap (F := F) g ρ s y z) '' Ioo 0 T)
      (dist (e.symm y) (e.symm z)))
    (great : ∀ s ∈ Ioo 0 T,
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
      ∀ y z, IsGreatest (completedTestValues (ρ s y) (ρ s z)) (sliceGap (F := F) g ρ s y z)) :
    SharpRows (F := F) T g ρ (fun y z => dist (e.symm y) (e.symm z)) ∧
      (∀ w : X → N, Continuous w → (∀ x, w (i x) = q x) → w = e) := by
  obtain ⟨a, _, unique, lim, eq, _⟩ := hm
  have same : e = a := Homeomorph.ext fun x => congrFun (unique e e.continuous he) x
  subst a
  refine ⟨⟨eq, lim, ?_⟩, unique⟩
  intro y z
  let D := fun y z => dist (e.symm y) (e.symm z)
  have mem (s) (hs : s ∈ Ioo 0 T) : sliceGap (F := F) g ρ s y z ∈
      incomingValues (F := F) T g ρ y z := by
    refine ⟨s, hs, ?_⟩
    exact (great s hs y z).1
  have lub : IsLUB (incomingValues (F := F) T g ρ y z) (D y z) := by
    constructor
    · rintro a ⟨s, hs, ha⟩
      exact ((great s hs y z).2 ha).trans ((sup y z).1 ⟨s, hs, rfl⟩)
    intro a ha
    apply (sup y z).2
    rintro _ ⟨s, hs, rfl⟩
    exact ha (mem s hs)
  exact ⟨lub, (lub.csSup_eq ⟨_, mem τ hτ⟩).symm⟩

end

set_option maxHeartbeats 1400000 in
-- Reuse the specific terminal completion and proper rows of the point.
/-- Every proper pair is a pair of Dirac rows on the same singleton. -/
theorem incoming_point_sharp : SharpPoint := by
  intro X X' _ _ π s' hp hp' hd hb
  obtain ⟨hi, hd', reg, reg', opens, H⟩ := incoming_on_point π s' hp hp' hd hb
  refine ⟨hi, hd', reg, reg', opens, ?_⟩
  intro Y N
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  intro q
  obtain ⟨sy, sn, cy, ty, ky, cn, tn, kn, ay, my, an, mn, h, hN, hy, hn,
    b, eb, cb, ib, pull, iso, H⟩ := H
  refine ⟨sy, sn, cy, ty, ky, cn, tn, kn, ay, my, an, mn, h, hN, hy, hn,
    b, eb, cb, ib, pull, iso, ?_⟩
  intro g T τ hτ
  obtain ⟨hg, flow, limit, heat⟩ := H g T τ hτ
  refine ⟨hg, flow, limit, heat, ?_⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let μ := fun s => riemannianVolumeMeasure II Y (g s)
  obtain ⟨hp₀, src, k, rows, _, _, mark, cx, e, he, _, _, sup, great, slices⟩ := heat
  let ρ := fun s y => nativeRowMeasure (μ s) (k s y)
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let C := UniformSpace.Completion Y
  have nx : Nonempty C := Nonempty.map (fun x : Y => (x : C)) inferInstance
  obtain ⟨sharp, hu⟩ := marked_extrema (F := PointModel) hτ g ρ e
    (i := fun x : Y => (x : C)) (q := q) mark he sup great
  obtain ⟨L, rep, marked, _, bounds⟩ := slices
  exact ⟨flow, src, h, limit, fun _ _ f => f, hp₀, k, rows, _, sharp, cx, nx, e, he,
    hu, fun _ _ => rfl, L, rep, marked, bounds⟩

end MMPCheck
end

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints MMPCheck.Projective
namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uCover uTarget

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open MMPCheck _root_.Metric _root_.GromovHausdorff
open AlgebraicGeometry.AffineComplexCoordinates

set_option maxHeartbeats 3600000 in
-- Transport both extrema on the given labelled curve and its completion.
/-- Preserve the physical labels and the prescribed metric at every clock. -/
theorem _root_.MMPCheck.Projective.incoming_curve_sharp : SharpCurve.{uChart, uCover, uTarget} := by
  unfold SharpCurve
  intro n t X X' _ _ π j _ i' _ s' ht hj hd hn hb hn'
  obtain ⟨hi, hreg, H⟩ := local_curve.{uChart, uCover, uTarget} π j i' s'
    ht hj hd hn hb hn'
  refine ⟨hi, hreg, ?_⟩
  intro Y N
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  intro q m
  obtain ⟨cy, ty, zy, cn, tn, zn, e, he, f, hf, hl, f', hf', hl', H⟩ := H
  refine ⟨cy, ty, zy, cn, tn, zn, e, he, f, hf, hl, f', hf', hl', ?_⟩
  intro F _ _ _ hF
  obtain ⟨cY, hm, hc, H⟩ := H F hF
  refine ⟨cY, hm, hc, ?_⟩
  intro Z _ _ _ p hbij hgerm
  obtain ⟨a, ha, hdif, cz, tz, chz, H⟩ := H p hbij hgerm
  refine ⟨a, ha, hdif, cz, tz, chz, ?_⟩
  intro ι η A B
  obtain ⟨B₀, B₁, h₀, h₁, u₀, u₁, H⟩ := H A B
  refine ⟨B₀, B₁, h₀, h₁, u₀, u₁, ?_⟩
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  intro T hT A' χ' D hA hB E P φ g hφ hg data
  obtain ⟨ex, K, labels⟩ := H T hT A' χ' hA hB E P φ g hφ hg data
  refine ⟨ex, K, labels, ?_⟩
  intro τ hτ
  obtain ⟨src, flow, _, h, limit, R, hR, k, rows, _, _, mark, _, _, cx, nx,
    _, e₁, he₁, hu, _, _, sup, great, slices⟩ := labels.2 τ hτ
  let μ := fun s => riemannianVolumeMeasure 𝓘(ℝ, F) Z (g s)
  let ρ := fun s y => nativeRowMeasure (μ s) (k s y)
  let : PseudoMetricSpace Z := h.toPseudoMetricSpace
  have sharp := marked_extrema (F := F) hτ g ρ e₁
    (i := fun z : Z => (z : UniformSpace.Completion Z)) (q := q ∘ p) mark he₁ sup great
  exact ⟨flow, src, h, limit, R, hR, k, rows, _, sharp.1, cx, nx, e₁, he₁, hu,
    fun _ _ => rfl, slices⟩

end DifferentialGeometry.PDE.RicciFlow
end
