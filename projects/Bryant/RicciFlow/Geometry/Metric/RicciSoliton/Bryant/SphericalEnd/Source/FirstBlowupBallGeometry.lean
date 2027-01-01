/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Geometry.Metric.LengthSpace
import RicciFlow.Topology.MetricSpace.LengthSpaceSegments
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # Proper limits and connected closed balls on the original and steady slices -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric Metric Bundle
open RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal NNReal
/-- A closed ball in a proper length space is preconnected, since it contains
a minimizing segment from its center to each of its points. -/
theorem Metric.isPreconnected_closedBall_of_isLengthSpace {X : Type*} [MetricSpace X]
    [ProperSpace X] (h : IsLengthSpace X) (x : X) (r : ℝ) :
    IsPreconnected (closedBall x r) := by
  apply isPreconnected_of_forall x
  intro y hy
  obtain ⟨γ,hx,hy',harc⟩ := exists_arclength_segment_of_isLengthSpace h x y
  let I := Icc 0 (dist x y)
  have h0 : 0 ∈ I := ⟨le_rfl, dist_nonneg⟩
  have h1 : dist x y ∈ I := ⟨dist_nonneg, le_rfl⟩
  have hLip : LipschitzOnWith 1 γ I := LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using (harc s hs t ht).le
  refine ⟨γ '' I,?_,⟨0,h0,hx⟩,⟨_,h1,hy'⟩,isPreconnected_Icc.image γ hLip.continuousOn⟩
  rintro _ ⟨u,hu,rfl⟩
  have hd := harc u hu 0 h0
  rw [hx,sub_zero,abs_of_nonneg hu.1] at hd
  exact mem_closedBall.mpr (hd.le.trans (hu.2.trans (by
    simpa only [dist_comm x y] using mem_closedBall.mp hy)))

namespace BryantBlueprint.FirstBlowupSlab
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)

/-- The actual strict-past stage support point represented by an arbitrary point
of the original closed manifold. -/
def stageSlicePoint (n : ℕ) (s : Ioc a b) (hs : (s : ℝ) < b) (x : S.Space) :
    (MetricFlowPair.ofConjugateHeatFlowSupport (B.measure B.rescaled n)).flow.Slice s := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  have hleft (r : ℝ) (hr : r ∈ Ioc a b) : ∃ v ∈ Ioc a b, v < r := by
    obtain ⟨v,hv,hvr⟩ := exists_between hr.1
    exact ⟨v,⟨hv,hvr.le.trans hr.2⟩,hvr⟩
  let ψ := ricciFlowHeatKernelSupportRegularChart ordConnected_Ioc hleft
    (B.ricci n) (B.rescaled n) B.greatest (B.physicalPole n)
  exact ψ.slice ⟨s,s.2,hs⟩ x

@[simp] theorem stageSlicePoint_val (n : ℕ) (s : Ioc a b) (hs : (s : ℝ) < b) (x : S.Space) :
    (B.stageSlicePoint n s hs x).val = x := rfl

theorem stageSlicePoint_mem_closedBall {n : ℕ} {s : Ioc a b} (hs : (s : ℝ) < b)
    (m : (MetricFlowPair.ofConjugateHeatFlowSupport (B.measure B.rescaled n)).flow.Slice s)
    {r : ℝ} (hr : 0 ≤ r) (x : S.Space) :
    B.stageSlicePoint n s hs x ∈ closedBall m r ↔
      x ∈ riemannianClosedBallOf (B.metric n s) m.val r := by
  rw [mem_closedBall,dist_comm,← ENNReal.ofReal_le_ofReal_iff hr,← edist_dist]
  rfl

/-- At a strict-past time its heat-kernel support is the full original closed
manifold, so all closed balls in this physical metric slice are preconnected. -/
theorem stage_closedBall_preconnected (n : ℕ) (s : Ioc a b) (hs : (s : ℝ) < b)
    (x : (MetricFlowPair.ofConjugateHeatFlowSupport (B.measure B.rescaled n)).flow.Slice s)
    (r : ℝ) : IsPreconnected (closedBall x r) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  let : PseudoMetricSpace S.Space := (B.metric n s).toPseudoMetricSpace
  let : MetricSpace S.Space := MetricSpace.ofT0PseudoMetricSpace S.Space
  let j := B.stageSlicePoint n s hs
  have hi : Isometry j := fun _ _ => rfl
  have he : j '' closedBall x.val r = closedBall x r := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨y.val,hy,Subtype.ext rfl⟩
  rw [← he]
  exact (Metric.isPreconnected_closedBall_of_isLengthSpace
    (B.metric n s).isLengthSpace_toPseudoMetricSpace x.val r).image j hi.continuous.continuousOn

end BryantBlueprint.FirstBlowupSlab

namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
include H he in
/-- Each strict-past steady support slice is proper in its actual flow metric. -/
theorem firstBlowup_limit_properSpace (s : Ioc a b) : ProperSpace ((Q).flow.Slice s) := by
  let _ := H.connected
  let _ : IsManifold I₄ 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let _ : RiemannianBundle (fun x : M => TangentSpace I₄ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Euc 4) (fun x : M => TangentSpace I₄ x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₄ M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := H.complete.complete
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I₄) (M := M)
  let _ : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g H.complete
  let u : Iio (0 : ℝ) := ⟨s,P.subset (hW s.2)⟩
  let proj : (Q).flow.Slice s → M := fun z => (e u).symm z.val
  have hi : Isometry proj := by
    intro x y
    have hd := he.distance u (proj x) (proj y)
    exact hd.symm.trans (congrArg₂ (fun (v w : (P.flow.restrict hdom).Slice u) => edist v w)
      ((e u).apply_symm_apply _) ((e u).apply_symm_apply _))
  exact LipschitzWith.properSpace hi.isClosedEmbedding.isProperMap hi.lipschitzWith

end BryantBlueprint.SmoothCylindricalModel
