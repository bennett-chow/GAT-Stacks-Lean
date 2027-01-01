import IndexTheory.Index.StrongCoulombGlobal4
import IndexTheory.Index.TangentBallAnalytic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.StrongCoulombGlobalUnconditional4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianSectionH1 Spin4.H1Dirac4 Spin4.BundleDiracComposition4
variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd





open HermitianChartZeroConverse
open DifferentialGeometry.Analysis.Sobolev.Chart
open Spin4.RealCurrentSeparation4 Spin4.RealCurrentVanishing4
open Spin4.Real4ConditionalGlobalZero4
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
private local instance : MeasurableSpace R4 := borel R4
private local instance : BorelSpace R4 := ⟨rfl⟩
variable [ConnectedSpace M]

/-- Actual global vanishing of every strong original-H3 real functional
annihilating the same named H4 Dirac range and actual K4 directions at a nonzero
original H4 kernel spinor. The ordinary local analytic UCP is proved internally. -/
abbrev positive_strong_annihilator_eq_zero
    (β : realH4Subspace Q ρ a b ha hb) :=
  StrongCoulombGlobal4.positive_strong_annihilator_eq_zero
    Q ρ a b ha hb q hm hq η c d hc hd β TangentBallAnalytic.real4_localUCP

/-- The actual opposite original-H1 kernel is globally zero from its normalized
smooth pairings with a nonzero original-H4 input, without an analytic premise. -/
abbrev opposite_kernel_zero_of_smooth_pairings
    (β : realH4Subspace Q ρ a b ha hb)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hu : u ≠ 0) :=
  fun v hv => StrongCoulombGlobal4.opposite_kernel_zero_of_smooth_pairings
    Q ρ a b ha hb q hm hq η c d hc hd β u hu v hv TangentBallAnalytic.real4_localUCP
end IndexTheory.Index.StrongCoulombGlobalUnconditional4
