import IndexTheory.Index.RoughH5OneStepGain4
import IndexTheory.Index.RoughH4PositiveFacade4
import IndexTheory.Index.RoughH4NegativeFacade4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.WeakKernelClassicalLift4
private theorem graph_rhs_transport {X Y : Type*} (G : Set (X × Y))
    (u : X) {v w : Y} (h : v = w) (hw : (u,w) ∈ G) : (u,v) ∈ G :=
  (congrArg (fun z => (u,z) ∈ G) h).mpr hw

private theorem same_kernel_lift {A B P Q O : Type*} [Zero Q] [Zero O]
    (j : A → P) (hj : Function.Injective j) (k : B → P) (t : B → A)
    (hkt : ∀ v, j (t v) = k v) (D : A → Q) (D4 : B → O)
    (i : O → Q) (hi : Function.Injective i) (hi0 : i 0 = 0)
    (hsquare : ∀ v, i (D4 v) = D (t v)) (u : A) (hu : D u = 0)
    {R : B → Prop} (h : ∃! v, k v = j u ∧ R v) :
    ∃ v, t v = u ∧ D4 v = 0 := by
  obtain ⟨v,hv,_⟩ := h
  have hsame := hj ((hkt v).trans hv.1)
  exact ⟨v,hsame,hi ((hsquare v).trans ((congrArg D hsame).trans (hu.trans hi0.symm)))⟩

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real MetricCotangentH4Real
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


/-- The genuine original H1 kernel has the SAME literal H5 lift in the named H4 kernel. -/
abbrev exists_positive_same_H5_kernel_lift
    (β : realH4Subspace Q ρ a b ha hb)
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd
      (realToH3 Q ρ a b ha hb β) u = 0) :=
  let hg := RoughH5OneStepGain4.exists_uniform_positive_H5_lifts
    Q ρ a b ha hb q hm hq η c d hc hd ‖β‖ (norm_nonneg β)
  let u0 := HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u
  let hgraph0 := (RoughH1TransposeGraph4.mem_positiveTransposeGraph_iff_H1
    Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β) u0
    (0 : NegativeL2Space C g)).mpr ⟨u,rfl,hu⟩
  let hgraph := graph_rhs_transport _ u0
    ((HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).map_zero) hgraph0
  let hl := hg.choose_spec.2 β (le_refl ‖β‖) u0 0 hgraph
  same_kernel_lift
    (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH1.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (fun _ => rfl)
    (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β))
    (fun v => RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β
      (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH3.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (map_zero _)
    (fun v => RoughH4CompletedOperator4.positiveH4Dirac_inclusion Q ρ a b ha hb q hm hq η c d hc hd β
      (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    u hu hl

/-- The genuine original H1 kernel has the SAME literal H5 lift in the named H4 kernel. -/
abbrev exists_negative_same_H5_kernel_lift
    (β : realH4Subspace Q ρ a b ha hb)
    (u : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd
      (realToH3 Q ρ a b ha hb β) u = 0) :=
  let hg := RoughH5OneStepGain4.exists_uniform_negative_H5_lifts
    Q ρ a b ha hb q hm hq η c d hc hd ‖β‖ (norm_nonneg β)
  let u0 := HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u
  let hgraph0 := (RoughH1TransposeGraph4.mem_negativeTransposeGraph_iff_H1
    Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β) u0
    (0 : PositiveL2Space C g)).mpr ⟨u,rfl,hu⟩
  let hgraph := graph_rhs_transport _ u0
    ((HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).map_zero) hgraph0
  let hl := hg.choose_spec.2 β (le_refl ‖β‖) u0 0 hgraph
  same_kernel_lift
    (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH1.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (fun _ => rfl)
    (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β))
    (fun v => RoughH4CompletedOperator4.negativeH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β
      (HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH3.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (map_zero _)
    (fun v => RoughH4CompletedOperator4.negativeH4Dirac_inclusion Q ρ a b ha hb q hm hq η c d hc hd β
      (HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    u hu hl

end IndexTheory.Index.WeakKernelClassicalLift4
