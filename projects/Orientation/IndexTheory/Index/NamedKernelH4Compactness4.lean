import IndexTheory.Index.RoughKernelH4Compactness4
import IndexTheory.Index.RoughH4PositiveFacade4
import IndexTheory.Index.RoughH4NegativeFacade4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.NamedKernelH4Compactness4
open Filter Topology
private theorem compact_of_commuting_kernel {A E V F Y : Type*}
    [TopologicalSpace E] [Norm A] [Norm V] [Zero F] [Zero Y]
    (D : A → E → F) (Dlow : A → E → Y) (i : F → Y) (toL2 : E → V)
    (hiz : i 0=0) (hcomm : ∀ a v, i (D a v)=Dlow a v)
    (hcompact : ∀ R B : ℝ, 0 ≤ R → 0 ≤ B →
      ∀ a : ℕ → A, (∀ n, ‖a n‖ ≤ R) →
      ∀ s : ℕ → E, (∀ n, ‖toL2 (s n)‖ ≤ B) →
      (∀ n, Dlow (a n) (s n)=0) →
      ∃ (φ : ℕ → ℕ) (w : E), StrictMono φ ∧
        Tendsto (fun n => s (φ n)) atTop (𝓝 w)) :
    ∀ R B : ℝ, 0 ≤ R → 0 ≤ B →
      ∀ a : ℕ → A, (∀ n, ‖a n‖ ≤ R) →
      ∀ s : ℕ → E, (∀ n, ‖toL2 (s n)‖ ≤ B) →
      (∀ n, D (a n) (s n)=0) →
      ∃ (φ : ℕ → ℕ) (w : E), StrictMono φ ∧
        Tendsto (fun n => s (φ n)) atTop (𝓝 w) := by
  intro R B hR hB a ha s hs hD
  apply hcompact R B hR hB a ha s hs
  intro n
  exact (hcomm (a n) (s n)).symm.trans ((congrArg i (hD n)).trans hiz)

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


/-- Apply genuine rough kernel compactness to SAME named H4 Dirac through
its actual commuting square. Original coefficient and L2 bounds remain explicit. -/
abbrev positive_named_kernel_H4_subsequence :=
  compact_of_commuting_kernel
    (fun β v => RoughH4CompletedOperator4.positiveH4Dirac
      Q ρ a b ha hb q hm hq η c d hc hd β v)
    (fun β v => RoughH1DiracFamily4.positiveH1Dirac
      Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)
      (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g η c d hc hd v))
    (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g η c d hc hd)
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g η c d hc hd)
    (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g η c d hc hd).map_zero
    (fun β v => RoughH4CompletedOperator4.positiveH4Dirac_inclusion
      Q ρ a b ha hb q hm hq η c d hc hd β v)
    (RoughKernelH4Compactness4.positive_kernel_H4_subsequence
      Q ρ a b ha hb q hm hq η c d hc hd)

/-- Apply genuine rough kernel compactness to SAME named H4 Dirac through
its actual commuting square. Original coefficient and L2 bounds remain explicit. -/
abbrev negative_named_kernel_H4_subsequence :=
  compact_of_commuting_kernel
    (fun β v => RoughH4CompletedOperator4.negativeH4Dirac
      Q ρ a b ha hb q hm hq η c d hc hd β v)
    (fun β v => RoughH1DiracFamily4.negativeH1Dirac
      Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)
      (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g η c d hc hd v))
    (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g η c d hc hd)
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g η c d hc hd)
    (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g η c d hc hd).map_zero
    (fun β v => RoughH4CompletedOperator4.negativeH4Dirac_inclusion
      Q ρ a b ha hb q hm hq η c d hc hd β v)
    (RoughKernelH4Compactness4.negative_kernel_H4_subsequence
      Q ρ a b ha hb q hm hq η c d hc hd)

end IndexTheory.Index.NamedKernelH4Compactness4
#lint- only unusedArguments simpNF synTaut
