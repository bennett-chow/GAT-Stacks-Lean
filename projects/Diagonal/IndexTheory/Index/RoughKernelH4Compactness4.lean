import IndexTheory.Index.RoughH5OneStepGain4
import IndexTheory.Index.HermitianSectionH5Rellich
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughKernelH4Compactness4
private theorem zero_rhs_scalar_bound (a k z u b : ℝ) (hz : z = 0)
    (h : a ≤ k * (z + u)) (hk : 0 ≤ k) (hu : u ≤ b) : a ≤ k * b := by
  subst z
  exact h.trans (by simpa only [zero_add] using mul_le_mul_of_nonneg_left hu hk)

private theorem graph_rhs_transport {X Y : Type*} (G : Set (X × Y))
    (x : X) {y z : Y} (h : y = z) (hz : (x,z) ∈ G) : (x,y) ∈ G :=
  (congrArg (fun w => (x,w) ∈ G) h).mpr hz

private theorem subsequence_of_faithful_lifts {X Y Z : Type*}
    [NormedAddCommGroup X] [TopologicalSpace Y]
    (J : X → Y) (i : Y → Z) (j : X → Z) (hi : Function.Injective i)
    (hj : ∀ v, i (J v) = j v) (s : ℕ → Y) (L : ℝ)
    (hlift : ∀ n, ∃ v : X, j v = i (s n) ∧ ‖v‖ ≤ L)
    (hcompact : ∀ v : ℕ → X, (∀ n, ‖v n‖ ≤ L) →
      ∃ (φ : ℕ → ℕ) (w : Y), StrictMono φ ∧
        Filter.Tendsto (fun n => J (v (φ n))) Filter.atTop (nhds w)) :
    ∃ (φ : ℕ → ℕ) (w : Y), StrictMono φ ∧
      Filter.Tendsto (fun n => s (φ n)) Filter.atTop (nhds w) := by
  choose v hv hn using hlift
  obtain ⟨φ,w,hφ,hw⟩ := hcompact v hn
  have he (n : ℕ) : J (v n) = s n := hi ((hj (v n)).trans (hv n))
  exact ⟨φ,w,hφ,by simpa only [he] using hw⟩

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


/-- Uniform original coefficient and L2 balls give a strong original H4
subsequence of actual rough Dirac kernel spinors. Coefficients need not converge. -/
theorem positive_kernel_H4_subsequence
    (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (β : ℕ → realH4Subspace Q ρ a b ha hb) (hβ : ∀ n, ‖β n‖ ≤ R)
    (s : ℕ → HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hs : ∀ n, ‖HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (s n)‖ ≤ B)
    (hD : ∀ n, RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd
      (realToH3 Q ρ a b ha hb (β n))
      (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (s n)) = 0) :
    ∃ (φ : ℕ → ℕ)
      (w : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd),
      StrictMono φ ∧ Filter.Tendsto (fun n => s (φ n)) Filter.atTop (𝓝 w) := by
  have hg := RoughH5OneStepGain4.exists_uniform_positive_H5_lifts
    Q ρ a b ha hb q hm hq η c d hc hd R hR
  let K := hg.choose
  have hK := hg.choose_spec.1
  have hgain := hg.choose_spec.2
  have hKB : 0 ≤ K * B := mul_nonneg hK hB
  have hlift (n : ℕ) : ∃ v : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd,
      HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v =
        HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (s n) ∧
      ‖v‖ ≤ K * B := by
    let u := HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (s n)
    let f : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd := 0
    have hgraph0 := (RoughH1TransposeGraph4.mem_positiveTransposeGraph_iff_H1
      Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb (β n)) u
      (0 : NegativeL2Space C g)).mpr
      (Exists.intro (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (s n))
        (And.intro rfl (hD n)))
    have hgraph := graph_rhs_transport _ u
      ((HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).map_zero)
      hgraph0
    have hl := hgain (β n) (hβ n) u f hgraph
    let v := hl.choose
    have hv := hl.choose_spec.1
    refine ⟨v,hv.1,?_⟩
    exact zero_rhs_scalar_bound _ K ‖f‖ ‖u‖ B
      (norm_zero) hv.2.2 hK (hs n)
  exact subsequence_of_faithful_lifts
    (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH4.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (fun _ => rfl) s (K * B) hlift
    (fun v hv => HermitianSectionH5Rellich.bounded_h5_subsequence
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v (K * B) hKB hv)


/-- Uniform original coefficient and L2 balls give a strong original H4
subsequence of actual rough Dirac kernel spinors. Coefficients need not converge. -/
theorem negative_kernel_H4_subsequence
    (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (β : ℕ → realH4Subspace Q ρ a b ha hb) (hβ : ∀ n, ‖β n‖ ≤ R)
    (s : ℕ → HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hs : ∀ n, ‖HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (s n)‖ ≤ B)
    (hD : ∀ n, RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd
      (realToH3 Q ρ a b ha hb (β n))
      (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (s n)) = 0) :
    ∃ (φ : ℕ → ℕ)
      (w : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd),
      StrictMono φ ∧ Filter.Tendsto (fun n => s (φ n)) Filter.atTop (𝓝 w) := by
  have hg := RoughH5OneStepGain4.exists_uniform_negative_H5_lifts
    Q ρ a b ha hb q hm hq η c d hc hd R hR
  let K := hg.choose
  have hK := hg.choose_spec.1
  have hgain := hg.choose_spec.2
  have hKB : 0 ≤ K * B := mul_nonneg hK hB
  have hlift (n : ℕ) : ∃ v : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd,
      HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v =
        HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (s n) ∧
      ‖v‖ ≤ K * B := by
    let u := HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (s n)
    let f : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd := 0
    have hgraph0 := (RoughH1TransposeGraph4.mem_negativeTransposeGraph_iff_H1
      Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb (β n)) u
      (0 : PositiveL2Space C g)).mpr
      (Exists.intro (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (s n))
        (And.intro rfl (hD n)))
    have hgraph := graph_rhs_transport _ u
      ((HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).map_zero)
      hgraph0
    have hl := hgain (β n) (hβ n) u f hgraph
    let v := hl.choose
    have hv := hl.choose_spec.1
    refine ⟨v,hv.1,?_⟩
    exact zero_rhs_scalar_bound _ K ‖f‖ ‖u‖ B
      (norm_zero) hv.2.2 hK (hs n)
  exact subsequence_of_faithful_lifts
    (HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH4.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (fun _ => rfl) s (K * B) hlift
    (fun v hv => HermitianSectionH5Rellich.bounded_h5_subsequence
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v (K * B) hKB hv)

end IndexTheory.Index.RoughKernelH4Compactness4
