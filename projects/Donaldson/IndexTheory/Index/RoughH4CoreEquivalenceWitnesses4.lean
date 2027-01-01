import IndexTheory.Index.RoughH4Inhomogeneous4
import IndexTheory.Index.FredholmRealizationComparison
import IndexTheory.Index.RoughH4ProductRealization4
import IndexTheory.Index.SpinorVariationH1JointRealization4
import IndexTheory.Index.SpinorVariationH2JointRealization4
import IndexTheory.Index.SpinorVariationH3JointRealization4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH4CoreEquivalenceWitnesses4
private theorem kernel_witness
    {𝕜 Es Fs Eh Fh : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Es] [NormedSpace 𝕜 Es]
    [NormedAddCommGroup Fs] [NormedSpace 𝕜 Fs]
    [NormedAddCommGroup Eh] [NormedSpace 𝕜 Eh]
    [NormedAddCommGroup Fh] [NormedSpace 𝕜 Fh]
    (Ds : Es →L[𝕜] Fs) (Dh : Eh →L[𝕜] Fh)
    (jE : Es →L[𝕜] Eh) (jF : Fs →L[𝕜] Fh)
    (hcomm : ∀ x, Dh (jE x) = jF (Ds x))
    (hjE : Function.Injective jE) (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range) :
    ∃ e : Ds.ker ≃ₗ[𝕜] Dh.ker, ∀ x, (e x : Eh) = jE (x : Es) :=
  ⟨RealizationComparison.kernelEquiv Ds Dh jE jF hcomm hjE hjF hreg, fun _ => rfl⟩

private theorem coker_witness
    {𝕜 Es Fs Eh Fh : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Es] [NormedSpace 𝕜 Es]
    [NormedAddCommGroup Fs] [NormedSpace 𝕜 Fs]
    [NormedAddCommGroup Eh] [NormedSpace 𝕜 Eh]
    [NormedAddCommGroup Fh] [NormedSpace 𝕜 Fh]
    (Ds : Es →L[𝕜] Fs) (Dh : Eh →L[𝕜] Fh)
    (jE : Es →L[𝕜] Eh) (jF : Fs →L[𝕜] Fh)
    (hcomm : ∀ x, Dh (jE x) = jF (Ds x))
    (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF) :
    ∃ e : (Fs ⧸ Ds.range) ≃ₗ[𝕜] Fh ⧸ Dh.range,
      ∀ y, e (Submodule.Quotient.mk y) = Submodule.Quotient.mk (jF y) :=
  ⟨RealizationComparison.cokerEquiv Ds Dh jE jF hcomm hjF hreg hDh hdense,
    fun _ => rfl⟩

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



/-- The original positive H1 equation with H3 right side lifts to the actual H4 range.
Every multiplication premise is discharged from the original realH4 coefficient. -/
abbrev positive_inhomogeneous_regularity
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
    (β : realH4Subspace Q ρ a b ha hb) :=
  let h1 := Spin4.VariationJointCompletion4.exists_positiveH1_family Q ρ a b ha hb q hm hq η c d hc hd
  let V1 := h1.choose_spec.2.choose
  let p1 := h1.choose_spec.2.choose_spec.1
  let h2 := Spin4.VariationJointCompletion4.exists_positiveH2_family Q ρ a b ha hb q hm hq η c d hc hd
  let V2 := h2.choose_spec.2.choose
  let p2 := h2.choose_spec.2.choose_spec.1
  let h3 := Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd
  let V3 := h3.choose_spec.2.choose
  let p3 := h3.choose_spec.2.choose_spec.1
  RoughH4Inhomogeneous4.positive_inhomogeneous_regularity
    Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)
    (V1 β) (V2 β) (V3 β) (p1.2.2 β) (p2.2.2 β) (p3.2.2 β)


/-- The actual strong-to-weak kernel equivalence at the SAME original realH4 coefficient. -/
abbrev exists_positiveKernelEquiv
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
    (β : realH4Subspace Q ρ a b ha hb) :=
  @kernel_witness
    ℂ
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (NegativeL2Space C g)
    _ _ (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace
    _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
    _ _ _ _ (RoughH4ProductRealization4.positiveH4Dirac (C := C) q hm hq η c d hc hd
    ((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose β)) (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (fun u => (RoughH4ProductRealization4.positiveH4Dirac_inclusion
    Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β) (((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose) β) (((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose_spec.1).2.2 β) u).symm)
    (HermitianSectionH4.toH1_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (positive_inhomogeneous_regularity Q ρ a b ha hb q hm hq η c d hc hd β)


/-- The actual quotient cokernels agree through the original H3-to-L2 target map. -/
abbrev exists_positiveCokerEquiv
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
    (β : realH4Subspace Q ρ a b ha hb) :=
  @coker_witness
    ℂ
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (NegativeL2Space C g)
    _ _ (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace
    _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
    _ _ _ _ (RoughH4ProductRealization4.positiveH4Dirac (C := C) q hm hq η c d hc hd
    ((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose β)) (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (fun u => (RoughH4ProductRealization4.positiveH4Dirac_inclusion
    Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β) (((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose) β) (((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose_spec.1).2.2 β) u).symm)
    (HermitianSectionH3.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (positive_inhomogeneous_regularity Q ρ a b ha hb q hm hq η c d hc hd β)
    (RoughH1DiracFamily4.positiveH1Dirac_isFredholm Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β))
    (HermitianSectionH3.denseRange_inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)


/-- The original strong range is the exact inverse image of the original weak range. -/
abbrev positive_range_eq_comap
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
    (β : realH4Subspace Q ρ a b ha hb) :=
  @RealizationComparison.range_eq_comap
    ℂ
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (NegativeL2Space C g)
    _ _ (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace
    _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
    _ _ _ _ (RoughH4ProductRealization4.positiveH4Dirac (C := C) q hm hq η c d hc hd
    ((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose β)) (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (fun u => (RoughH4ProductRealization4.positiveH4Dirac_inclusion
    Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β) (((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose) β) (((Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd).choose_spec.2.choose_spec.1).2.2 β) u).symm)
    (HermitianSectionH3.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (positive_inhomogeneous_regularity Q ρ a b ha hb q hm hq η c d hc hd β)

end IndexTheory.Index.RoughH4CoreEquivalenceWitnesses4
