import IndexTheory.Index.RoughH4Assembly4
import IndexTheory.Index.RoughH4ProductRealization4
import IndexTheory.Index.RoughH4Inhomogeneous4
import IndexTheory.Index.FredholmRealizationComparison

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH4ConditionalComparison4

/-- The actual stronger Fredholm operator and its two analytic-index identifications. -/
def FredholmIndexAgreement {Es Fs Eh Fh Er Fr : Type*}
    [AddCommGroup Es] [Module ℂ Es] [TopologicalSpace Es]
    [AddCommGroup Fs] [Module ℂ Fs] [TopologicalSpace Fs]
    [AddCommGroup Eh] [Module ℂ Eh] [TopologicalSpace Eh]
    [AddCommGroup Fh] [Module ℂ Fh] [TopologicalSpace Fh]
    [AddCommGroup Er] [Module ℂ Er] [TopologicalSpace Er]
    [AddCommGroup Fr] [Module ℂ Fr] [TopologicalSpace Fr]
    (Ds : Es →L[ℂ] Fs) (Dh : Eh →L[ℂ] Fh) (Dref : Er →L[ℂ] Fr) : Prop :=
  Ds.IsFredholm ∧ Ds.toLinearMap.index = Dh.toLinearMap.index ∧
    Ds.toLinearMap.index = Dref.toLinearMap.index

private theorem compare_full {Es Fs Eh Fh : Type*}
    [NormedAddCommGroup Es] [NormedSpace ℂ Es]
    [NormedAddCommGroup Fs] [NormedSpace ℂ Fs]
    [NormedAddCommGroup Eh] [NormedSpace ℂ Eh]
    [NormedAddCommGroup Fh] [NormedSpace ℂ Fh]
    [CompleteSpace Es] [CompleteSpace Fs]
    (Ds : Es →L[ℂ] Fs) (Dh : Eh →L[ℂ] Fh)
    (jE : Es →L[ℂ] Eh) (jF : Fs →L[ℂ] Fh)
    (hc : ∀ v, Dh (jE v) = jF (Ds v))
    (hjE : Function.Injective jE) (hjF : Function.Injective jF)
    (hreg : ∀ u f, Dh u = jF f → u ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF) :
    Ds.IsFredholm ∧ Ds.toLinearMap.index = Dh.toLinearMap.index :=
  ⟨RealizationComparison.isFredholm Ds Dh jE jF hc hjE hjF hreg hDh hdense,
    RealizationComparison.index_eq Ds Dh jE jF hc hjE hjF hreg hDh hdense⟩

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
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


open RoughH4ProductRealization4

/-- Conditional direct H4/H1 comparison, using actual finite regularity.
The original positive H1 family supplies Fredholmness and the SAME complex
analytic index. No numerical formula, H5 result, or H4 Fredholm premise is used. -/
abbrev positiveH4Dirac_fredholm_and_index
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
    (β : realH3Subspace Q ρ a b ha hb)
    (M1 : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (M2 : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (M3 : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hM1 : ∀ v, HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M1 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (hM2 : ∀ v, HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M2 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (hM3 : ∀ v, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M3 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    :=
  let D4 := positiveH4Dirac (C := C) q hm hq η c d hc hd M3
  let D1 := RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β
  let jE := HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
  let jF := HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
  letI : CompleteSpace (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
    HermitianSectionH4.h4Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
  letI : CompleteSpace (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
    HermitianSectionH3.h3Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
  let hc0 := fun v => (positiveH4Dirac_inclusion Q ρ a b ha hb q hm hq η c d hc hd β M3 hM3 v).symm
  let hreg := RoughH4Inhomogeneous4.positive_inhomogeneous_regularity Q ρ a b ha hb q hm hq η c d hc hd β M1 M2 M3 hM1 hM2 hM3
  let hD1 := RoughH1DiracFamily4.positiveH1Dirac_isFredholm Q ρ a b ha hb q hm hq η c d hc hd β
  let hjE := HermitianSectionH4.toH1_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
  let hjF := HermitianSectionH3.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
  let hdense := HermitianSectionH3.denseRange_inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
  let hcompare := @compare_full
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (NegativeL2Space C g)
    _ (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace
    _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
    _ _ _ _ _ _ D4 D1 jE jF hc0 hjE hjF hreg hD1 hdense
  And.intro hcompare.1 (And.intro hcompare.2 (hcompare.2.trans
    (RoughH1DiracFamily4.positiveH1Dirac_same_index Q ρ a b ha hb q hm hq η c d hc hd β)))

end IndexTheory.Index.RoughH4ConditionalComparison4
