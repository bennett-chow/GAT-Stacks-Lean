import IndexTheory.Index.RoughH4PositiveFacade4
import IndexTheory.Index.RoughH4CoreEquivalenceWitnesses4
import IndexTheory.Index.RoughH1Annihilator4
import IndexTheory.Index.FredholmAnnihilatorExtension
import IndexTheory.Index.FredholmRealification
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
private theorem complex_weak_extension
    {Es Fs Eh Fh : Type*}
    [NormedAddCommGroup Es] [NormedSpace ℂ Es]
    [NormedAddCommGroup Fs] [NormedSpace ℂ Fs]
    [NormedAddCommGroup Eh] [NormedSpace ℂ Eh]
    [NormedAddCommGroup Fh] [NormedSpace ℂ Fh]
    (Ds : Es →L[ℂ] Fs) (Dh : Eh →L[ℂ] Fh)
    (jE : Es →L[ℂ] Eh) (jF : Fs →L[ℂ] Fh)
    (hcomm : ∀ x, Dh (jE x) = jF (Ds x))
    (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF)
    (ℓ : Fs →L[ℝ] ℝ) (hAnn : ∀ x, ℓ (Ds x) = 0) :
    ∃ ℓw : Fh →L[ℝ] ℝ, (∀ y, ℓw (jF y) = ℓ y) ∧ (∀ x, ℓw (Dh x) = 0) := by
  exact IndexTheory.Index.RealizationComparison.exists_weak_annihilator_extension
    (Ds.restrictScalars ℝ) (Dh.restrictScalars ℝ) (jE.restrictScalars ℝ) (jF.restrictScalars ℝ)
    hcomm hjF hreg (IndexTheory.Index.isFredholm_realification Dh hDh) hdense ℓ hAnn

private theorem finish_recovery
    {X F E Y V Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [Zero Z]
    (Ds : X → F) (Dh : E → Y) (jF : F → Y) (N : V → Z) (jV : V → Y)
    (hext : ∀ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (Ds x) = 0) →
      ∃ ℓw : Y →L[ℝ] ℝ, (∀ y, ℓw (jF y) = ℓ y) ∧ (∀ x, ℓw (Dh x) = 0))
    (hrec : ∀ ℓw : Y →L[ℝ] ℝ, (∀ x, ℓw (Dh x) = 0) →
      ∃ v, N v = 0 ∧ ∀ z, ℓw z = Complex.re (inner ℂ z (jV v)))
    (ℓ : F →L[ℝ] ℝ) (hAnn : ∀ x, ℓ (Ds x) = 0) :
    ∃ ℓw : Y →L[ℝ] ℝ, (∀ y, ℓw (jF y) = ℓ y) ∧ (∀ x, ℓw (Dh x) = 0) ∧
      ∃ v, N v = 0 ∧ (∀ z, ℓw z = Complex.re (inner ℂ z (jV v))) ∧
        ∀ y, ℓ y = Complex.re (inner ℂ (jF y) (jV v)) := by
  obtain ⟨ℓw,he,ha⟩ := hext ℓ hAnn
  obtain ⟨v,hv,hr⟩ := hrec ℓw ha
  exact ⟨ℓw,he,ha,v,hv,hr,fun y => (he y).symm.trans (hr (jF y))⟩

namespace IndexTheory.Index.RoughH4StrongAnnihilator4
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



/-- The SAME original-H3 real annihilator extends to the original L2 target and annihilates the actual original-H1 operator. All realization hypotheses are discharged. -/
abbrev exists_positive_weak_extension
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
  @complex_weak_extension
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (NegativeL2Space C g)
    _ (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace
    _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace _ _ _ _
    (RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β) (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (fun u => (RoughH4CompletedOperator4.positiveH4Dirac_inclusion Q ρ a b ha hb q hm hq η c d hc hd β u).symm)
    (HermitianSectionH3.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (RoughH4CoreEquivalenceWitnesses4.positive_inhomogeneous_regularity Q ρ a b ha hb q hm hq η c d hc hd β)
    (RoughH1DiracFamily4.positiveH1Dirac_isFredholm Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β))
    (HermitianSectionH3.denseRange_inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)

/-- The actual opposite H1 kernel represents an extension of precisely the supplied original-H3 real functional. No extension, Riesz or kernel-lift premise remains. -/
abbrev exists_negativeH1_representation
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
  @finish_recovery
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (NegativeL2Space C g) (HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (PositiveL2Space C g)
    _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace _ _ _
    (RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β) (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)) (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)) (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (exists_positive_weak_extension Q ρ a b ha hb q hm hq η c d hc hd β)
    (RoughH1Annihilator4.exists_negativeH1_of_real_annihilator Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β))

end IndexTheory.Index.RoughH4StrongAnnihilator4
