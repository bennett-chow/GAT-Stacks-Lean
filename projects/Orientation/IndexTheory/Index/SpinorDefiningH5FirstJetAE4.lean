import IndexTheory.Index.HermitianDefiningClassicalJets
import IndexTheory.Index.DenseBCFLpAgreement
import IndexTheory.Index.SpinorH1ChartDerivatives4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.DefiningClassicalFirstJets4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 H1ChartDerivatives4
open scoped Manifold ContDiff Topology BoundedContinuousFunction

private theorem directional_ae_of_dense
    {S X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) (e : S → X) (he : DenseRange e)
    (T₁ : X → (E →ᵇ (E →L[ℝ] F))) (hT₁ : Continuous T₁)
    (Q : E → X → Lp F 2 μ) (hQ : ∀ v, Continuous (Q v))
    (hs : ∀ s v, (Q v (e s) : E → F) =ᵐ[μ] fun y => T₁ (e s) y v)
    (u : X) (v : E) : (fun y => T₁ u y v) =ᵐ[μ] (Q v u : E → F) := by
  let ev := (ContinuousLinearMap.apply ℝ F v).compLeftContinuousBounded E
  exact DenseBCFLpAgreement.ae_eq_of_dense μ e he (fun z => ev (T₁ z)) (Q v)
    (ev.continuous.comp hT₁) (hQ v) (fun s => hs s v) u

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance positiveH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance positiveH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
private local instance negativeH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb

/-- The actual defining classical derivative is AE the SAME original H1 weak
chart derivative. All maps, estimates, densities and original projections are constructed. -/
theorem exists_positive_H5_classical_firstJet
    {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

    (j : J) :
    ∃ (T : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb → (EuStd →ᵇ positiveSpinors))
      (T₁ : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ] (EuStd →ᵇ (EuStd →L[ℝ] positiveSpinors))),
      Continuous T ∧
      (∀ s y, T (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s) y =
          chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y) ∧
      (∀ s y, T₁ (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s) y =
          fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) y) ∧
      ∀ u, ContDiff ℝ 2 (T u) ∧ (∀ y, HasFDerivAt (T u) (T₁ u y) y) ∧
        (T u : EuStd → positiveSpinors) =ᵐ[volume]
          (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
              I g ρ a b ha hb u) : EuStd → positiveSpinors) ∧
        ∀ v : EuStd, (fun y => T₁ u y v) =ᵐ[volume]
          (positiveDerivative A g q R ρ a b ha hb (a j) (b j) (ρ j) (ha j) (hb j) v
            (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
              I g ρ a b ha hb u) : EuStd → positiveSpinors) := by
  obtain ⟨T,T₁,hT,hTs,hT₁s,hclass⟩ :=
    HermitianDefiningClassicalJets.exists_original_H5_value_firstJet
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (by simp) j
  let D (v : EuStd) := (positiveDerivative A g q R ρ a b ha hb (a j) (b j) (ρ j)
    (ha j) (hb j) v).comp (HermitianSectionH5.toH1 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
  have hs (s : SmoothL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (riemannianVolumeMeasure I M g)) (v : EuStd) :
      (D v (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => T₁ (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
          (V := C.positiveCore.Fiber) I g ρ a b ha hb s) y v := by
    have hD : D v (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
        HermitianSectionH1.derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) v (toSection I _ s) :=
      positiveDerivative_smooth A g q R ρ a b ha hb (a j) (b j) (ρ j) (ha j) (hb j) v s
    have hraw := (chartCoordinates_fderiv_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ s) v).coeFn_toLp
    filter_upwards [hraw] with y hy
    exact (congrArg (fun z : Lp positiveSpinors 2 (volume : Measure EuStd) => z y) hD).trans
      (hy.trans (congrArg (fun L : EuStd →L[ℝ] positiveSpinors => L v) (hT₁s s y)).symm)
  refine ⟨T,T₁,hT,hTs,hT₁s,fun u => ⟨(hclass u).1,(hclass u).2.1,(hclass u).2.2,?_⟩⟩
  intro v
  exact directional_ae_of_dense volume
    (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb)
    (HermitianSectionH5.denseRange_smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb) T₁ T₁.continuous (fun v u => D v u) (fun v => (D v).continuous) hs u v

/-- The actual defining classical derivative is AE the SAME original H1 weak
chart derivative. All maps, estimates, densities and original projections are constructed. -/
theorem exists_negative_H5_classical_firstJet
    {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

    (j : J) :
    ∃ (T : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb → (EuStd →ᵇ negativeSpinors))
      (T₁ : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ] (EuStd →ᵇ (EuStd →L[ℝ] negativeSpinors))),
      Continuous T ∧
      (∀ s y, T (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s) y =
          chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y) ∧
      (∀ s y, T₁ (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s) y =
          fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) y) ∧
      ∀ u, ContDiff ℝ 2 (T u) ∧ (∀ y, HasFDerivAt (T u) (T₁ u y) y) ∧
        (T u : EuStd → negativeSpinors) =ᵐ[volume]
          (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
              I g ρ a b ha hb u) : EuStd → negativeSpinors) ∧
        ∀ v : EuStd, (fun y => T₁ u y v) =ᵐ[volume]
          (negativeDerivative A g q R ρ a b ha hb (a j) (b j) (ρ j) (ha j) (hb j) v
            (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
              I g ρ a b ha hb u) : EuStd → negativeSpinors) := by
  obtain ⟨T,T₁,hT,hTs,hT₁s,hclass⟩ :=
    HermitianDefiningClassicalJets.exists_original_H5_value_firstJet
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (by simp) j
  let D (v : EuStd) := (negativeDerivative A g q R ρ a b ha hb (a j) (b j) (ρ j)
    (ha j) (hb j) v).comp (HermitianSectionH5.toH1 (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha hb)
  have hs (s : SmoothL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I (riemannianVolumeMeasure I M g)) (v : EuStd) :
      (D v (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => T₁ (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors)
          (V := C.negativeCore.Fiber) I g ρ a b ha hb s) y v := by
    have hD : D v (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
        HermitianSectionH1.derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) v (toSection I _ s) :=
      negativeDerivative_smooth A g q R ρ a b ha hb (a j) (b j) (ρ j) (ha j) (hb j) v s
    have hraw := (chartCoordinates_fderiv_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ s) v).coeFn_toLp
    filter_upwards [hraw] with y hy
    exact (congrArg (fun z : Lp negativeSpinors 2 (volume : Measure EuStd) => z y) hD).trans
      (hy.trans (congrArg (fun L : EuStd →L[ℝ] negativeSpinors => L v) (hT₁s s y)).symm)
  refine ⟨T,T₁,hT,hTs,hT₁s,fun u => ⟨(hclass u).1,(hclass u).2.1,(hclass u).2.2,?_⟩⟩
  intro v
  exact directional_ae_of_dense volume
    (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb)
    (HermitianSectionH5.denseRange_smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb) T₁ T₁.continuous (fun v u => D v u) (fun v => (D v).continuous) hs u v

end IndexTheory.Index.Spin4.DefiningClassicalFirstJets4
#lint- only unusedArguments simpNF synTaut
