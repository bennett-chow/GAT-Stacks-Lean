import IndexTheory.Index.SpinorDefiningH5FirstJetAE4
import IndexTheory.Index.HermitianSectionNestedCutoff
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.NestedClassicalJets4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 H1ChartDerivatives4
open scoped Manifold ContDiff Topology BoundedContinuousFunction

private def compactBCF {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] (f : E → F) (hf : Continuous f) (hc : HasCompactSupport f) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf
    (hc.exists_bound_of_continuous hf).choose (hc.exists_bound_of_continuous hf).choose_spec

private def rightJet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : E →ᵇ (E →L[ℝ] ℝ)) : (E →ᵇ F) →L[ℝ] (E →ᵇ (E →L[ℝ] F)) :=
  LinearMap.mkContinuous
    { toFun := fun f : E →ᵇ F => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y => (d y).smulRight (f y))
        (isBoundedBilinearMap_smulRight.continuous.comp (d.continuous.prodMk f.continuous))
        (‖d‖ * ‖f‖) (fun y => by
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul (d.norm_coe_le_norm y) (f.norm_coe_le_norm y) (norm_nonneg (f y)) (norm_nonneg d))
      map_add' := by intro f h; ext y v; simp
      map_smul' := by intro c f; ext y v; simp [smul_smul, mul_comm] }
    ‖d‖ (fun f => by
      apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg d) (norm_nonneg f))).2
      intro y
      change ‖(d y).smulRight (f y)‖ ≤ ‖d‖ * ‖f‖
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (d.norm_coe_le_norm y) (f.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg d))

private theorem cutoff_classical_pair
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r)
    (T : X → (E →ᵇ F)) (T1 : X → (E →ᵇ (E →L[ℝ] F)))
    (hT : Continuous T) (hT1 : Continuous T1)
    (hclass : ∀ u, ContDiff ℝ 2 (T u) ∧ ∀ y, HasFDerivAt (T u) (T1 u y) y) :
    ∃ (U : X → (E →ᵇ F)) (U1 : X → (E →ᵇ (E →L[ℝ] F))),
      Continuous U ∧ Continuous U1 ∧
      (∀ u y, U u y = r y • T u y) ∧
      (∀ u y, U1 u y = r y • T1 u y + (fderiv ℝ r y).smulRight (T u y)) ∧
      ∀ u, ContDiff ℝ 2 (U u) ∧ ∀ y, HasFDerivAt (U u) (U1 u y) y := by
  let rb := compactBCF r hr.continuous hrc
  let db := compactBCF (fderiv ℝ r) (hr.continuous_fderiv (by simp)) (hrc.fderiv ℝ)
  let U : X → (E →ᵇ F) := fun u => rb • T u
  let U1 : X → (E →ᵇ (E →L[ℝ] F)) := fun u => rb • T1 u + rightJet db (T u)
  have hU : Continuous U := by
    change Continuous (fun u => rb • T u)
    exact (continuous_const : Continuous (fun _ : X => rb)).smul hT
  have hU1a : Continuous (fun u => rb • T1 u) := (continuous_const : Continuous (fun _ : X => rb)).smul hT1
  have hU1b : Continuous (fun u => rightJet db (T u)) := (rightJet db).continuous.comp hT
  have hU1 : Continuous U1 := by
    let addMap := ContinuousLinearMap.fst ℝ (E →ᵇ (E →L[ℝ] F)) (E →ᵇ (E →L[ℝ] F)) +
      ContinuousLinearMap.snd ℝ (E →ᵇ (E →L[ℝ] F)) (E →ᵇ (E →L[ℝ] F))
    exact addMap.continuous.comp (hU1a.prodMk hU1b)
  refine ⟨U,U1,hU,hU1,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro u
  refine ⟨(hr.of_le (by simp)).smul (hclass u).1,?_⟩
  intro y
  exact ((hr.differentiable (by simp)) y).hasFDerivAt.smul ((hclass u).2 y)


set_option backward.isDefEq.respectTransparency true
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


/-- Actual nested-cutoff classical jets on the same original H5. -/
theorem exists_positive_H5_nested_firstJet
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

    (j : J) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξa : tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source) :
    ∃ (T : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb → (EuStd →ᵇ positiveSpinors))
      (T₁ : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb → (EuStd →ᵇ (EuStd →L[ℝ] positiveSpinors))),
      Continuous T ∧ Continuous T₁ ∧
      (∀ s y, T (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s) y =
          chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s) y) ∧
      (∀ s y, T₁ (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb s) y =
          fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s)) y) ∧
      ∀ u, ContDiff ℝ 2 (T u) ∧ (∀ y, HasFDerivAt (T u) (T₁ u y) y) ∧
        (T u : EuStd → positiveSpinors) =ᵐ[volume]
          (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I g (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
            (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
              I g ρ a b ha hb u) : EuStd → positiveSpinors) ∧
        ∀ v : EuStd, (fun y => T₁ u y v) =ᵐ[volume]
          (positiveDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j) (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) v
            (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
              I g ρ a b ha hb u) : EuStd → positiveSpinors) := by
  obtain ⟨T,T1,hT,hTs,_hT1s,hclass⟩ :=
    DefiningClassicalFirstJets4.exists_positive_H5_classical_firstJet A g q R ρ a b ha hb j
  let r := pushed I (a j) (ξ : M → ℝ)
  have hr : ContDiff ℝ ∞ r := contDiff_pushed I (a j)
    (isClosed_tsupport (ξ : M → ℝ)).isCompact hξa (Subset.refl _) ξ.contMDiff
  have hrc : HasCompactSupport r := pushed_hasCompactSupport I (a j)
    (isClosed_tsupport (ξ : M → ℝ)).isCompact hξa (Subset.refl _)
  obtain ⟨U,U1,hU,hU1,hUeq,_hU1eq,hUc⟩ :=
    cutoff_classical_pair r hr hrc T (fun u => T1 u) hT T1.continuous
      (fun u => ⟨(hclass u).1,(hclass u).2.1⟩)
  have hprod (s : PositiveSmoothL2 C g) :
      chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s) =
        fun y => r y • chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y := by
    funext y
    change pushed I (a j) (cutoffCoordinates I (b j) (ξ * ρ j) (toSection I _ s)) y = _
    simp only [chartCoordinatesLinear, LinearMap.coe_mk, AddHom.coe_mk, r, pushed,
      cutoffCoordinates]
    split_ifs <;> simp [mul_smul]
  have hUs (s : PositiveSmoothL2 C g) (y : EuStd) :
      U (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s) y =
        chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s) y := by
    exact (hUeq _ y).trans ((congrArg (fun z : positiveSpinors => r y • z) (hTs s y)).trans
      (congrFun (hprod s) y).symm)
  have hU1s (s : PositiveSmoothL2 C g) (y : EuStd) :
      U1 (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s) y =
        fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s)) y := by
    have heq : (U (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s) : EuStd → positiveSpinors) =
        chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s) := funext (hUs s)
    exact ((hUc _).2 y).fderiv.symm.trans (congrArg (fun f : EuStd → positiveSpinors => fderiv ℝ f y) heq)
  let D (v : EuStd) := (positiveDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
    (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) v).comp
    (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
  let Q := (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j)
    (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
    (tsupport_mul_subset_right.trans (hb j))).comp
      (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
  have hQs (s : PositiveSmoothL2 C g) :
      (Q (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s) : EuStd → positiveSpinors) =ᵐ[volume]
        (U (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb s) : EuStd → positiveSpinors) := by
    have hQ : Q (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s) =
        smoothChartL2 I g (a j) (b j) (ξ * ρ j).contMDiff
          (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) s :=
      chartL2_smoothEmbedding I g (a j) (b j) (ξ * ρ j).contMDiff
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) s
    have hraw := (chartCoordinates_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
      (tsupport_mul_subset_right.trans (hb j)) (toSection I _ s)).coeFn_toLp
    filter_upwards [hraw] with y hy
    exact (congrArg (fun z : Lp positiveSpinors 2 (volume : Measure EuStd) => z y) hQ).trans
      (hy.trans (hUs s y).symm)
  have hDs (s : PositiveSmoothL2 C g) (v : EuStd) :
      (D v (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => U1 (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb s) y v := by
    have hD : D v (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s) =
        HermitianSectionH1.derivativeL2Linear I (a j) (b j) (ξ * ρ j).contMDiff
          (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) v (toSection I _ s) :=
      positiveDerivative_smooth A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) v s
    have hraw := (chartCoordinates_fderiv_memLp (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
      (tsupport_mul_subset_right.trans (hb j)) (toSection I _ s) v).coeFn_toLp
    filter_upwards [hraw] with y hy
    exact (congrArg (fun z : Lp positiveSpinors 2 (volume : Measure EuStd) => z y) hD).trans
      (hy.trans (congrArg (fun L : EuStd →L[ℝ] positiveSpinors => L v) (hU1s s y)).symm)
  refine ⟨U,U1,hU,hU1,hUs,hU1s,fun u => ⟨(hUc u).1,(hUc u).2,?_,?_⟩⟩
  · exact DenseBCFLpAgreement.ae_eq_of_dense volume
      (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (HermitianSectionH5.denseRange_smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      U Q hU Q.continuous hQs u
  · intro v
    let ev := (ContinuousLinearMap.apply ℝ positiveSpinors v).compLeftContinuousBounded EuStd
    exact DenseBCFLpAgreement.ae_eq_of_dense volume
      (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (HermitianSectionH5.denseRange_smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fun z => ev (U1 z)) (D v) (ev.continuous.comp hU1) (D v).continuous (fun s => hDs s v) u

/-- Actual nested-cutoff classical jets on the same original H5. -/
theorem exists_negative_H5_nested_firstJet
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

    (j : J) (ξ : C^∞⟮I, M; ℝ⟯)
    (hξa : tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source) :
    ∃ (T : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb → (EuStd →ᵇ negativeSpinors))
      (T₁ : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb → (EuStd →ᵇ (EuStd →L[ℝ] negativeSpinors))),
      Continuous T ∧ Continuous T₁ ∧
      (∀ s y, T (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s) y =
          chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s) y) ∧
      (∀ s y, T₁ (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors)
        (V := C.negativeCore.Fiber) I g ρ a b ha hb s) y =
          fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s)) y) ∧
      ∀ u, ContDiff ℝ 2 (T u) ∧ (∀ y, HasFDerivAt (T u) (T₁ u y) y) ∧
        (T u : EuStd → negativeSpinors) =ᵐ[volume]
          (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I g (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
            (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
              I g ρ a b ha hb u) : EuStd → negativeSpinors) ∧
        ∀ v : EuStd, (fun y => T₁ u y v) =ᵐ[volume]
          (negativeDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j) (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) v
            (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
              I g ρ a b ha hb u) : EuStd → negativeSpinors) := by
  obtain ⟨T,T1,hT,hTs,_hT1s,hclass⟩ :=
    DefiningClassicalFirstJets4.exists_negative_H5_classical_firstJet A g q R ρ a b ha hb j
  let r := pushed I (a j) (ξ : M → ℝ)
  have hr : ContDiff ℝ ∞ r := contDiff_pushed I (a j)
    (isClosed_tsupport (ξ : M → ℝ)).isCompact hξa (Subset.refl _) ξ.contMDiff
  have hrc : HasCompactSupport r := pushed_hasCompactSupport I (a j)
    (isClosed_tsupport (ξ : M → ℝ)).isCompact hξa (Subset.refl _)
  obtain ⟨U,U1,hU,hU1,hUeq,_hU1eq,hUc⟩ :=
    cutoff_classical_pair r hr hrc T (fun u => T1 u) hT T1.continuous
      (fun u => ⟨(hclass u).1,(hclass u).2.1⟩)
  have hprod (s : NegativeSmoothL2 C g) :
      chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s) =
        fun y => r y • chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) y := by
    funext y
    change pushed I (a j) (cutoffCoordinates I (b j) (ξ * ρ j) (toSection I _ s)) y = _
    simp only [chartCoordinatesLinear, LinearMap.coe_mk, AddHom.coe_mk, r, pushed,
      cutoffCoordinates]
    split_ifs <;> simp [mul_smul]
  have hUs (s : NegativeSmoothL2 C g) (y : EuStd) :
      U (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s) y =
        chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s) y := by
    exact (hUeq _ y).trans ((congrArg (fun z : negativeSpinors => r y • z) (hTs s y)).trans
      (congrFun (hprod s) y).symm)
  have hU1s (s : NegativeSmoothL2 C g) (y : EuStd) :
      U1 (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s) y =
        fderiv ℝ (chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s)) y := by
    have heq : (U (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s) : EuStd → negativeSpinors) =
        chartCoordinatesLinear I (a j) (b j) (ξ * ρ j) (toSection I _ s) := funext (hUs s)
    exact ((hUc _).2 y).fderiv.symm.trans (congrArg (fun f : EuStd → negativeSpinors => fderiv ℝ f y) heq)
  let D (v : EuStd) := (negativeDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
    (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) v).comp
    (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
  let Q := (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j)
    (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
    (tsupport_mul_subset_right.trans (hb j))).comp
      (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
  have hQs (s : NegativeSmoothL2 C g) :
      (Q (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s) : EuStd → negativeSpinors) =ᵐ[volume]
        (U (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb s) : EuStd → negativeSpinors) := by
    have hQ : Q (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s) =
        smoothChartL2 I g (a j) (b j) (ξ * ρ j).contMDiff
          (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) s :=
      chartL2_smoothEmbedding I g (a j) (b j) (ξ * ρ j).contMDiff
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) s
    have hraw := (chartCoordinates_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
      (tsupport_mul_subset_right.trans (hb j)) (toSection I _ s)).coeFn_toLp
    filter_upwards [hraw] with y hy
    exact (congrArg (fun z : Lp negativeSpinors 2 (volume : Measure EuStd) => z y) hQ).trans
      (hy.trans (hUs s y).symm)
  have hDs (s : NegativeSmoothL2 C g) (v : EuStd) :
      (D v (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => U1 (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb s) y v := by
    have hD : D v (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s) =
        HermitianSectionH1.derivativeL2Linear I (a j) (b j) (ξ * ρ j).contMDiff
          (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) v (toSection I _ s) :=
      negativeDerivative_smooth A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) v s
    have hraw := (chartCoordinates_fderiv_memLp (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
      (tsupport_mul_subset_right.trans (hb j)) (toSection I _ s) v).coeFn_toLp
    filter_upwards [hraw] with y hy
    exact (congrArg (fun z : Lp negativeSpinors 2 (volume : Measure EuStd) => z y) hD).trans
      (hy.trans (congrArg (fun L : EuStd →L[ℝ] negativeSpinors => L v) (hU1s s y)).symm)
  refine ⟨U,U1,hU,hU1,hUs,hU1s,fun u => ⟨(hUc u).1,(hUc u).2,?_,?_⟩⟩
  · exact DenseBCFLpAgreement.ae_eq_of_dense volume
      (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (HermitianSectionH5.denseRange_smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      U Q hU Q.continuous hQs u
  · intro v
    let ev := (ContinuousLinearMap.apply ℝ negativeSpinors v).compLeftContinuousBounded EuStd
    exact DenseBCFLpAgreement.ae_eq_of_dense volume
      (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (HermitianSectionH5.denseRange_smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fun z => ev (U1 z)) (D v) (ev.continuous.comp hU1) (D v).continuous (fun s => hDs s v) u

end IndexTheory.Index.Spin4.NestedClassicalJets4
#lint- only unusedArguments simpNF synTaut
