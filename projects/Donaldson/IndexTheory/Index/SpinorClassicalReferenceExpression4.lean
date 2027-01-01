import IndexTheory.Index.SpinorNestedH5FirstJetAE4
import IndexTheory.Index.SpinorChartCoefficientExtension4
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.ClassicalReferenceResidual4
open Filter Set MeasureTheory
open scoped ContDiff Topology

private theorem first_order_properties
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {n : ℕ} (v : Fin n → E) (B : Option (Fin n) → E → F →L[ℝ] G)
    (hB : ∀ i, ContDiff ℝ ∞ (B i) ∧ HasCompactSupport (B i))
    (f : E → F) (hf : ContDiff ℝ 2 f)
    (U : E → F) (U1 : Fin n → E → F)
    (hU : f =ᵐ[μ] U) (hU1 : ∀ i, (fun y => fderiv ℝ f y (v i)) =ᵐ[μ] U1 i) :
    let r := fun y => (∑ i, B (some i) y (fderiv ℝ f y (v i))) + B none y (f y)
    ContDiff ℝ 1 r ∧ HasCompactSupport r ∧ MemLp r 2 μ ∧
      r =ᵐ[μ] (fun y => (∑ i, B (some i) y (U1 i y)) + B none y (U y)) := by
  have hd (i : Fin n) : ContDiff ℝ 1 (fun y => fderiv ℝ f y (v i)) :=
    (hf.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hterm (i : Option (Fin n)) (w : E → F) :
      HasCompactSupport (fun y => B i y (w y)) := by
    apply (hB i).2.mono
    intro y hy hz
    exact hy (by simp only [hz, zero_apply])
  have hr : ContDiff ℝ 1
      (fun y => (∑ i, B (some i) y (fderiv ℝ f y (v i))) + B none y (f y)) :=
    (ContDiff.sum (fun i _ => ((hB (some i)).1.of_le (by simp)).clm_apply (hd i))).add
      (((hB none).1.of_le (by simp)).clm_apply (hf.of_le (by norm_num)))
  have hc : HasCompactSupport
      (fun y => (∑ i, B (some i) y (fderiv ℝ f y (v i))) + B none y (f y)) :=
    by
      have hs : HasCompactSupport (∑ i : Fin n, (fun y => B (some i) y (fderiv ℝ f y (v i)))) :=
        HasCompactSupport.finset_sum (fun i _ => hterm (some i) (fun y => fderiv ℝ f y (v i)))
      have he : ((∑ i : Fin n, (fun y => B (some i) y (fderiv ℝ f y (v i)))) +
          (fun y => B none y (f y))) =
          (fun y => (∑ i, B (some i) y (fderiv ℝ f y (v i))) + B none y (f y)) := by
        funext y
        simp only [Pi.add_apply,Finset.sum_apply]
      exact he ▸ hs.add (hterm none f)
  refine ⟨hr,hc,hr.continuous.memLp_of_hasCompactSupport hc,?_⟩
  filter_upwards [hU, Filter.eventually_all.mpr hU1] with y hy hy1
  simp only [hy, hy1]

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 H1ChartDerivatives4
open ChartCoefficientExtension4 ChartCoefficients4
open scoped Manifold ContDiff Topology BoundedContinuousFunction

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


/-- The genuine reference first-order expression of a nested original H5
representative is C1 and L2, and uses exactly the original completed H1 jets.
This is the reference part of the rough equation; no rough PDE is assumed. -/
theorem exists_positive_H5_reference_expression (j : J)
    (ξ : C^∞⟮I, M; ℝ⟯) (hξa : tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) (a j) (b j))
    (u : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    ∃ f : EuStd → positiveSpinors, ContDiff ℝ 2 f ∧
      f =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j)
        (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
        (tsupport_mul_subset_right.trans (hb j))
        (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) : EuStd → positiveSpinors) ∧
      (∀ v : EuStd, (fun y => fderiv ℝ f y v) =ᵐ[volume] (positiveDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        v (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb u) : EuStd → positiveSpinors)) ∧
      let r := (fun y => (∑ i, extendedPositiveCoefficient A g q (a j) (b j) hK hKΩ (some i) y
        (fderiv ℝ f y (EuclideanSpace.single i 1))) + extendedPositiveCoefficient A g q (a j) (b j) hK hKΩ none y (f y))
      ContDiff ℝ 1 r ∧ HasCompactSupport r ∧ MemLp r 2 (volume : Measure EuStd) ∧
      r =ᵐ[volume] (fun y => (∑ i, extendedPositiveCoefficient A g q (a j) (b j) hK hKΩ (some i) y
        ((positiveDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        (EuclideanSpace.single i 1) (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb u) : EuStd → positiveSpinors) y)) +
        extendedPositiveCoefficient A g q (a j) (b j) hK hKΩ none y ((chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j)
        (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
        (tsupport_mul_subset_right.trans (hb j))
        (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) : EuStd → positiveSpinors) y)) ∧
      (∀ᶠ y in 𝓝ˢ K, r y = WeakChartTranspose4.positiveChartExpression A g q (a j) (b j)
        (f ∘ toEuclidean) (toEuclidean.symm y)) := by
  obtain ⟨T,T1,_,_,_,_,hclass⟩ :=
    NestedClassicalJets4.exists_positive_H5_nested_firstJet A g q R ρ a b ha hb j ξ hξa
  have hder (v : EuStd) : (fun y => fderiv ℝ (T u) y v) =ᵐ[volume] (positiveDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        v (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb u) : EuStd → positiveSpinors) := by
    filter_upwards [(hclass u).2.2.2 v] with y hy
    exact (congrArg (fun L : EuStd →L[ℝ] positiveSpinors => L v)
      ((hclass u).2.1 y).fderiv).trans hy
  refine ⟨T u,(hclass u).1,(hclass u).2.2.1,hder,?_⟩
  have hp := first_order_properties (μ := (volume : Measure EuStd))
    (fun i => EuclideanSpace.single i 1) (extendedPositiveCoefficient A g q (a j) (b j) hK hKΩ)
    (fun i => ⟨(extendedPositiveCoefficient_properties A g q R (a j) (b j) hK hKΩ i).1,
      (extendedPositiveCoefficient_properties A g q R (a j) (b j) hK hKΩ i).2.1⟩)
    (T u) (hclass u).1 _ _ (hclass u).2.2.1 (fun i => hder (EuclideanSpace.single i 1))
  refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_⟩
  filter_upwards [extendedPositiveExpression_eq_chartExpression_near A g q (a j) (b j) hK hKΩ] with y hy
  exact hy (T u)

/-- The genuine reference first-order expression of a nested original H5
representative is C1 and L2, and uses exactly the original completed H1 jets.
This is the reference part of the rough equation; no rough PDE is assumed. -/
theorem exists_negative_H5_reference_expression (j : J)
    (ξ : C^∞⟮I, M; ℝ⟯) (hξa : tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) (a j) (b j))
    (u : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    ∃ f : EuStd → negativeSpinors, ContDiff ℝ 2 f ∧
      f =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j)
        (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
        (tsupport_mul_subset_right.trans (hb j))
        (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) : EuStd → negativeSpinors) ∧
      (∀ v : EuStd, (fun y => fderiv ℝ f y v) =ᵐ[volume] (negativeDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        v (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb u) : EuStd → negativeSpinors)) ∧
      let r := (fun y => (∑ i, extendedNegativeCoefficient A g q (a j) (b j) hK hKΩ (some i) y
        (fderiv ℝ f y (EuclideanSpace.single i 1))) + extendedNegativeCoefficient A g q (a j) (b j) hK hKΩ none y (f y))
      ContDiff ℝ 1 r ∧ HasCompactSupport r ∧ MemLp r 2 (volume : Measure EuStd) ∧
      r =ᵐ[volume] (fun y => (∑ i, extendedNegativeCoefficient A g q (a j) (b j) hK hKΩ (some i) y
        ((negativeDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        (EuclideanSpace.single i 1) (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb u) : EuStd → negativeSpinors) y)) +
        extendedNegativeCoefficient A g q (a j) (b j) hK hKΩ none y ((chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j)
        (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
        (tsupport_mul_subset_right.trans (hb j))
        (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) : EuStd → negativeSpinors) y)) ∧
      (∀ᶠ y in 𝓝ˢ K, r y = WeakChartTranspose4.negativeChartExpression A g q (a j) (b j)
        (f ∘ toEuclidean) (toEuclidean.symm y)) := by
  obtain ⟨T,T1,_,_,_,_,hclass⟩ :=
    NestedClassicalJets4.exists_negative_H5_nested_firstJet A g q R ρ a b ha hb j ξ hξa
  have hder (v : EuStd) : (fun y => fderiv ℝ (T u) y v) =ᵐ[volume] (negativeDerivative A g q R ρ a b ha hb (a j) (b j) (ξ * ρ j)
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        v (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb u) : EuStd → negativeSpinors) := by
    filter_upwards [(hclass u).2.2.2 v] with y hy
    exact (congrArg (fun L : EuStd →L[ℝ] negativeSpinors => L v)
      ((hclass u).2.1 y).fderiv).trans hy
  refine ⟨T u,(hclass u).1,(hclass u).2.2.1,hder,?_⟩
  have hp := first_order_properties (μ := (volume : Measure EuStd))
    (fun i => EuclideanSpace.single i 1) (extendedNegativeCoefficient A g q (a j) (b j) hK hKΩ)
    (fun i => ⟨(extendedNegativeCoefficient_properties A g q R (a j) (b j) hK hKΩ i).1,
      (extendedNegativeCoefficient_properties A g q R (a j) (b j) hK hKΩ i).2.1⟩)
    (T u) (hclass u).1 _ _ (hclass u).2.2.1 (fun i => hder (EuclideanSpace.single i 1))
  refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_⟩
  filter_upwards [extendedNegativeExpression_eq_chartExpression_near A g q (a j) (b j) hK hKΩ] with y hy
  exact hy (T u)

end IndexTheory.Index.Spin4.ClassicalReferenceResidual4
#lint- only unusedArguments simpNF synTaut
