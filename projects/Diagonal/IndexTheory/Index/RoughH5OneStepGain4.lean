import IndexTheory.Index.RoughH4CompletedGain4
import IndexTheory.Index.SpinorVariationH4JointRealization4
import IndexTheory.Index.SpinorReferenceH5Domain4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH5OneStepGain4

private def operator_sub_image {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) (f : Y) (u : X) : Y := f - T u

private theorem second_transport {X Y : Type*} (G : Set (X × Y))
    (x : X) {y z : Y} (h : y = z) (hz : (x,z) ∈ G) : (x,y) ∈ G :=
  (congrArg (fun w => (x,w) ∈ G) h).mpr hz

private theorem same_lower_equation {X Y Z : Type*} (J : X → Y) (D : X → Z)
    (hJ : Function.Injective J) {x y : X} {z : Z}
    (hxy : J x = J y) (hD : D y = z) : D x = z :=
  (congrArg D (hJ hxy)).trans hD

private theorem shifted_image {X Y U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (J : Y →L[ℂ] V) (T : X →L[ℂ] Y) (E : X →L[ℂ] U)
    (A : U →L[ℂ] V) (hT : ∀ x, J (T x) = A (E x))
    (p : Y) (x : X) (u : U) (f : V) (hp : J p = f) (hx : E x = u) :
    J (p - T x) = f - A u :=
  (map_sub J p (T x)).trans
    (congrArg₂ (· - ·) hp ((hT x).trans (congrArg A hx)))

private theorem recursive_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) (x : X) (p : Y)
    (f u B C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hT : ‖T‖ ≤ A)
    (hp : ‖p‖ ≤ f) (hx : ‖x‖ ≤ B*(f+u)) :
    C * (‖p - T x‖ + u) ≤ C * (1 + A * B) * (f+u) := by
  have ht : ‖T x‖ ≤ A * ‖x‖ :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x))
  have hn : ‖p - T x‖ ≤ f + A * (B*(f+u)) :=
    (norm_sub_le p (T x)).trans (add_le_add hp
      (ht.trans (mul_le_mul_of_nonneg_left hx hA)))
  have he : f + A*(B*(f+u)) + u = (1+A*B)*(f+u) := by ring
  have hnu : ‖p - T x‖ + u ≤ f + A*(B*(f+u)) + u := add_le_add hn le_rfl
  exact (mul_le_mul_of_nonneg_left hnu hC).trans_eq
    ((congrArg (C * ·) he).trans (mul_assoc C (1+A*B) (f+u)).symm)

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


/-- Actual finite final regularity step; all product and lower-gain premises are discharged. -/
theorem exists_uniform_positive_H5_lifts (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀
    (β : realH4Subspace Q ρ a b ha hb) (_ : ‖β‖ ≤ R),
      ∀ (u : PositiveL2Space C g) (f : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd),
        (u,HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) ∈ RoughH1TransposeGraph4.positiveTransposeGraph Q ρ a b ha hb q hm hq (realToH3 Q ρ a b ha hb β) →
        ∃! v : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd,
          HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v = u ∧
          RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β) (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v) = HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f ∧
          ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  have h4 := RoughH4CompletedGain4.exists_uniform_positive_H4_lifts
    Q ρ a b ha hb q hm hq η c d hc hd R hR
  have hp4 := Spin4.VariationJointCompletion4.exists_positiveH4_family
    Q ρ a b ha hb q hm hq η c d hc hd
  let V4 := hp4.choose_spec.2.choose
  have p4 := hp4.choose_spec.2.choose_spec.1
  let A4 := hp4.choose * R
  have hA4 : 0 ≤ A4 := mul_nonneg hp4.choose_spec.1 hR
  have h5 := Spin4.ReferenceH5Domain4.exists_reference_H5_Peetre_lifts
    (C := C) g q hm hq η c d hc hd
  let B4 := h4.choose
  let C5 := h5.choose
  let B5 := C5 * (1 + A4 * B4)
  have hB4 : 0 ≤ B4 := h4.choose_spec.1
  have hC5 : 0 ≤ C5 := h5.choose_spec.1
  have hB5 : 0 ≤ B5 := mul_nonneg hC5 (add_nonneg zero_le_one (mul_nonneg hA4 hB4))
  refine ⟨B5,hB5,?_⟩
  intro β hβ u f huf
  let M4 := V4 β
  have hM4 := p4.2.2 β
  have hN4 : ‖M4‖ ≤ A4 := (p4.2.1 β).trans
    (mul_le_mul_of_nonneg_left hβ hp4.choose_spec.1)
  have hl4 := h4.choose_spec.2 β hβ u
    (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) huf
  obtain ⟨u4,⟨hu4,hD4,hu4b⟩,_⟩ := hl4
  have hb4 : ‖u4‖ ≤ B4 * (‖f‖ + ‖u‖) :=
    hu4b.trans (mul_le_mul_of_nonneg_left
      (add_le_add (HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) le_rfl) hB4)
  have hshift := (RoughH1TransposeGraph4.mem_positiveTransposeGraph_reference
    Q ρ a b ha hb q hm hq (realToH3 Q ρ a b ha hb β) u (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f)).mp huf
  let f4 : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd := operator_sub_image M4 f u4
  have hf4 : HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f4 =
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f - positiveVariationH3 Q ρ a b ha hb q hm hq (realToH3 Q ρ a b ha hb β) u :=
    shifted_image (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) M4 (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
      (positiveVariationH3 Q ρ a b ha hb q hm hq (realToH3 Q ρ a b ha hb β)) hM4 f u4 u
      (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) rfl hu4
  have hg4 := second_transport _ u hf4 hshift
  have hl5 := h5.choose_spec.2.1 u f4 hg4
  obtain ⟨u5,⟨hu5,_,hu5b⟩,_⟩ := hl5
  have hb5 : ‖u5‖ ≤ B5 * (‖f‖ + ‖u‖) :=
    hu5b.trans (recursive_bound M4 u4 f ‖f‖ ‖u‖ B4 C5 A4 hC5 hA4 hN4
      (le_refl ‖f‖) hb4)
  have hD5 : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)
      (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u5) = HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f :=
    same_lower_equation (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
      (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β))
      (HermitianSectionH1.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (hu5.trans hu4.symm) hD4
  exact ⟨u5,⟨hu5,hD5,hb5⟩,fun v hv =>
    HermitianSectionH5.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (hv.1.trans hu5.symm)⟩

/-- Actual finite final regularity step; all product and lower-gain premises are discharged. -/
theorem exists_uniform_negative_H5_lifts (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀
    (β : realH4Subspace Q ρ a b ha hb) (_ : ‖β‖ ≤ R),
      ∀ (u : NegativeL2Space C g) (f : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd),
        (u,HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) ∈ RoughH1TransposeGraph4.negativeTransposeGraph Q ρ a b ha hb q hm hq (realToH3 Q ρ a b ha hb β) →
        ∃! v : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd,
          HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v = u ∧
          RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β) (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v) = HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f ∧
          ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  have h4 := RoughH4CompletedGain4.exists_uniform_negative_H4_lifts
    Q ρ a b ha hb q hm hq η c d hc hd R hR
  have hp4 := Spin4.VariationJointCompletion4.exists_negativeH4_family
    Q ρ a b ha hb q hm hq η c d hc hd
  let V4 := hp4.choose_spec.2.choose
  have p4 := hp4.choose_spec.2.choose_spec.1
  let A4 := hp4.choose * R
  have hA4 : 0 ≤ A4 := mul_nonneg hp4.choose_spec.1 hR
  have h5 := Spin4.ReferenceH5Domain4.exists_reference_H5_Peetre_lifts
    (C := C) g q hm hq η c d hc hd
  let B4 := h4.choose
  let C5 := h5.choose
  let B5 := C5 * (1 + A4 * B4)
  have hB4 : 0 ≤ B4 := h4.choose_spec.1
  have hC5 : 0 ≤ C5 := h5.choose_spec.1
  have hB5 : 0 ≤ B5 := mul_nonneg hC5 (add_nonneg zero_le_one (mul_nonneg hA4 hB4))
  refine ⟨B5,hB5,?_⟩
  intro β hβ u f huf
  let M4 := V4 β
  have hM4 := p4.2.2 β
  have hN4 : ‖M4‖ ≤ A4 := (p4.2.1 β).trans
    (mul_le_mul_of_nonneg_left hβ hp4.choose_spec.1)
  have hl4 := h4.choose_spec.2 β hβ u
    (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) huf
  obtain ⟨u4,⟨hu4,hD4,hu4b⟩,_⟩ := hl4
  have hb4 : ‖u4‖ ≤ B4 * (‖f‖ + ‖u‖) :=
    hu4b.trans (mul_le_mul_of_nonneg_left
      (add_le_add (HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) le_rfl) hB4)
  have hshift := (RoughH1TransposeGraph4.mem_negativeTransposeGraph_reference
    Q ρ a b ha hb q hm hq (realToH3 Q ρ a b ha hb β) u (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f)).mp huf
  let f4 : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd := operator_sub_image M4 f u4
  have hf4 : HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f4 =
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f - negativeVariationH3 Q ρ a b ha hb q hm hq (realToH3 Q ρ a b ha hb β) u :=
    shifted_image (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) M4 (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
      (negativeVariationH3 Q ρ a b ha hb q hm hq (realToH3 Q ρ a b ha hb β)) hM4 f u4 u
      (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) rfl hu4
  have hg4 := second_transport _ u hf4 hshift
  have hl5 := h5.choose_spec.2.2 u f4 hg4
  obtain ⟨u5,⟨hu5,_,hu5b⟩,_⟩ := hl5
  have hb5 : ‖u5‖ ≤ B5 * (‖f‖ + ‖u‖) :=
    hu5b.trans (recursive_bound M4 u4 f ‖f‖ ‖u‖ B4 C5 A4 hC5 hA4 hN4
      (le_refl ‖f‖) hb4)
  have hD5 : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)
      (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u5) = HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f :=
    same_lower_equation (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
      (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β))
      (HermitianSectionH1.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (hu5.trans hu4.symm) hD4
  exact ⟨u5,⟨hu5,hD5,hb5⟩,fun v hv =>
    HermitianSectionH5.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (hv.1.trans hu5.symm)⟩

end IndexTheory.Index.RoughH5OneStepGain4
