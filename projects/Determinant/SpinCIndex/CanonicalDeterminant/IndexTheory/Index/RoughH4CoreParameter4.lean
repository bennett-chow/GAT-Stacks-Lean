import IndexTheory.Index.RoughH4ProductRealization4
import IndexTheory.Index.SpinorVariationH3JointRealization4
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH4CoreParameter4
private theorem affine_of_pointwise
    {B E G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G]
    (A : B → (E →L[ℂ] G))
    (hadd : ∀ b c u, A (b + c) u - A 0 u =
      (A b u - A 0 u) + (A c u - A 0 u))
    (hsmul : ∀ (r : ℝ) b u, A (r • b) u - A 0 u = r • (A b u - A 0 u))
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ b u, ‖A b u - A 0 u‖ ≤ K * ‖b‖ * ‖u‖) :
    ∃ W : B →L[ℝ] (E →L[ℂ] G),
      (∀ b, A b = A 0 + W b) ∧
      ∀ b c, ‖A b - A c‖ ≤ K * ‖b - c‖ := by
  let L : B →ₗ[ℝ] (E →L[ℂ] G) :=
    { toFun := fun b => A b - A 0
      map_add' := fun b c => ContinuousLinearMap.ext (hadd b c)
      map_smul' := fun r b => ContinuousLinearMap.ext (hsmul r b) }
  have hL : ∀ b, ‖L b‖ ≤ K * ‖b‖ := by
    intro b
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg b))
    intro u
    exact hbound b u
  let W := L.mkContinuous K hL
  refine ⟨W, ?_, ?_⟩
  · intro b
    change A b = A 0 + (A b - A 0)
    abel
  · intro b c
    have he : A b - A c = W (b - c) := by
      change A b - A c = A (b - c) - A 0
      have hl := L.map_sub b c
      change A (b - c) - A 0 = (A b - A 0) - (A c - A 0) at hl
      rw [hl]
      abel
    rw [he]
    exact hL (b-c)
private theorem family_point_bound
    {B F G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G]
    (V : B →L[ℝ] (F →L[ℂ] G)) (K : ℝ)
    (hV : ∀ b, ‖V b‖ ≤ K * ‖b‖) :
    ∀ b v, ‖V b v‖ ≤ K * ‖b‖ * ‖v‖ := by
  intro b v
  exact ((V b).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hV b) (norm_nonneg v))

private theorem family_point_data
    {B F G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G]
    (V : B →L[ℝ] (F →L[ℂ] G)) (K : ℝ)
    (hV : ∀ b, ‖V b‖ ≤ K * ‖b‖) :
    (∀ v, V 0 v = 0) ∧
    (∀ b c v, V (b+c) v = V b v + V c v) ∧
    (∀ (r : ℝ) b v, V (r • b) v = r • V b v) ∧
    (∀ b v, ‖V b v‖ ≤ K * ‖b‖ * ‖v‖) := by
  refine ⟨?_, ?_, ?_, family_point_bound V K hV⟩
  · intro v
    simp only [map_zero, zero_apply]
  · intro b c v
    simp only [map_add, add_apply]
  · intro r b v
    simp only [map_smul, smul_apply]

private theorem family_point_data_auto
    {B F G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G]
    (V : B →L[ℝ] (F →L[ℂ] G)) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ v, V 0 v = 0) ∧
      (∀ b c v, V (b+c) v = V b v + V c v) ∧
      (∀ (r : ℝ) b v, V (r • b) v = r • V b v) ∧
      (∀ b v, ‖V b v‖ ≤ K * ‖b‖ * ‖v‖) :=
  ⟨‖V‖, norm_nonneg V, family_point_data V ‖V‖ V.le_opNorm⟩

private theorem affine_of_point_model
    {B E F G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G]
    (A : B → (E →L[ℂ] G)) (D : E →L[ℂ] G) (J : E → F) (V : B → F → G)
    (hA : ∀ b u, A b u = D u + V b (J u))
    (hz : ∀ v, V 0 v = 0)
    (ha : ∀ b c v, V (b+c) v = V b v + V c v)
    (hs : ∀ (r : ℝ) b v, V (r • b) v = r • V b v)
    (K : ℝ) (hK : 0 ≤ K)
    (hv : ∀ b v, ‖V b v‖ ≤ K * ‖b‖ * ‖v‖)
    (hj : ∀ u, ‖J u‖ ≤ ‖u‖) :
    ∃ W : B →L[ℝ] (E →L[ℂ] G),
      (∀ b, A b = D + W b) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ b c, ‖A b - A c‖ ≤ L * ‖b-c‖ := by
  have hzero : A 0 = D := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [hA, hz, add_zero]
  have h : ∃ W : B →L[ℝ] (E →L[ℂ] G),
      (∀ b, A b = A 0 + W b) ∧
      ∀ b c, ‖A b - A c‖ ≤ K * ‖b-c‖ := by
    refine affine_of_pointwise A ?_ ?_ K hK ?_
    · intro b c u
      simp only [hA, hz, ha, add_zero, add_sub_cancel_left]
    · intro r b u
      simp only [hA, hz, hs, add_zero, add_sub_cancel_left]
    · intro b u
      simp only [hA, hz, add_zero, add_sub_cancel_left]
      exact (hv b (J u)).trans
        (mul_le_mul_of_nonneg_left (hj u) (mul_nonneg hK (norm_nonneg b)))

  obtain ⟨W, hW, hbound⟩ := h
  exact ⟨W, fun b => (hW b).trans (congrArg (fun T => T + W b) hzero), K, hK, hbound⟩

private def choose_family {X : Type*} {P : ℝ → X → Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! V : X, P K V) : X :=
  h.choose_spec.2.choose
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

@[instance_reducible] private def ngOfIPS {X : Type*} [g₀ : NormedAddCommGroup X]
    (_n : InnerProductSpace ℝ X) : NormedAddCommGroup X := g₀
set_option backward.isDefEq.respectTransparency true in
private local instance coefficientAmbientNG : NormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  Submodule.normedAddCommGroup
    (HermitianSectionH4.h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
@[instance_reducible] private def coefficientSpace :=
  (realH4InnerProductSpace Q ρ a b ha hb).toNormedSpace
@[instance_reducible] private def coefficientNG :=
  @ngOfIPS _ _ (realH4InnerProductSpace Q ρ a b ha hb)
attribute [local instance] coefficientNG coefficientSpace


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



private local instance positiveH1RealModule : Module ℝ (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  Submodule.module' (HermitianSectionH1.h1Submodule (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
private local instance positiveH1RealNormedSpace : NormedSpace ℝ (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  Submodule.normedSpace (HermitianSectionH1.h1Submodule (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
private local instance negativeH1RealModule : Module ℝ (HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  Submodule.module' (HermitianSectionH1.h1Submodule (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
private local instance negativeH1RealNormedSpace : NormedSpace ℝ (HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  Submodule.normedSpace (HermitianSectionH1.h1Submodule (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
private local instance positiveH2RealModule : Module ℝ (HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  Submodule.module' (HermitianSectionH2.h2Submodule (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
private local instance positiveH2RealNormedSpace : NormedSpace ℝ (HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  Submodule.normedSpace (HermitianSectionH2.h2Submodule (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
private local instance negativeH2RealModule : Module ℝ (HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  Submodule.module' (HermitianSectionH2.h2Submodule (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
private local instance negativeH2RealNormedSpace : NormedSpace ℝ (HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  Submodule.normedSpace (HermitianSectionH2.h2Submodule (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
private local instance positiveH3RealModule : Module ℝ (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  Submodule.module' (HermitianSectionH3.h3Submodule (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
private local instance positiveH3RealNormedSpace : NormedSpace ℝ (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  Submodule.normedSpace (HermitianSectionH3.h3Submodule (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
private local instance negativeH3RealModule : Module ℝ (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  Submodule.module' (HermitianSectionH3.h3Submodule (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
private local instance negativeH3RealNormedSpace : NormedSpace ℝ (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  Submodule.normedSpace (HermitianSectionH3.h3Submodule (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)


private def positive_core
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
  RoughH4ProductRealization4.positiveH4Dirac (I := I) (g := g) (C := C)
    q hm hq η c d hc hd
    (choose_family (Spin4.VariationJointCompletion4.exists_positiveH3_family
      Q ρ a b ha hb q hm hq η c d hc hd) β)

private abbrev positive_point_data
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
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k))) :=
  let h := Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd
  let V := choose_family h
  @family_point_data_auto (realH4Subspace Q ρ a b ha hb) (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (coefficientNG Q ρ a b ha hb) (coefficientSpace Q ρ a b ha hb) _ (HermitianSectionH3.h3InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace _ _
    V

set_option maxHeartbeats 12000000 in
abbrev positive_affine_parameter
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
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k))) :=
  let h := Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd
  let V := choose_family h
  let hh := positive_point_data Q ρ a b ha hb q hm hq η c d hc hd
  let hp := hh.choose_spec.2
  @affine_of_point_model (realH4Subspace Q ρ a b ha hb) (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (coefficientNG Q ρ a b ha hb) (coefficientSpace Q ρ a b ha hb) _ (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).toNormedSpace _ _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace _ _
    (positive_core Q ρ a b ha hb q hm hq η c d hc hd)
    (Spin4.H4Realization4.positiveH4Dirac C (geometricForms g q hm hq)
      g q hm hq (geometricForms_regularity g q hm hq) η c d hc hd)
    (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (fun β v => V β v) (fun _ _ => rfl)
    hp.1 hp.2.1 hp.2.2.1 hh.choose hh.choose_spec.1 hp.2.2.2
    (HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)

end IndexTheory.Index.RoughH4CoreParameter4
