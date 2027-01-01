import IndexTheory.Index.SpinorVariationFourthBilinear4
import IndexTheory.Index.JointDenseExtension
import IndexTheory.Index.RoughH4CoefficientL2Family4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.VariationJointCompletion4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real
open VariationUniform4 VariationCompact4 VariationWeitzenbock4
open SpinorVariationH3Bound4 VariationFourthBilinear4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance canonicalRealNormedSpace {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] : NormedSpace ℝ Z :=
  NormedSpace.restrictScalars ℝ ℂ Z

private theorem joint_pointwise
    {S T X Y Z : Type*}
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [CompleteSpace Z]
    (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y) (he : DenseRange e) (hf : DenseRange f)
    (B : S →ₗ[ℝ] (T →ₗ[ℂ] Z)) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ s t, ‖B s t‖ ≤ K * ‖e s‖ * ‖f t‖) :
    ∃! V : X →L[ℝ] (Y →L[ℂ] Z),
      (∀ s t, V (e s) (f t) = B s t) ∧ (∀ x, ‖V x‖ ≤ K * ‖x‖) := by
  obtain ⟨V,hV,_⟩ := JointDenseExtension.exists_unique_extension e f he hf B K hK hB
  refine ⟨V,⟨hV.1,fun x => (V.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hV.2 (norm_nonneg x))⟩,?_⟩
  intro W hW
  exact JointDenseExtension.eq_of_dense e f he hf W V
    (fun s t => (hW.1 s t).trans (hV.1 s t).symm)

private def family_property
    {S T X Y Z : Type*}
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y) (B : S →ₗ[ℝ] (T →ₗ[ℂ] Z)) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧ ∃! V : X →L[ℝ] (Y →L[ℂ] Z),
      (∀ s t, V (e s) (f t) = B s t) ∧ (∀ x, ‖V x‖ ≤ C * ‖x‖)

private theorem joint_pack
    {S T X Y Z : Type*}
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [CompleteSpace Z]
    (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y) (he : DenseRange e) (hf : DenseRange f)
    (B : S →ₗ[ℝ] (T →ₗ[ℂ] Z)) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ s t, ‖B s t‖ ≤ K * ‖e s‖ * ‖f t‖) : family_property e f B := by
  exact ⟨K,hK,joint_pointwise e f he hf B K hK hB⟩

/-- Two dense smooth images determine the lower diagram on the SAME coefficient
space. No normed-space dictionary on that coefficient space is needed. -/
private theorem lower_diagram
    {S T X Y Z Y₀ Z₀ : Type*}
    [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀]
    (e : S → X) (f : T → Y) (he : DenseRange e) (hf : DenseRange f)
    (V : X →L[ℝ] (Y →L[ℂ] Z)) (W : X →L[ℝ] (Y₀ →L[ℂ] Z₀))
    (b : Y →L[ℂ] Y₀) (c : Z →L[ℂ] Z₀)
    (hs : ∀ s t, c (V (e s) (f t)) = W (e s) (b (f t))) :
    ∀ x y, c (V x y) = W x (b y) := by
  have hfirst (s : S) (y : Y) : c (V (e s) y) = W (e s) (b y) := by
    apply isClosed_property hf
      (isClosed_eq (c.continuous.comp (V (e s)).continuous)
        ((W (e s)).continuous.comp b.continuous))
    exact hs s
  intro x y
  apply isClosed_property he
    (isClosed_eq (show Continuous (fun x => c (V x y)) by fun_prop)
      (show Continuous (fun x => W x (b y)) by fun_prop))
  exact fun s => hfirst s y

private theorem joint_pack_lower
    {S T X Y Z : Type*}
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [CompleteSpace Z]
    (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y) (he : DenseRange e) (hf : DenseRange f)
    (B : S →ₗ[ℝ] (T →ₗ[ℂ] Z)) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ s t, ‖B s t‖ ≤ K * ‖e s‖ * ‖f t‖)
    {Y₀ Z₀ : Type*}
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀]
    (W : X →L[ℝ] (Y₀ →L[ℂ] Z₀)) (b : Y →L[ℂ] Y₀) (c : Z →L[ℂ] Z₀)
    (hs : ∀ s t, c (B s t) = W (e s) (b (f t))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃! V : X →L[ℝ] (Y →L[ℂ] Z),
      (∀ s t, V (e s) (f t) = B s t) ∧ (∀ x, ‖V x‖ ≤ C * ‖x‖) ∧
      (∀ x y, c (V x y) = W x (b y)) := by
  obtain ⟨V,hV,huni⟩ := joint_pointwise e f he hf B K hK hB
  have hs' : ∀ s t, c (V (e s) (f t)) = W (e s) (b (f t)) :=
    fun s t => (congrArg c (hV.1 s t)).trans (hs s t)
  have hcomm := lower_diagram e f he hf V W b c hs'
  exact ⟨K,hK,V,⟨hV.1,hV.2,hcomm⟩,fun V' hV' => huni V' ⟨hV'.1,hV'.2.1⟩⟩

/-- Pure-function boundary prevents comparing stored mixed-linear dictionaries. -/
private theorem joint_pack_functions
    {S T X Y Z : Type*}
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y) (he : DenseRange e) (hf : DenseRange f)
    (B : S → T → Z)
    (ha : ∀ s t u, B s (t + u) = B s t + B s u)
    (hs : ∀ s (z : ℂ) t, B s (z • t) = z • B s t)
    (hca : ∀ s r t, B (s+r) t = B s t + B r t)
    (hcs : ∀ (r : ℝ) s t, B (r • s) t = r • B s t)
    (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ s t, ‖B s t‖ ≤ K * ‖e s‖ * ‖f t‖)
    {Y₀ Z₀ : Type*}
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀]
    (W : X →L[ℝ] (Y₀ →L[ℂ] Z₀)) (b : Y →L[ℂ] Y₀) (c : Z →L[ℂ] Z₀)
    (hlow : ∀ s t, c (B s t) = W (e s) (b (f t))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃! V : X →L[ℝ] (Y →L[ℂ] Z),
      (∀ s t, V (e s) (f t) = B s t) ∧ (∀ x, ‖V x‖ ≤ C * ‖x‖) ∧
      (∀ x y, c (V x y) = W x (b y)) := by
  let L : S →ₗ[ℝ] (T →ₗ[ℂ] Z) :=
    { toFun s := { toFun := B s, map_add' := ha s, map_smul' := hs s }
      map_add' := fun s r => LinearMap.ext (hca s r)
      map_smul' := fun r s => LinearMap.ext (hcs r s) }
  exact joint_pack_lower e f he hf L K hK hB W b c hlow

/-- Faithful lower realization supplies all mixed linearity; the smooth
output is passed only as a function with its actual lower equation. -/
private theorem joint_pack_via_faithful_lower
    {S T X Y Z : Type*}
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y) (he : DenseRange e) (hf : DenseRange f)
    (B : S → T → Z) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ s t, ‖B s t‖ ≤ K * ‖e s‖ * ‖f t‖)
    {Y₀ Z₀ : Type*}
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀]
    (W : X →L[ℝ] (Y₀ →L[ℂ] Z₀)) (b : Y →L[ℂ] Y₀) (c : Z →L[ℂ] Z₀)
    (hc : Function.Injective c)
    (hlow : ∀ s t, c (B s t) = W (e s) (b (f t))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃! V : X →L[ℝ] (Y →L[ℂ] Z),
      (∀ s t, V (e s) (f t) = B s t) ∧ (∀ x, ‖V x‖ ≤ C * ‖x‖) ∧
      (∀ x y, c (V x y) = W x (b y)) := by
  have ha : ∀ s t u, B s (t + u) = B s t + B s u := by
    intro s t u
    apply hc
    simp only [map_add, hlow]
  have hs : ∀ s (z : ℂ) t, B s (z • t) = z • B s t := by
    intro s z t
    apply hc
    simp only [map_smul, hlow]
  have hca : ∀ s r t, B (s+r) t = B s t + B r t := by
    intro s r t
    apply hc
    simp only [map_add, hlow, add_apply]
  have hcs : ∀ (r : ℝ) s t, B (r • s) t = r • B s t := by
    intro r s t
    apply hc
    have hcr : c (r • B s t) = r • c (B s t) :=
      (c.restrictScalars ℝ).map_smul r (B s t)
    rw [hcr]
    simp only [map_smul, hlow, smul_apply]
  exact joint_pack_functions e f he hf B ha hs hca hcs K hK hB W b c hlow

private theorem left_bound {S T U : Type*}
    {P : ℝ → S → T → Prop} {Q : ℝ → S → U → Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, (∀ t, P K s t) ∧ (∀ u, Q K s u)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, P K s t := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun s t => (h s).1 t⟩

private theorem right_bound {S T U : Type*}
    {P : ℝ → S → T → Prop} {Q : ℝ → S → U → Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, (∀ t, P K s t) ∧ (∀ u, Q K s u)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s u, Q K s u := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun s u => (h s).2 u⟩

private theorem joint_pack_via_faithful_exists
    {S T X Y Z : Type*}
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (e : S →ₗ[ℝ] X) (f : T →ₗ[ℂ] Y) (he : DenseRange e) (hf : DenseRange f)
    (B : S → T → Z)
    (hB : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, ‖B s t‖ ≤ K * ‖e s‖ * ‖f t‖)
    {Y₀ Z₀ : Type*}
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀]
    (W : X →L[ℝ] (Y₀ →L[ℂ] Z₀)) (b : Y →L[ℂ] Y₀) (c : Z →L[ℂ] Z₀)
    (hc : Function.Injective c)
    (hlow : ∀ s t, c (B s t) = W (e s) (b (f t))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃! V : X →L[ℝ] (Y →L[ℂ] Z),
      (∀ s t, V (e s) (f t) = B s t) ∧ (∀ x, ‖V x‖ ≤ C * ‖x‖) ∧
      (∀ x y, c (V x y) = W x (b y)) := by
  obtain ⟨K,hK,hB⟩ := hB
  exact joint_pack_via_faithful_lower e f he hf B K hK hB W b c hc hlow

@[instance_reducible] private def ngOfIPS {X : Type*} [g₀ : NormedAddCommGroup X]
    (_n : InnerProductSpace ℝ X) : NormedAddCommGroup X := g₀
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
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]



variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance positiveComplete : CompleteSpace (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH4.h4Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeComplete : CompleteSpace (HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH4.h4Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd

/-- The actual smooth product has exactly the same original L2 action. -/
private theorem positive_smooth_lower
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

    (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (positiveH4SmoothProduct g q hm hq η c d hc hd β s) =
      RoughH4CoefficientL2Family4.positiveVariationH4 Q ρ a b ha hb q hm hq
        (realSmoothH4 Q ρ a b ha hb β)
        (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd s)) := by
  have hlow := congrArg
    (fun A : PositiveL2Space C g →L[ℂ] NegativeL2Space C g => A (positiveSmoothEmbedding C g s))
    (RoughH4CoefficientL2Family4.positiveVariationH4_smooth Q ρ a b ha hb q hm hq β)
  exact (congrArg (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
      (positiveH4SmoothProduct_apply g q hm hq η c d hc hd β s)).trans
    ((hlow.trans (positiveVariationL2_smooth g q hm hq β s)).symm)

/-- The actual smooth product has exactly the same original L2 action. -/
private theorem negative_smooth_lower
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

    (β : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g) :
    HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (negativeH4SmoothProduct g q hm hq η c d hc hd β s) =
      RoughH4CoefficientL2Family4.negativeVariationH4 Q ρ a b ha hb q hm hq
        (realSmoothH4 Q ρ a b ha hb β)
        (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd s)) := by
  have hlow := congrArg
    (fun A : NegativeL2Space C g →L[ℂ] PositiveL2Space C g => A (negativeSmoothEmbedding C g s))
    (RoughH4CoefficientL2Family4.negativeVariationH4_smooth Q ρ a b ha hb q hm hq β)
  exact (congrArg (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
      (negativeH4SmoothProduct_apply g q hm hq η c d hc hd β s)).trans
    ((hlow.trans (negativeVariationL2_smooth g q hm hq β s)).symm)


private abbrev actual_positive_bound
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
 :=
  left_bound (exists_uniform_H4_smoothProduct_bound (C := C) g q hm hq η c d hc hd Q ρ a b ha hb)

private abbrev actual_negative_bound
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
 :=
  right_bound (exists_uniform_H4_smoothProduct_bound (C := C) g q hm hq η c d hc hd Q ρ a b ha hb)

set_option maxHeartbeats 4000000 in
/-- The actual joint estimate and both original densities construct a unique
completed family with its exact original L2 diagram. -/
abbrev exists_positiveH4_family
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
 :=
  @joint_pack_via_faithful_exists
    (SmoothRealOneForm (I := I) (M := M)) (PositiveSmoothL2 C g)
    (realH4Subspace Q ρ a b ha hb) (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    _ _ _ _ (coefficientNG Q ρ a b ha hb) (coefficientSpace Q ρ a b ha hb)
    _ _ _ _ _
    (realSmoothH4 Q ρ a b ha hb) (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (denseRange_realSmoothH4 Q ρ a b ha hb) (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (fun β s => positiveH4SmoothProduct g q hm hq η c d hc hd β s)
    (actual_positive_bound Q ρ a b ha hb q hm hq η c d hc hd)

    _ _ _ _ _ _
    (RoughH4CoefficientL2Family4.positiveVariationH4 Q ρ a b ha hb q hm hq)
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH4.inclusion_injective (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g η c d hc hd)
    (positive_smooth_lower Q ρ a b ha hb q hm hq η c d hc hd)


set_option maxHeartbeats 4000000 in
/-- The actual joint estimate and both original densities construct a unique
completed family with its exact original L2 diagram. -/
abbrev exists_negativeH4_family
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
 :=
  @joint_pack_via_faithful_exists
    (SmoothRealOneForm (I := I) (M := M)) (NegativeSmoothL2 C g)
    (realH4Subspace Q ρ a b ha hb) (HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    _ _ _ _ (coefficientNG Q ρ a b ha hb) (coefficientSpace Q ρ a b ha hb)
    _ _ _ _ _
    (realSmoothH4 Q ρ a b ha hb) (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (denseRange_realSmoothH4 Q ρ a b ha hb) (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (fun β s => negativeH4SmoothProduct g q hm hq η c d hc hd β s)
    (actual_negative_bound Q ρ a b ha hb q hm hq η c d hc hd)

    _ _ _ _ _ _
    (RoughH4CoefficientL2Family4.negativeVariationH4 Q ρ a b ha hb q hm hq)
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (HermitianSectionH4.inclusion_injective (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g η c d hc hd)
    (negative_smooth_lower Q ρ a b ha hb q hm hq η c d hc hd)


end IndexTheory.Index.Spin4.VariationJointCompletion4
