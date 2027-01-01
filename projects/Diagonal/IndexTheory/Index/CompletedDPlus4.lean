import IndexTheory.Index.SmoothDPlusH4Bound4
import Mathlib.Analysis.Normed.Operator.Extend
import Lean
-- Exact unchanged inherited dictionaries from the source-bound canonical real-H4 module.
macro "completedRealH4Dict%" n:ident : term => do
  let base := Lean.Name.num `_private.IndexTheory.Index.MetricCotangentH4Real 0
  return Lean.mkIdent (base ++ `IndexTheory.Index.MetricCotangentH4Real ++ n.getId)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedDPlus4
private theorem extend_to_closed_range {A X Y : Type*}
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (e : A →ₗ[ℝ] X) (f : A →ₗ[ℝ] Y) (hd : DenseRange e)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ‖f a‖ ≤ K * ‖e a‖)
    (S : Submodule ℝ Y) (hS : IsClosed (S : Set Y)) (hr : ∀ a, f a ∈ S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : X →L[ℝ] Y,
      (∀ a, T (e a) = f a) ∧ ‖T‖ ≤ K ∧ (∀ x, T x ∈ S) := by
  obtain ⟨K,hK,hb⟩ := hb
  let T := f.extendOfNorm e
  have hs (a : A) : T (e a) = f a := LinearMap.extendOfNorm_eq hd ⟨K,hb⟩ a
  have hn : ‖T‖ ≤ K := LinearMap.opNorm_extendOfNorm_le hd hK hb
  have hrange (x : X) : T x ∈ S :=
    isClosed_property hd (hS.preimage T.continuous) (fun a => by rw [hs]; exact hr a) x
  refine ⟨K,hK,T,⟨hs,hn,hrange⟩,?_⟩
  intro U hU
  apply ContinuousLinearMap.ext
  exact fun x => congrFun (hd.equalizer U.continuous T.continuous
    (funext fun a => (hU.1 a).trans (hs a).symm)) x


private theorem extend_into_closed_range {A X Y : Type*}
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (e : A →ₗ[ℝ] X) (f : A →ₗ[ℝ] Y) (hd : DenseRange e)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ‖f a‖ ≤ K * ‖e a‖)
    (S : Submodule ℝ Y) (hS : IsClosed (S : Set Y)) (hr : ∀ a, f a ∈ S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : X →L[ℝ] S,
      (∀ a, (T (e a) : Y) = f a) ∧ ‖T‖ ≤ K := by
  obtain ⟨K,hK,T,hT,_⟩ := extend_to_closed_range e f hd hb S hS hr
  let U := T.codRestrict S hT.2.2
  have hs (a : A) : (U (e a) : Y) = f a := hT.1 a
  have hn : ‖U‖ ≤ K := U.opNorm_le_bound hK (fun x =>
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT.2.1 (norm_nonneg x)))
  refine ⟨K,hK,U,⟨hs,hn⟩,?_⟩
  intro V hV
  apply ContinuousLinearMap.ext
  exact fun x => congrFun (hd.equalizer V.continuous U.continuous
    (funext fun a => Subtype.ext ((hV.1 a).trans (hs a).symm))) x

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 SmoothDPlus4 SmoothDPlusH4Bound4
open MetricTwoFormRange4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {ι κ : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
  {L : Type*} [Fintype L]
  (τ : SmoothPartitionOfUnity L I M Set.univ) (c b : L → M)
  (hτc : ∀ j, tsupport (τ j) ⊆ (chartAt H (c j)).source)
  (hτb : ∀ j, tsupport (τ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance coefficientAmbientNG : NormedAddCommGroup
    (MetricCotangentH4Real.ComplexH4 Q σ a₀ b₀ ha₀ hb₀) :=
  (completedRealH4Dict% complexH4NormedAddCommGroup) Q σ a₀ b₀ ha₀ hb₀
private local instance coefficientAmbientModule : Module ℝ
    (MetricCotangentH4Real.ComplexH4 Q σ a₀ b₀ ha₀ hb₀) :=
  (completedRealH4Dict% complexH4RealModule) Q σ a₀ b₀ ha₀ hb₀
private local instance coefficientAmbientNS : NormedSpace ℝ
    (MetricCotangentH4Real.ComplexH4 Q σ a₀ b₀ ha₀ hb₀) :=
  (completedRealH4Dict% complexH4RealNormedSpace) Q σ a₀ b₀ ha₀ hb₀
private local instance coefficientNG : NormedAddCommGroup
    (MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀) :=
  @Submodule.normedAddCommGroup ℝ (MetricCotangentH4Real.ComplexH4 Q σ a₀ b₀ ha₀ hb₀) _
    ((completedRealH4Dict% complexH4NormedAddCommGroup) Q σ a₀ b₀ ha₀ hb₀)
    ((completedRealH4Dict% complexH4RealModule) Q σ a₀ b₀ ha₀ hb₀)
    (MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
private local instance coefficientModule : Module ℝ
    (MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀) :=
  Submodule.module (MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
private local instance coefficientNormedSpace : NormedSpace ℝ
    (MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀) :=
  (MetricCotangentH4Real.realH4InnerProductSpace Q σ a₀ b₀ ha₀ hb₀).toNormedSpace
set_option backward.isDefEq.respectTransparency true in
private local instance complexNormedSpace : NormedSpace ℂ
    (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g τ c b hτc hτb) :=
  (HermitianSectionH3.h3InnerProductSpace (F := C6) (V := (complexCore C).Fiber)
    I g τ c b hτc hτb).toNormedSpace
private local instance realModule : Module ℝ
    (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g τ c b hτc hτb) :=
  Module.complexToReal _
private local instance realNormedSpace : NormedSpace ℝ
    (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g τ c b hτc hτb) :=
  NormedSpace.restrictScalars ℝ ℂ _
private local instance scalarTower : IsScalarTower ℝ ℂ
    (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g τ c b hτc hτb) :=
  IsScalarTower.restrictScalars ℝ ℂ _
private local instance smoothRealModule : Module ℝ
    (HermitianSectionL2.SmoothL2 (F := C6) (V := (complexCore C).Fiber)
      I (riemannianVolumeMeasure I M g)) := Module.complexToReal _
private local instance smoothScalarTower : IsScalarTower ℝ ℂ
    (HermitianSectionL2.SmoothL2 (F := C6) (V := (complexCore C).Fiber)
      I (riemannianVolumeMeasure I M g)) := IsScalarTower.restrictScalars ℝ ℂ _

/-- The unique bounded realization of the same physical-i smooth d-plus on
original real H4, with image in the genuine all-chart imaginary-self-dual H3 range. -/
abbrev exists_unique_completed_dPlus :=
  extend_into_closed_range
    (MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀)
    (((HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g τ c b hτc hτb).restrictScalars ℝ).comp (dPlusLinear C g q hm hq))
    (MetricCotangentH4Real.denseRange_realSmoothH4 Q σ a₀ b₀ ha₀ hb₀)
    (exists_smooth_dPlus_H4_H3_bound C g q hm hq Q σ a₀ b₀ ha₀ hb₀ τ c b hτc hτb)
    (allChartRange (F := C6) (V := (complexCore C).Fiber) I g τ c b hτc hτb imaginarySelfDual)
    (isClosed_allChartRange (F := C6) (V := (complexCore C).Fiber)
      I g τ c b hτc hτb imaginarySelfDual isClosed_imaginarySelfDual)
    (dPlus_mem_allChartRange C g q hm hq τ c b hτc hτb)
end IndexTheory.Index.CompletedDPlus4
