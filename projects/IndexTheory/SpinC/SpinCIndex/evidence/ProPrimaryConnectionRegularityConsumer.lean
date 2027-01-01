import SpinCIndex.evidence.ProSuppliedConnectionConsumer

/-! Derive the original frame regularity from a genuinely smooth determinant
covariant derivative and the same Levi--Civita tangent coefficients. This is
a geometric producer, independent of heat kernels, Fredholmness and index. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open VariationWeitzenbock4
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProPrimaryConnectionRegularityConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (A : SpinCConnectionForms4 C)

private instance : ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i, rfl⟩⟩

private theorem determinantComponents_smooth
    (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
    (hs : ∀ i a, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ :
        TangentBundle I M)) (C.baseSet i)) (i : ι) (a : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun x => A.determinantForm i x
        (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i) := by
  have hc := CovariantDerivative.contMDiffOn_connectionForm
    A.determinantCovariantDerivative hA (C.determinantCore.localTriv i)
  have hframe := hc.comp (hs i a) (fun x hx => hx)
  have hv := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.contMDiff.comp_contMDiffOn hframe
  apply hv.congr
  intro x hx
  change A.determinantForm i x _ = A.determinantCovariantDerivative.connectionForm
    (C.determinantCore.localTriv i) x _ 1
  rw [determinantCovariantDerivative_connectionForm A i hx, mul_one]

variable [BoundarylessManifold I M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- Original frame regularity follows from the smooth supplied determinant
covariant operator and its actual Levi--Civita tangent component. -/
theorem frameRegularity_of_smoothDeterminant_and_LC
    (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
    (hLC : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x) :
    SpinCFrameRegularity4 A g q := by
  have R := BundleDiracComposition4.geometricForms_regularity g q hm hq
  refine ⟨R.frame_smooth, ?_, determinantComponents_smooth g q A hA R.frame_smooth⟩
  intro i a
  apply (R.tangent_smooth i a).congr
  intro x hx
  rw [hLC i x hx]

#check @frameRegularity_of_smoothDeterminant_and_LC
#print axioms frameRegularity_of_smoothDeterminant_and_LC
end IndexTheory.SpinCIndex.ProPrimaryConnectionRegularityConsumer
