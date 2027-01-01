import Continuation.SpinCCompatibility.Donor.NativeSmoothTestOperators
import Continuation.SpinCCompatibility.Donor.HermitianSectionH1
import Mathlib.Analysis.Normed.Operator.Extend

/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/

noncomputable section
namespace IndexTheory.Index.Spin4.H1Extension4
open Bundle IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry
open IndexTheory.Index.HermitianSectionH1
open IndexTheory.Index.Spin4.WeakDirac4
open scoped Manifold ContDiff
open scoped IndexTheory.Index.ComplexSmoothSections

/-- The pinned extension theorem, with its uniform bound made explicit and
with uniqueness at the level of the actual continuous linear operator. -/
private theorem exists_unique_extension {S H W : Type*}
    [AddCommGroup S] [Module ℂ S] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (f : S →ₗ[ℂ] W) (e : S →ₗ[ℂ] H) (he : DenseRange e)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ s, ‖f s‖ ≤ B * ‖e s‖) :
    ∃! D : H →L[ℂ] W, (∀ s, D (e s) = f s) ∧ ‖D‖ ≤ B := by
  refine ⟨f.extendOfNorm e, ⟨?_, ?_⟩, ?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq he ⟨B, hb⟩ s
  · exact LinearMap.opNorm_extendOfNorm_le he hB hb
  · intro D hD
    exact (LinearMap.extendOfNorm_unique he B hb D (by ext s; exact hD.1 s)).symm

-- Cache the actual inherited subspace structures before elaborating the nested products.
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Conditional on ONE uniform bound for ALL original smooth sections,
there is a unique bounded complex-linear positive H1 Dirac extension into
the SAME original opposite-chirality L2 completion. -/
theorem exists_unique_positiveH1Dirac
    (B : ℝ) (hB : 0 ≤ B)
    (hbnd : ∀ s : PositiveSmoothL2 C g,
      ‖positiveTestOperator A g q hq R s‖ ≤
        B * ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb s‖) :
    ∃! D : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        NegativeL2Space C g,
      (∀ s : PositiveSmoothL2 C g,
        D (smoothEmbeddingH1 I g ρ a b ha hb s) =
          negativeSmoothEmbedding C g (positiveTestOperator A g q hq R s)) ∧ ‖D‖ ≤ B := by
  let f : PositiveSmoothL2 C g →ₗ[ℂ] NegativeL2Space C g :=
    (negativeSmoothEmbedding C g).toLinearMap.comp (positiveTestOperator A g q hq R)
  let e := smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hbound (s : PositiveSmoothL2 C g) : ‖f s‖ ≤ B * ‖e s‖ := by
    simpa only [f, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometry.norm_map] using hbnd s
  simpa only [f, e, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap] using
    exists_unique_extension f e (denseRange_smoothEmbeddingH1 I g ρ a b ha hb) B hB hbound


/-- Conditional on ONE uniform bound for ALL original smooth sections,
there is a unique bounded complex-linear negative H1 Dirac extension into
the SAME original opposite-chirality L2 completion. -/
theorem exists_unique_negativeH1Dirac
    (B : ℝ) (hB : 0 ≤ B)
    (hbnd : ∀ s : NegativeSmoothL2 C g,
      ‖negativeTestOperator A g q hq R s‖ ≤
        B * ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb s‖) :
    ∃! D : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        PositiveL2Space C g,
      (∀ s : NegativeSmoothL2 C g,
        D (smoothEmbeddingH1 I g ρ a b ha hb s) =
          positiveSmoothEmbedding C g (negativeTestOperator A g q hq R s)) ∧ ‖D‖ ≤ B := by
  let f : NegativeSmoothL2 C g →ₗ[ℂ] PositiveL2Space C g :=
    (positiveSmoothEmbedding C g).toLinearMap.comp (negativeTestOperator A g q hq R)
  let e := smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hbound (s : NegativeSmoothL2 C g) : ‖f s‖ ≤ B * ‖e s‖ := by
    simpa only [f, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometry.norm_map] using hbnd s
  simpa only [f, e, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap] using
    exists_unique_extension f e (denseRange_smoothEmbeddingH1 I g ρ a b ha hb) B hB hbound

end IndexTheory.Index.Spin4.H1Extension4
