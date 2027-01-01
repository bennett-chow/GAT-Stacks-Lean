import IndexTheory.Index.HermitianSectionH1
import IndexTheory.Index.SpinorGreen4
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Actual chiral H1 Dirac extensions from a uniform smooth estimate

The extension theorems require ONE explicit uniform constant controlling the
original smooth Dirac L2 norm by the SAME actual graph H1 norm for EVERY smooth
section. The geometric producer of that estimate is separate. The pinned dense
extension theorem then gives a unique complex continuous linear operator into
the original opposite-chiral L2 completion, with the stated operator norm bound.

For the actual Levi-Civita and same-cocycle determinant reference connection,
proved smooth Green and closed transpose-test graphs place each agreeing H1
extension in the EXISTING weak graph. Green also holds for both H1 domains with
the ORIGINAL L2 pairings and inclusions. This is not an H1-inner-product adjoint,
and no reverse weak-L2-to-H1 regularity, elliptic estimate or Fredholm theorem
is asserted here.
-/

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option maxHeartbeats 2000000

noncomputable section
namespace IndexTheory.Index.Spin4.H1Extension4
open Bundle IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry
open IndexTheory.Index.HermitianSectionH1
open IndexTheory.Index.Spin4.WeakDirac4
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff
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
        B * ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) :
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
        B * ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖) :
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

variable [BoundarylessManifold I M]
  (hframe : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))


set_option backward.isDefEq.respectTransparency false in
/-- The H1 extension of the ORIGINAL geometric Dirac map lies in the
already constructed transpose-test graph, by actual Green and density. -/
theorem positiveH1Dirac_mem_plusTransposeGraph
    (D : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      NegativeL2Space C g)
    (hD : ∀ s : PositiveSmoothL2 C g,
      D (smoothEmbeddingH1 I g ρ a b ha hb s) =
        negativeSmoothEmbedding C g (positiveTestOperator
          (BundleDiracComposition4.geometricForms g q hq hframe) g q hq
          (BundleDiracComposition4.geometricForms_regularity g q hq hframe) s))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    (inclusion I g ρ a b ha hb u, D u) ∈ plusTransposeGraph
      (BundleDiracComposition4.geometricForms g q hq hframe) g q hq
      (BundleDiracComposition4.geometricForms_regularity g q hq hframe) := by
  let A0 := BundleDiracComposition4.geometricForms g q hq hframe
  let R0 := BundleDiracComposition4.geometricForms_regularity g q hq hframe
  have hclosed : IsClosed {u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb |
      (inclusion I g ρ a b ha hb u, D u) ∈ plusTransposeGraph A0 g q hq R0} :=
    (isClosed_plusTransposeGraph A0 g q hq R0).preimage
      ((inclusion I g ρ a b ha hb).continuous.prodMk D.continuous)
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb) hclosed
  intro s
  change (inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s),
    D (smoothEmbeddingH1 I g ρ a b ha hb s)) ∈ _
  rw [inclusion_smoothEmbedding, hD]
  exact DiracGreen4.smooth_mem_plusTransposeGraph g q hq hframe s


set_option backward.isDefEq.respectTransparency false in
/-- The H1 extension of the ORIGINAL geometric Dirac map lies in the
already constructed transpose-test graph, by actual Green and density. -/
theorem negativeH1Dirac_mem_minusTransposeGraph
    (D : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      PositiveL2Space C g)
    (hD : ∀ s : NegativeSmoothL2 C g,
      D (smoothEmbeddingH1 I g ρ a b ha hb s) =
        positiveSmoothEmbedding C g (negativeTestOperator
          (BundleDiracComposition4.geometricForms g q hq hframe) g q hq
          (BundleDiracComposition4.geometricForms_regularity g q hq hframe) s))
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    (inclusion I g ρ a b ha hb u, D u) ∈ minusTransposeGraph
      (BundleDiracComposition4.geometricForms g q hq hframe) g q hq
      (BundleDiracComposition4.geometricForms_regularity g q hq hframe) := by
  let A0 := BundleDiracComposition4.geometricForms g q hq hframe
  let R0 := BundleDiracComposition4.geometricForms_regularity g q hq hframe
  have hclosed : IsClosed {u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb |
      (inclusion I g ρ a b ha hb u, D u) ∈ minusTransposeGraph A0 g q hq R0} :=
    (isClosed_minusTransposeGraph A0 g q hq R0).preimage
      ((inclusion I g ρ a b ha hb).continuous.prodMk D.continuous)
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb) hclosed
  intro s
  change (inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s),
    D (smoothEmbeddingH1 I g ρ a b ha hb s)) ∈ _
  rw [inclusion_smoothEmbedding, hD]
  exact DiracGreen4.smooth_mem_minusTransposeGraph g q hq hframe s


set_option backward.isDefEq.respectTransparency false in
/-- Green's identity extends to both completed H1 domains using the L2
pairings and the actual inclusions. This is not an H1-inner-product adjoint. -/
theorem h1_green
    (Dp : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      NegativeL2Space C g)
    (Dm : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      PositiveL2Space C g)
    (hDp : ∀ s : PositiveSmoothL2 C g,
      Dp (smoothEmbeddingH1 I g ρ a b ha hb s) =
        negativeSmoothEmbedding C g (positiveTestOperator
          (BundleDiracComposition4.geometricForms g q hq hframe) g q hq
          (BundleDiracComposition4.geometricForms_regularity g q hq hframe) s))
    (hDm : ∀ s : NegativeSmoothL2 C g,
      Dm (smoothEmbeddingH1 I g ρ a b ha hb s) =
        positiveSmoothEmbedding C g (negativeTestOperator
          (BundleDiracComposition4.geometricForms g q hq hframe) g q hq
          (BundleDiracComposition4.geometricForms_regularity g q hq hframe) s))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    inner ℂ (Dp u) (inclusion I g ρ a b ha hb v) =
      inner ℂ (inclusion I g ρ a b ha hb u) (Dm v) := by
  have hmem := positiveH1Dirac_mem_plusTransposeGraph C g q hq ρ a b ha hb hframe Dp hDp u
  have hclosed : IsClosed {v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb |
      inner ℂ (Dp u) (inclusion I g ρ a b ha hb v) =
        inner ℂ (inclusion I g ρ a b ha hb u) (Dm v)} :=
    isClosed_eq (continuous_const.inner (inclusion I g ρ a b ha hb).continuous)
      (continuous_const.inner Dm.continuous)
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb) hclosed
  intro s
  change inner ℂ (Dp u) (inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s)) =
    inner ℂ (inclusion I g ρ a b ha hb u) (Dm (smoothEmbeddingH1 I g ρ a b ha hb s))
  rw [inclusion_smoothEmbedding, hDm]
  have ht := (mem_plusTransposeGraph _ _ _ _ _ _ _).mp hmem s
  have hc := congrArg star ht
  simpa only [← starRingEnd_apply, inner_conj_symm, negativeSmoothEmbedding] using hc.symm

end IndexTheory.Index.Spin4.H1Extension4
