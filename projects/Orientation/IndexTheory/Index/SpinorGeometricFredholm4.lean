import IndexTheory.Index.SpinorH1Dirac4
import IndexTheory.Index.SpinorDiracPeetre4
import IndexTheory.Index.SpinorDiracVariationCompact4
import IndexTheory.Index.CompactPerturbationFredholm
import IndexTheory.Index.SpinorWeakGraphCompletion4
import IndexTheory.Index.HermitianSectionRellich
import IndexTheory.Index.PairedOperatorFredholm

/-! Conditional actual Fredholm assembly. The only unproved analytic inputs are
smooth graph approximation of the original opposite reference weak kernel.
The generic helpers retain explicit LOWER estimates, while the final actual
reference and all-smooth-variation endpoints produce those estimates from geometry. Rellich, actual H1 maps, actual Green, and the analytic
kernel/cokernel comparison are consumed as proved producers. No index formula. -/
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option maxHeartbeats 4000000
noncomputable section
namespace IndexTheory.Index.Spin4.GeometricFredholm4
open Bundle DifferentialGeometry Filter Set
open HermitianSectionH1 WeakDirac4 H1Dirac4
open scoped Manifold ContDiff Topology NNReal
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
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The smooth LOWER estimate extends to the actual original H1 domain. -/
theorem positiveH1_lower_bound
    (K : ℝ≥0)
    (hlower : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
        K * (‖positiveTestOperator A g q hm R s‖ + ‖s‖))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    ‖u‖ ≤ K * (‖positiveH1Dirac C A g q hm R ρ a b ha hb u‖ +
      ‖inclusion I g ρ a b ha hb u‖) := by
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (isClosed_le continuous_norm (continuous_const.mul
      ((positiveH1Dirac C A g q hm R ρ a b ha hb).continuous.norm.add
        (inclusion I g ρ a b ha hb).continuous.norm)))
  intro s
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [positiveH1Dirac_smooth, inclusion_smoothEmbedding]
  simpa only [LinearIsometry.norm_map] using hlower s

set_option backward.isDefEq.respectTransparency false in
/-- The smooth LOWER estimate extends to the actual original H1 domain. -/
theorem negativeH1_lower_bound
    (K : ℝ≥0)
    (hlower : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        K * (‖negativeTestOperator A g q hm R s‖ + ‖s‖))
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    ‖u‖ ≤ K * (‖negativeH1Dirac C A g q hm R ρ a b ha hb u‖ +
      ‖inclusion I g ρ a b ha hb u‖) := by
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (isClosed_le continuous_norm (continuous_const.mul
      ((negativeH1Dirac C A g q hm R ρ a b ha hb).continuous.norm.add
        (inclusion I g ρ a b ha hb).continuous.norm)))
  intro s
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [negativeH1Dirac_smooth, inclusion_smoothEmbedding]
  simpa only [LinearIsometry.norm_map] using hlower s

/-- Orthogonality to the actual bounded positive range is exactly a weak
negative zero equation on all original smooth tests. No regularity is inferred. -/
theorem annihilator_mem_minusTransposeGraph
    (y : NegativeL2Space C g)
    (hy : y ∈ (positiveH1Dirac C A g q hm R ρ a b ha hb).rangeᗮ) :
    (y, 0) ∈ minusTransposeGraph A g q hm R := by
  apply (mem_minusTransposeGraph _ _ _ _ _ _ _).mpr
  intro s
  rw [inner_zero_right]
  apply hy
  refine ⟨smoothEmbeddingH1 I g ρ a b ha hb s, ?_⟩
  exact positiveH1Dirac_smooth C A g q hm R ρ a b ha hb s

/-- The explicit smooth graph approximation and lower bound lift an actual
range annihilator into the ORIGINAL opposite H1 carrier. -/
theorem annihilator_has_negativeH1_lift
    (K : ℝ≥0)
    (hlower : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        K * (‖negativeTestOperator A g q hm R s‖ + ‖s‖))
    (happrox : ∀ y : NegativeL2Space C g, (y, 0) ∈ minusTransposeGraph A g q hm R →
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 y) ∧
        Tendsto (fun n => positiveSmoothEmbedding C g
          (negativeTestOperator A g q hm R (s n))) atTop (𝓝 0))
    (y : NegativeL2Space C g)
    (hy : y ∈ (positiveH1Dirac C A g q hm R ρ a b ha hb).rangeᗮ) :
    ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = y := by
  obtain ⟨s,hs,hD⟩ := happrox y (annihilator_mem_minusTransposeGraph C A g q hm R ρ a b ha hb y hy)
  obtain ⟨v,hv,_⟩ := WeakGraphCompletion4.exists_unique_negativeH1_lift C A g q hm R ρ a b ha hb
    (negativeH1Dirac C A g q hm R ρ a b ha hb)
    (negativeH1Dirac_smooth C A g q hm R ρ a b ha hb) K K.property hlower s y 0 hs hD
  exact ⟨v,hv.1⟩

variable [BoundarylessManifold I M]
  (hframe : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
open BundleDiracComposition4 VariationWeitzenbock4

private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

private local instance positiveH1Normed : NormedAddCommGroup (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance positiveH1Inner : InnerProductSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance positiveH1Complete : CompleteSpace (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH1Normed : NormedAddCommGroup (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance negativeH1Inner : InnerProductSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance negativeH1Complete : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

set_option backward.isDefEq.respectTransparency false in
/-- Conditional Fredholmness of the ACTUAL named positive H1 operator for each
fixed smooth determinant connection. The explicit lower estimates and opposite
weak-kernel graph approximation remain genuine analytic obligations. -/
theorem perturbed_positive_isFredholm
    (β : SmoothRealOneForm (I := I) (M := M)) (Kp Km : ℝ≥0)
    (hp : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
        Kp * (‖positiveTestOperator (perturbedGeometricForms g q hm hframe β) g q hm
          (perturbedGeometricForms_regularity g q hm hframe β) s‖ + ‖s‖))
    (hn : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        Km * (‖negativeTestOperator (perturbedGeometricForms g q hm hframe β) g q hm
          (perturbedGeometricForms_regularity g q hm hframe β) s‖ + ‖s‖))
    (happrox : ∀ y : NegativeL2Space C g,
      (y, 0) ∈ minusTransposeGraph (perturbedGeometricForms g q hm hframe β) g q hm
        (perturbedGeometricForms_regularity g q hm hframe β) →
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 y) ∧
        Tendsto (fun n => positiveSmoothEmbedding C g
          (negativeTestOperator (perturbedGeometricForms g q hm hframe β) g q hm
            (perturbedGeometricForms_regularity g q hm hframe β) (s n))) atTop (𝓝 0)) :
    ContinuousLinearMap.IsFredholm
      (positiveH1Dirac C (perturbedGeometricForms g q hm hframe β) g q hm
        (perturbedGeometricForms_regularity g q hm hframe β) ρ a b ha hb) := by
  let Aβ := perturbedGeometricForms g q hm hframe β
  let Rβ := perturbedGeometricForms_regularity g q hm hframe β
  let Dp := positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  let Dm := negativeH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  exact isFredholm_of_formal_pairing_compact_error (𝕜 := ℂ) Dp Dm
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionRellich.isCompactOperator_inclusion I g ρ a b ha hb)
    (HermitianSectionRellich.isCompactOperator_inclusion I g ρ a b ha hb) Kp Km
    (positiveH1_lower_bound C Aβ g q hm Rβ ρ a b ha hb Kp hp)
    (negativeH1_lower_bound C Aβ g q hm Rβ ρ a b ha hb Km hn)
    (denseRange_inclusion I g ρ a b ha hb) (inclusion_injective I g ρ a b ha hb)
    (perturbed_h1_green C g q hm ρ a b ha hb hframe β)
    (annihilator_has_negativeH1_lift C Aβ g q hm Rβ ρ a b ha hb Km hn happrox)

set_option backward.isDefEq.respectTransparency false in
/-- Conditional Fredholmness of the ACTUAL named positive H1 operator for the
actual smooth reference determinant connection. The explicit lower estimates and opposite
weak-kernel graph approximation remain genuine analytic obligations. -/
theorem reference_positive_isFredholm
    (Kp Km : ℝ≥0)
    (hp : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
        Kp * (‖positiveTestOperator (geometricForms g q hm hframe) g q hm
          (geometricForms_regularity g q hm hframe) s‖ + ‖s‖))
    (hn : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        Km * (‖negativeTestOperator (geometricForms g q hm hframe) g q hm
          (geometricForms_regularity g q hm hframe) s‖ + ‖s‖))
    (happrox : ∀ y : NegativeL2Space C g,
      (y, 0) ∈ minusTransposeGraph (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) →
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 y) ∧
        Tendsto (fun n => positiveSmoothEmbedding C g
          (negativeTestOperator (geometricForms g q hm hframe) g q hm
            (geometricForms_regularity g q hm hframe) (s n))) atTop (𝓝 0)) :
    ContinuousLinearMap.IsFredholm
      (positiveH1Dirac C (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) ρ a b ha hb) := by
  let Aβ := geometricForms g q hm hframe
  let Rβ := geometricForms_regularity g q hm hframe
  let Dp := positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  let Dm := negativeH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  exact isFredholm_of_formal_pairing_compact_error (𝕜 := ℂ) Dp Dm
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionRellich.isCompactOperator_inclusion I g ρ a b ha hb)
    (HermitianSectionRellich.isCompactOperator_inclusion I g ρ a b ha hb) Kp Km
    (positiveH1_lower_bound C Aβ g q hm Rβ ρ a b ha hb Kp hp)
    (negativeH1_lower_bound C Aβ g q hm Rβ ρ a b ha hb Km hn)
    (denseRange_inclusion I g ρ a b ha hb) (inclusion_injective I g ρ a b ha hb)
    (reference_h1_green C g q hm ρ a b ha hb hframe)
    (annihilator_has_negativeH1_lift C Aβ g q hm Rβ ρ a b ha hb Km hn happrox)

set_option backward.isDefEq.respectTransparency false in
/-- The independent analytic kernel/cokernel index of the actual Fredholm map
is the difference of the two actual chiral kernel dimensions. This is not the
numerical characteristic-class index formula. -/
theorem reference_positive_index_eq_kernel_difference
    (Kp Km : ℝ≥0)
    (hp : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
        Kp * (‖positiveTestOperator (geometricForms g q hm hframe) g q hm
          (geometricForms_regularity g q hm hframe) s‖ + ‖s‖))
    (hn : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        Km * (‖negativeTestOperator (geometricForms g q hm hframe) g q hm
          (geometricForms_regularity g q hm hframe) s‖ + ‖s‖))
    (happrox : ∀ y : NegativeL2Space C g,
      (y, 0) ∈ minusTransposeGraph (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) →
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 y) ∧
        Tendsto (fun n => positiveSmoothEmbedding C g
          (negativeTestOperator (geometricForms g q hm hframe) g q hm
            (geometricForms_regularity g q hm hframe) (s n))) atTop (𝓝 0)) :
    let Dp := positiveH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb
    let Dm := negativeH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb
    Dp.toLinearMap.index = (Module.finrank ℂ Dp.ker : ℤ) - (Module.finrank ℂ Dm.ker : ℤ) := by
  let A0 := geometricForms g q hm hframe
  let R0 := geometricForms_regularity g q hm hframe
  exact index_eq_kernel_difference_of_formal_pairing
    (positiveH1Dirac C A0 g q hm R0 ρ a b ha hb)
    (negativeH1Dirac C A0 g q hm R0 ρ a b ha hb)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (reference_positive_isFredholm C g q hm ρ a b ha hb hframe Kp Km hp hn happrox)
    (denseRange_inclusion I g ρ a b ha hb) (inclusion_injective I g ρ a b ha hb)
    (reference_h1_green C g q hm ρ a b ha hb hframe)
    (annihilator_has_negativeH1_lift C A0 g q hm R0 ρ a b ha hb Km hn happrox)

set_option backward.isDefEq.respectTransparency false in
/-- The independent analytic kernel/cokernel index of the actual Fredholm map
is the difference of the two actual chiral kernel dimensions. This is not the
numerical characteristic-class index formula. -/
theorem perturbed_positive_index_eq_kernel_difference
    (β : SmoothRealOneForm (I := I) (M := M)) (Kp Km : ℝ≥0)
    (hp : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
        Kp * (‖positiveTestOperator (perturbedGeometricForms g q hm hframe β) g q hm
          (perturbedGeometricForms_regularity g q hm hframe β) s‖ + ‖s‖))
    (hn : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        Km * (‖negativeTestOperator (perturbedGeometricForms g q hm hframe β) g q hm
          (perturbedGeometricForms_regularity g q hm hframe β) s‖ + ‖s‖))
    (happrox : ∀ y : NegativeL2Space C g,
      (y, 0) ∈ minusTransposeGraph (perturbedGeometricForms g q hm hframe β) g q hm
        (perturbedGeometricForms_regularity g q hm hframe β) →
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 y) ∧
        Tendsto (fun n => positiveSmoothEmbedding C g
          (negativeTestOperator (perturbedGeometricForms g q hm hframe β) g q hm
            (perturbedGeometricForms_regularity g q hm hframe β) (s n))) atTop (𝓝 0)) :
    let Dp := positiveH1Dirac C (perturbedGeometricForms g q hm hframe β) g q hm
      (perturbedGeometricForms_regularity g q hm hframe β) ρ a b ha hb
    let Dm := negativeH1Dirac C (perturbedGeometricForms g q hm hframe β) g q hm
      (perturbedGeometricForms_regularity g q hm hframe β) ρ a b ha hb
    Dp.toLinearMap.index = (Module.finrank ℂ Dp.ker : ℤ) - (Module.finrank ℂ Dm.ker : ℤ) := by
  let A0 := perturbedGeometricForms g q hm hframe β
  let R0 := perturbedGeometricForms_regularity g q hm hframe β
  exact index_eq_kernel_difference_of_formal_pairing
    (positiveH1Dirac C A0 g q hm R0 ρ a b ha hb)
    (negativeH1Dirac C A0 g q hm R0 ρ a b ha hb)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (perturbed_positive_isFredholm C g q hm ρ a b ha hb hframe β Kp Km hp hn happrox)
    (denseRange_inclusion I g ρ a b ha hb) (inclusion_injective I g ρ a b ha hb)
    (perturbed_h1_green C g q hm ρ a b ha hb hframe β)
    (annihilator_has_negativeH1_lift C A0 g q hm R0 ρ a b ha hb Km hn happrox)


set_option backward.isDefEq.respectTransparency false in
/-- The actual reference operator is Fredholm and has the actual chiral kernel
index difference if its ORIGINAL opposite weak kernel admits smooth graph
approximation. ALL lower estimates are now produced by the genuine geometry.
The approximation premise is the remaining substantive weak-regularity obligation. -/
theorem reference_fredholm_and_index_of_weak_kernel_approx
    (happrox : ∀ y : NegativeL2Space C g,
      (y, 0) ∈ minusTransposeGraph (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) →
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 y) ∧
        Tendsto (fun n => positiveSmoothEmbedding C g
          (negativeTestOperator (geometricForms g q hm hframe) g q hm
            (geometricForms_regularity g q hm hframe) (s n))) atTop (𝓝 0)) :
    let Dp := positiveH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb
    let Dm := negativeH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb
    ContinuousLinearMap.IsFredholm Dp ∧
      Dp.toLinearMap.index = (Module.finrank ℂ Dp.ker : ℤ) - (Module.finrank ℂ Dm.ker : ℤ) := by
  let A0 := geometricForms g q hm hframe
  let R0 := geometricForms_regularity g q hm hframe
  obtain ⟨K,hp,hn⟩ := DiracPeetre4.exists_reference_H1_Peetre g q hm hframe ρ a b ha hb
  have hp' (s : PositiveSmoothL2 C g) :
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤
        K * (‖positiveTestOperator A0 g q hm R0 s‖ + ‖s‖) := by
    have h := hp (smoothEmbeddingH1 I g ρ a b ha hb s)
    simpa only [positiveH1Dirac_smooth, inclusion_smoothEmbedding, LinearIsometry.norm_map] using h
  have hn' (s : NegativeSmoothL2 C g) :
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤
        K * (‖negativeTestOperator A0 g q hm R0 s‖ + ‖s‖) := by
    have h := hn (smoothEmbeddingH1 I g ρ a b ha hb s)
    simpa only [negativeH1Dirac_smooth, inclusion_smoothEmbedding, LinearIsometry.norm_map] using h
  exact ⟨reference_positive_isFredholm C g q hm ρ a b ha hb hframe K K hp' hn' happrox,
    reference_positive_index_eq_kernel_difference C g q hm ρ a b ha hb hframe K K hp' hn' happrox⟩


set_option backward.isDefEq.respectTransparency false in
/-- For EVERY fixed smooth determinant variation, actual Fredholmness and the
SAME independent analytic index follow from just the reference weak-kernel
approximation. No variation-specific weak regularity or numerical formula is assumed. -/
theorem all_smooth_variations_fredholm_same_index
    (happrox : ∀ y : NegativeL2Space C g,
      (y, 0) ∈ minusTransposeGraph (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) →
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 y) ∧
        Tendsto (fun n => positiveSmoothEmbedding C g
          (negativeTestOperator (geometricForms g q hm hframe) g q hm
            (geometricForms_regularity g q hm hframe) (s n))) atTop (𝓝 0)) :
    ∀ β : SmoothRealOneForm (I := I) (M := M),
    let D0 := positiveH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb
    let Dβ := positiveH1Dirac C (perturbedGeometricForms g q hm hframe β) g q hm
      (perturbedGeometricForms_regularity g q hm hframe β) ρ a b ha hb
    ContinuousLinearMap.IsFredholm Dβ ∧ Dβ.toLinearMap.index = D0.toLinearMap.index := by
  have h0 := (reference_fredholm_and_index_of_weak_kernel_approx C g q hm ρ a b ha hb hframe happrox).1
  intro β
  let D0 := positiveH1Dirac C (geometricForms g q hm hframe) g q hm
    (geometricForms_regularity g q hm hframe) ρ a b ha hb
  let Dβ := positiveH1Dirac C (perturbedGeometricForms g q hm hframe β) g q hm
    (perturbedGeometricForms_regularity g q hm hframe β) ρ a b ha hb
  have hc : IsCompactOperator (Dβ - D0) :=
    VariationCompact4.isCompactOperator_positiveH1Dirac_difference g q hm hframe β ρ a b ha hb
  have hs : D0 + (Dβ - D0) = Dβ := by abel
  have hf := isFredholm_add_compact D0 (Dβ - D0) h0 hc
  have hi := index_add_compact D0 (Dβ - D0) h0 hc
  rw [hs] at hf hi
  exact ⟨hf,hi⟩

end IndexTheory.Index.Spin4.GeometricFredholm4
