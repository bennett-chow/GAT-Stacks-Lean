import SpinCIndex.evidence.ProPublishedH1HeatConsumer
import SpinCIndex.evidence.ProCorePairingConsumer
import IndexTheory.Index.PairedOperatorFredholm

/-! The genuine analytic index on exactly the H¹ maps used by the actual
heat families. Pro's actual weak-domain and Fredholm producers are consumed;
no characteristic number or smooth eigenspinor theorem is an assumption. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH1IndexConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : NormedAddCommGroup (PositiveSmoothL2 C g) := inferInstance
private local instance : InnerProductSpace ℂ (PositiveSmoothL2 C g) := inferInstance
private local instance : NormedAddCommGroup (NegativeSmoothL2 C g) := inferInstance
private local instance : InnerProductSpace ℂ (NegativeSmoothL2 C g) := inferInstance

private local instance : NormedAddCommGroup (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : InnerProductSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedAddCommGroup (PositiveL2Space C g) := inferInstance
private local instance : InnerProductSpace ℂ (PositiveL2Space C g) := inferInstance
private local instance : NormedAddCommGroup (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : InnerProductSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedAddCommGroup (NegativeL2Space C g) := inferInstance
private local instance : InnerProductSpace ℂ (NegativeL2Space C g) := inferInstance

private local instance : CompleteSpace (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
open IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer
open IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

open IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer
open IndexTheory.SpinCIndex.ProCorePairingConsumer
open WeakDirac4

/-- Green's identity on both actual H¹ domains, with canonical inclusions. -/
theorem actualH1_green :
    ∀ u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      ∀ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      inner ℂ (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u) (inclusion I g ρ a b ha hb v) =
      inner ℂ (inclusion I g ρ a b ha hb u) (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v) := by
  have hp := (actualPositiveCore_embeddings g q hm hq β ρ a b ha hb).2.trans
    (actualNegativeCore_embeddings g q hm hq β ρ a b ha hb).1.symm
  have hn := (actualNegativeCore_embeddings g q hm hq β ρ a b ha hb).2.trans
    (actualPositiveCore_embeddings g q hm hq β ρ a b ha hb).1.symm
  have h := pairing_of_matched_smooth_cores (𝕜 := ℂ)
    (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
    (V := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (W := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (H := PositiveL2Space C g) (F := NegativeL2Space C g)
    (actualPositiveCore g q hm hq β ρ a b ha hb)
    (actualNegativeCore g q hm hq β ρ a b ha hb) hp hn
  exact h

/-- Pro's original maximal-domain theorem gives a harmonic H¹ representative
of every actual cokernel vector, without smooth eigenvector regularity. -/
theorem actualH1_cokernel_harmonic :
    ∀ y : NegativeL2Space C g,
      y ∈ (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb).range.orthogonal →
      ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        inclusion I g ρ a b ha hb v = y ∧ negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v = 0 := by
  intro y hy
  apply (PerturbedH1Domain4.mem_perturbed_negative_graph_iff_H1 g q hm hq β ρ a b ha hb y 0).mp
  apply (mem_minusTransposeGraph _ g q hm _ y 0).mpr
  intro s
  rw [inner_zero_right]
  rw [← positiveH1Dirac_smooth C (perturbedGeometricForms g q hm hq β) g q hm
    (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb s]
  exact hy _ ⟨smoothEmbeddingH1 I g ρ a b ha hb s, rfl⟩

/-- Actual Fredholmness of the very same positive H¹ map used by the Air heat
family, directly from Pro's genuine all-smooth-variation theorem. -/
theorem actualH1_fredholm :
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb).IsFredholm := by
  have h := ReferenceGraphApproximation4.all_smooth_variations_fredholm_same_index
    (C := C) g q hm hq ρ a b ha hb β
  exact h.1

/-- The original target cokernel regularity contract, produced from the
actual harmonic H¹ representative on the same negative space. -/
theorem actualH1_cokernel_regular :
    ∀ y : NegativeL2Space C g,
      y ∈ (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb).range.orthogonal →
      ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        inclusion I g ρ a b ha hb v = y := by
  intro y hy
  have h := actualH1_cokernel_harmonic g q hm hq β ρ a b ha hb y hy
  rcases h with ⟨v, hv, _⟩
  exact ⟨v, hv⟩

/-- The genuine complex index is the difference of the two actual H¹ kernel
dimensions. Its definition remains the independent kernel-minus-cokernel index. -/
theorem actualH1_index_eq_kernel_difference :
    let Dp := positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
    let Dn := negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
    Dp.toLinearMap.index = (Module.finrank ℂ Dp.ker : ℤ) - (Module.finrank ℂ Dn.ker : ℤ) := by
  have h := index_eq_kernel_difference_of_formal_pairing (𝕜 := ℂ)
    (Hplus1 := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (Hminus1 := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (Hplus0 := PositiveL2Space C g) (Hminus0 := NegativeL2Space C g)
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (actualH1_fredholm g q hm hq β ρ a b ha hb)
    (denseRange_inclusion I g ρ a b ha hb) (inclusion_injective I g ρ a b ha hb)
    (actualH1_green g q hm hq β ρ a b ha hb)
    (actualH1_cokernel_regular g q hm hq β ρ a b ha hb)
  exact h

#check @actualH1_cokernel_regular
#print axioms actualH1_cokernel_regular
#check @actualH1_green
#print axioms actualH1_green
#check @actualH1_cokernel_harmonic
#print axioms actualH1_cokernel_harmonic
#check @actualH1_fredholm
#print axioms actualH1_fredholm
#check @actualH1_index_eq_kernel_difference
#print axioms actualH1_index_eq_kernel_difference

end IndexTheory.SpinCIndex.ProPublishedH1IndexConsumer
