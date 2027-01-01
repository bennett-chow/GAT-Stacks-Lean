import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds

/-! # L² jet estimates for smooth tensor homomorphism fields

Compactness bounds the coefficient field and each of its covariant derivatives.
The resulting estimate controls the full finite derivative window of the actual
Hom-field action. Its constant depends on the order and is produced internally.
-/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
private theorem tensorL2Norm_sq_eq_fiberIntegral
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) :
    tensorL2Norm (I := I) (M := M) g r s S.toFun ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hfun : S.toFun = fun x => TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
      (r := r) (s := s) (x := x) (S.toSection x) := rfl
  rw [hfun]
  exact tensorL2Norm_sq_eq_integral_riemannianFiberNormSq (I := I) (M := M) g r s _

private theorem sqrt_finset_sum_sq_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, f i := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  have hsq : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
    have hterm : ∀ i ∈ s, f i ^ 2 ≤ f i * ∑ j ∈ s, f j := by
      intro i hi
      have hle : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum hf hi
      calc f i ^ 2 = f i * f i := sq (f i) ▸ rfl
        _ ≤ f i * ∑ j ∈ s, f j := mul_le_mul_of_nonneg_left hle (hf i hi)
    calc ∑ i ∈ s, f i ^ 2 ≤ ∑ i ∈ s, f i * ∑ j ∈ s, f j := Finset.sum_le_sum hterm
      _ = (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.sum_mul, sq]
  calc Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ Real.sqrt ((∑ i ∈ s, f i) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = ∑ i ∈ s, f i := Real.sqrt_sq hsum_nn

private theorem homField_jet_window_bound
    (g : SmoothRiemannianMetric I M) (r m c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) r m c I) :
    ∃ cc : ℕ → ℝ, (∀ k, 0 ≤ cc k) ∧
      ∀ (W : SmoothCcTensor g r m) (k : ℕ),
        ‖iteratedCovGrad g r c k (homTensorRSFieldApply (I := I) (M := M) g r m c Q W)‖ ≤
          cc k * ∑ i ∈ Finset.range (k + 1), ‖iteratedCovGrad g r m i W‖ := by
  classical
  obtain ⟨cp, hcp_nn, hcp⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound (I := I) (M := M) g r m c Q
  refine ⟨fun k => Real.sqrt (cp k), fun k => Real.sqrt_nonneg _, fun W k => ?_⟩
  set Z : SmoothCcTensor g r (c + k) :=
    iteratedCovGrad g r c k (homTensorRSFieldApply (I := I) (M := M) g r m c Q W) with hZ_def
  have hZsq : ‖Z‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r (c + k) x (Z.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [SmoothCcTensor.norm_def (I := I) (M := M) Z]
    exact tensorL2Norm_sq_eq_fiberIntegral (I := I) (M := M)
      g r (c + k) Z
  have hWi_sq : ∀ i : ℕ,
      ‖iteratedCovGrad g r m i W‖ ^ 2 =
        ∫ x, riemannianFiberNormSq (I := I) (M := M) g r (m + i) x
          ((iteratedCovGrad g r m i W).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i
    rw [SmoothCcTensor.norm_def (I := I) (M := M) (iteratedCovGrad g r m i W)]
    exact tensorL2Norm_sq_eq_fiberIntegral (I := I) (M := M)
      g r (m + i) (iteratedCovGrad g r m i W)
  have hint_rhs : MeasureTheory.Integrable
      (fun x => cp k * ∑ i ∈ Finset.range (k + 1),
        riemannianFiberNormSq (I := I) (M := M) g r (m + i) x
          ((iteratedCovGrad g r m i W).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine MeasureTheory.Integrable.const_mul ?_ (cp k)
    refine MeasureTheory.integrable_finsetSum _ (fun i _ => ?_)
    exact integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g r (m + i)
      (iteratedCovGrad g r m i W)
  have hmono : ‖Z‖ ^ 2 ≤ cp k * ∑ i ∈ Finset.range (k + 1),
      ‖iteratedCovGrad g r m i W‖ ^ 2 := by
    rw [hZsq]
    have hle := MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun x =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g r (c + k) x (Z.toSection x)))
      hint_rhs
      (Filter.Eventually.of_forall (fun x => hcp W k x))
    refine le_trans hle (le_of_eq ?_)
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => (hWi_sq i).symm)
    · intro i _
      exact integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g r (m + i)
        (iteratedCovGrad g r m i W)
  have hZ_nn : 0 ≤ ‖Z‖ := norm_nonneg _
  have hstep : ‖Z‖ ≤ Real.sqrt (cp k * ∑ i ∈ Finset.range (k + 1),
      ‖iteratedCovGrad g r m i W‖ ^ 2) := by
    rw [← Real.sqrt_sq hZ_nn]
    exact Real.sqrt_le_sqrt hmono
  refine le_trans hstep ?_
  rw [Real.sqrt_mul (hcp_nn k)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact sqrt_finset_sum_sq_le_sum (Finset.range (k + 1))
    (fun i => ‖iteratedCovGrad g r m i W‖) (fun i _ => norm_nonneg _)

/-- Smooth bundle homomorphisms act boundedly on every finite covariant L² jet window. -/
theorem exists_homTensorRSFieldApply_jet_bound
    (g : SmoothRiemannianMetric I M) (r b c n : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) r b c I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : SmoothCcTensor g r b,
      (∑ k ∈ Finset.range (n + 1),
        ‖iteratedCovGrad g r c k (homTensorRSFieldApply g r b c Q W)‖) ≤
        C * ∑ k ∈ Finset.range (n + 1), ‖iteratedCovGrad g r b k W‖ := by
  obtain ⟨cc, hcc, hbound⟩ := homField_jet_window_bound g r b c Q
  refine ⟨∑ k ∈ Finset.range (n + 1), cc k,
    Finset.sum_nonneg (fun k _ => hcc k), fun W => ?_⟩
  calc
    (∑ k ∈ Finset.range (n + 1),
        ‖iteratedCovGrad g r c k (homTensorRSFieldApply g r b c Q W)‖) ≤
        ∑ k ∈ Finset.range (n + 1),
          cc k * ∑ i ∈ Finset.range (k + 1), ‖iteratedCovGrad g r b i W‖ :=
      Finset.sum_le_sum (fun k _ => hbound W k)
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        cc k * ∑ i ∈ Finset.range (n + 1), ‖iteratedCovGrad g r b i W‖ := by
      refine Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left ?_ (hcc k))
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by have hk' := Finset.mem_range.mp hk; omega))
        (fun _ _ _ => norm_nonneg _)
    _ = (∑ k ∈ Finset.range (n + 1), cc k) *
        ∑ i ∈ Finset.range (n + 1), ‖iteratedCovGrad g r b i W‖ :=
      (Finset.sum_mul _ _ _).symm

end IndexTheory.Analysis
