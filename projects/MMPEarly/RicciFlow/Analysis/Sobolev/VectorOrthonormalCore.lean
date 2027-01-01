/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorCountableCore
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Compact smooth orthonormal vector cores

Normalized Gram–Schmidt vectors have actual compact smooth representatives,
formed by finite linear combinations of the original generators. Removing the
zero normalized vectors gives a Hilbert basis when the original generators are
dense. The finite projections use exactly the original completed trial spans.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter InnerProductSpace
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical compact tangent representation followed by native L² completion. -/
def compactVectorToL2 (g : SmoothRiemannianMetric I M) :
    compactlySupportedSmoothTangentSections I M →ₗ[ℝ] TensorL2 1 0 g :=
  (SmoothCcTensor.toL2 (g := g)).toLinearMap.comp (compactTangentTensorEquiv g).toLinearMap

/-- Reconstructing an actual compact tensor preserves its completed class. -/
@[simp] theorem compactVectorToL2_reconstruct (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 0) :
    compactVectorToL2 g ((compactTangentTensorEquiv g).symm S) =
      (S : TensorL2 1 0 g) := by
  change ((compactTangentTensorEquiv g ((compactTangentTensorEquiv g).symm S)) :
    TensorL2 1 0 g) = _
  rw [LinearEquiv.apply_symm_apply]

/-- The completed compact vector pairing is its actual physical mass integral. -/
theorem inner_compactVectorToL2 (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections I M) :
    ⟪compactVectorToL2 g U, compactVectorToL2 g V⟫_ℝ =
      ∫ x, g.inner x (U.val x) (V.val x) ∂riemannianVolumeMeasure I M g :=
  inner_vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V

private lemma range_fin_eq_image_Iio {F : Type*} (f : ℕ → F) (n : ℕ) :
    Set.range (fun i : Fin n => f i) = f '' Set.Iio n := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

private lemma span_normalized_prefix {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : ℕ → F) (n : ℕ) :
    Submodule.span ℝ (Set.range (fun i : Fin n => gramSchmidtNormed ℝ f i)) =
      Submodule.span ℝ (Set.range (fun i : Fin n => f i)) := by
  rw [range_fin_eq_image_Iio, range_fin_eq_image_Iio,
    span_gramSchmidtNormed, span_gramSchmidt_Iio]

private theorem exists_normalized_coefficients (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) :
    ∃ c : Fin (n + 1) → ℝ,
      ∑ i, c i • (s i : TensorL2 1 0 g) =
        gramSchmidtNormed ℝ (fun i => (s i : TensorL2 1 0 g)) n := by
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  rw [← span_normalized_prefix (fun i => (s i : TensorL2 1 0 g)) (n + 1)]
  exact Submodule.subset_span ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩

/-- An actual compact smooth representative of each normalized vector, obtained
using only the first `n + 1` original compact tangent generators. -/
def vectorGramSchmidtField (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) :
    compactlySupportedSmoothTangentSections I M :=
  ∑ i : Fin (n + 1), (exists_normalized_coefficients g s n).choose i •
    (compactTangentTensorEquiv g).symm (s i)

/-- The chosen representative is literally a finite compact-field combination. -/
theorem vectorGramSchmidtField_eq_sum (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) :
    ∃ c : Fin (n + 1) → ℝ,
      vectorGramSchmidtField g s n =
        ∑ i, c i • (compactTangentTensorEquiv g).symm (s i) :=
  ⟨_, rfl⟩

/-- Completion of the compact representative is the pinned normalized Gram–Schmidt vector. -/
@[simp] theorem compactVectorToL2_vectorGramSchmidtField (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) :
    compactVectorToL2 g (vectorGramSchmidtField g s n) =
      gramSchmidtNormed ℝ (fun i => (s i : TensorL2 1 0 g)) n := by
  simp only [vectorGramSchmidtField, map_sum, map_smul, compactVectorToL2_reconstruct]
  exact (exists_normalized_coefficients g s n).choose_spec

/-- Every normalized prefix spans exactly the original native finite trial,
including zero, repeated and dependent generators. -/
theorem span_vectorGramSchmidtField (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) :
    Submodule.span ℝ (Set.range (fun i : Fin n =>
      compactVectorToL2 g (vectorGramSchmidtField g s i))) = vectorCountableSpan g s n := by
  simp only [compactVectorToL2_vectorGramSchmidtField, vectorCountableSpan]
  exact span_normalized_prefix _ n

/-- The physical cross-pairings of the compact representatives are integrable. -/
theorem integrable_vectorGramSchmidtField (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n m : ℕ) :
    Integrable (fun x => g.inner x ((vectorGramSchmidtField g s n).val x)
      ((vectorGramSchmidtField g s m).val x)) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support _ _

/-- Exactly the nonzero normalized indices, possibly empty, finite or infinite. -/
abbrev vectorGramSchmidtIndex (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) :=
  {n : ℕ // gramSchmidtNormed ℝ (fun i => (s i : TensorL2 1 0 g)) n ≠ 0}

private lemma span_nonzero_normalized {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : ℕ → F) :
    Submodule.span ℝ (Set.range (fun i : {n : ℕ // gramSchmidtNormed ℝ f n ≠ 0} =>
      gramSchmidtNormed ℝ f i.val)) = Submodule.span ℝ (Set.range f) := by
  have he : Submodule.span ℝ (Set.range (fun i : {n : ℕ // gramSchmidtNormed ℝ f n ≠ 0} =>
      gramSchmidtNormed ℝ f i.val)) =
      Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ f)) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro z ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    · apply Submodule.span_le.mpr
      rintro z ⟨i, rfl⟩
      by_cases hi : gramSchmidtNormed ℝ f i = 0
      · rw [hi]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  rw [he, span_gramSchmidtNormed_range, span_gramSchmidt]

/-- The genuine native Hilbert basis on the actual nonzero normalized indices. -/
def vectorGramSchmidtBasis (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0)
    (hs : DenseRange (fun n => (s n : TensorL2 1 0 g))) :
    HilbertBasis (vectorGramSchmidtIndex g s) ℝ (TensorL2 1 0 g) :=
  HilbertBasis.mk (gramSchmidtNormed_orthonormal' (fun n => (s n : TensorL2 1 0 g))) (by
    erw [span_nonzero_normalized (fun n => (s n : TensorL2 1 0 g))]
    have hd : Dense (Submodule.span ℝ (Set.range (fun n => (s n : TensorL2 1 0 g))) :
        Set (TensorL2 1 0 g)) := hs.mono Submodule.subset_span
    exact (Submodule.dense_iff_topologicalClosure_eq_top.mp hd).ge)

/-- Every basis vector is literally the completed compact smooth representative. -/
@[simp] theorem vectorGramSchmidtBasis_apply (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0)
    (hs : DenseRange (fun n => (s n : TensorL2 1 0 g)))
    (i : vectorGramSchmidtIndex g s) :
    vectorGramSchmidtBasis g s hs i = compactVectorToL2 g (vectorGramSchmidtField g s i.val) := by
  simpa only [vectorGramSchmidtBasis, HilbertBasis.coe_mk] using
    (compactVectorToL2_vectorGramSchmidtField g s i.val).symm

open scoped Classical in
/-- Orthonormality is the physical integral against the actual Riemannian volume. -/
theorem integral_vectorGramSchmidtField (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0)
    (hs : DenseRange (fun n => (s n : TensorL2 1 0 g)))
    (i j : vectorGramSchmidtIndex g s) :
    (∫ x, g.inner x ((vectorGramSchmidtField g s i.val).val x)
      ((vectorGramSchmidtField g s j.val).val x) ∂riemannianVolumeMeasure I M g) =
      if i = j then 1 else 0 := by
  rw [← inner_compactVectorToL2, ← vectorGramSchmidtBasis_apply g s hs i,
    ← vectorGramSchmidtBasis_apply g s hs j]
  exact (orthonormal_iff_ite.mp (vectorGramSchmidtBasis g s hs).orthonormal) i j

/-- Native Hilbert coefficients pair against the actual compact representatives. -/
theorem vectorGramSchmidtBasis_repr (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0)
    (hs : DenseRange (fun n => (s n : TensorL2 1 0 g)))
    (u : TensorL2 1 0 g) (i : vectorGramSchmidtIndex g s) :
    (vectorGramSchmidtBasis g s hs).repr u i =
      ⟪compactVectorToL2 g (vectorGramSchmidtField g s i.val), u⟫_ℝ := by
  rw [HilbertBasis.repr_apply_apply, vectorGramSchmidtBasis_apply]

/-- Parseval holds for every completed input, with an actual summable coefficient series. -/
theorem hasSum_vectorGramSchmidt_coeff_sq (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0)
    (hs : DenseRange (fun n => (s n : TensorL2 1 0 g))) (u : TensorL2 1 0 g) :
    HasSum (fun i => ((vectorGramSchmidtBasis g s hs).repr u i) ^ 2) (‖u‖ ^ 2) := by
  convert (vectorGramSchmidtBasis g s hs).hasSum_inner_mul_inner u u using 1
  · ext i
    rw [HilbertBasis.repr_apply_apply, real_inner_comm u, pow_two]
  · exact (real_inner_self_eq_norm_sq u).symm

/-- The whole Hilbert series reconstructs every completed vector from compact smooth vectors. -/
theorem hasSum_vectorGramSchmidt_repr (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0)
    (hs : DenseRange (fun n => (s n : TensorL2 1 0 g))) (u : TensorL2 1 0 g) :
    HasSum (fun i => (vectorGramSchmidtBasis g s hs).repr u i •
      compactVectorToL2 g (vectorGramSchmidtField g s i.val)) u := by
  simpa only [vectorGramSchmidtBasis_apply] using (vectorGramSchmidtBasis g s hs).hasSum_repr u

/-- Geometry supplies dense compact generators and their compactly represented Hilbert basis. -/
theorem exists_vectorGramSchmidtHilbertBasis (g : SmoothRiemannianMetric I M) :
    ∃ s : ℕ → SmoothCcTensor g 1 0,
      DenseRange (fun n => (s n : TensorL2 1 0 g)) ∧
      ∃ b : HilbertBasis (vectorGramSchmidtIndex g s) ℝ (TensorL2 1 0 g),
        ∀ i, b i = compactVectorToL2 g (vectorGramSchmidtField g s i.val) := by
  obtain ⟨s, hs⟩ := exists_dense_smoothCcTensor_vector g
  exact ⟨s, hs, vectorGramSchmidtBasis g s hs, vectorGramSchmidtBasis_apply g s hs⟩

/-- The canonical projection onto the original finite trial is the sum of its
normalized Gram–Schmidt terms; zero terms are retained harmlessly. -/
theorem vectorCountableSpan_projection_eq_sum (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) (u : TensorL2 1 0 g) :
    (vectorCountableSpan g s n).starProjection u =
      ∑ i : Fin n, ⟪compactVectorToL2 g (vectorGramSchmidtField g s i), u⟫_ℝ •
        compactVectorToL2 g (vectorGramSchmidtField g s i) := by
  classical
  simp only [compactVectorToL2_vectorGramSchmidtField]
  let f : ℕ → TensorL2 1 0 g := fun i => (s i : TensorL2 1 0 g)
  let q := gramSchmidtNormed ℝ f
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin n => q i)) =
      vectorCountableSpan g s n := span_normalized_prefix f n
  apply (vectorCountableSpan g s n).eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hspan]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro v hv
    rw [← hspan] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro z ⟨j, rfl⟩
      by_cases hj : q j = 0
      · simp only [hj, inner_zero_right]
      · have hsum : (∑ i : Fin n, ⟪q i, u⟫_ℝ * ⟪q i, q j⟫_ℝ) = ⟪u, q j⟫_ℝ := by
          rw [Finset.sum_eq_single j]
          · rw [real_inner_self_eq_norm_sq, gramSchmidtNormed_unit_length' hj]
            simp only [one_pow, mul_one, real_inner_comm (q j)]
          · intro i _ hij
            have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
            have ho : ⟪q i, q j⟫_ℝ = 0 := by
              simp [q, gramSchmidtNormed, inner_smul_left, inner_smul_right,
                gramSchmidt_orthogonal ℝ f hval]
            rw [ho, mul_zero]
          · simp
        change ⟪u - ∑ i : Fin n, ⟪q i, u⟫_ℝ • q i, q j⟫_ℝ = 0
        rw [inner_sub_left, sum_inner]
        simp only [real_inner_smul_left, hsum, sub_self]
    · simp only [inner_zero_right]
    · intro v w _ _ hv hw
      rw [inner_add_right, hv, hw, add_zero]
    · intro a v _ hv
      rw [inner_smul_right, hv, mul_zero]

/-- Canonical original-prefix projections converge strongly for dense compact generators. -/
theorem tendsto_vectorCountableSpan_projection (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0)
    (hs : DenseRange (fun n => (s n : TensorL2 1 0 g))) (u : TensorL2 1 0 g) :
    Tendsto (fun n => (vectorCountableSpan g s n).starProjection u) atTop (𝓝 u) := by
  apply Submodule.starProjection_tendsto_self _ (vectorCountableSpan_mono g s) u
  have hd : Dense (((⨆ n, vectorCountableSpan g s n) :
      Submodule ℝ (TensorL2 1 0 g)) : Set (TensorL2 1 0 g)) := by
    apply hs.mono
    rintro z ⟨i, rfl⟩
    exact (le_iSup (vectorCountableSpan g s) (i + 1))
      (Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩)
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mp hd).ge

/-- The original native vector trial maps realize these same canonical projections. -/
theorem exists_vectorGramSchmidt_trials (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) :
    ∃ (J : ∀ n, vectorCountableSpan g s n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)),
      (∀ n, Function.Injective (J n)) ∧
      (∀ n (v : vectorCountableSpan g s n),
        vectorCoreToL2 g (J n) (hJ n) v = v.val) ∧
      ∀ n, vectorL2Projection g (J n) (hJ n) = (vectorCountableSpan g s n).starProjection := by
  obtain ⟨J, hJ, hJi, hcomm⟩ := exists_vectorCore_on_spans g s
  refine ⟨J, hJ, hJi, hcomm, ?_⟩
  intro n
  have hr : (vectorCoreToL2 g (J n) (hJ n)).range = vectorCountableSpan g s n := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      change vectorCoreToL2 g (J n) (hJ n) v ∈ vectorCountableSpan g s n
      rw [hcomm]
      exact v.property
    · intro hz
      exact ⟨⟨z, hz⟩, hcomm n ⟨z, hz⟩⟩
  unfold vectorL2Projection
  congr 1

end DifferentialGeometry.Integral.L2
end
