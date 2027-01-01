import Continuation.SignatureSmoothTensorRepresentation.Frame
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Compact finite families of smooth scalar tests detecting the original ordered tensor energy. -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- A finite cover by native smooth orthonormal tensor frames detects every ordered tensor
in every fiber with coefficient one. Frames from the other charts add nonnegative terms. -/
theorem exists_finite_metric_tensor_frame_bound (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ (s : Finset M)
      (C : s × (Fin k → Fin (Module.finrank ℝ E)) → Tensor0SField ∞ k (I := I) (M := M)),
      ∀ (x : M) (A : Tensor0SSpace k I x),
        inner0S g x k A A ≤ ∑ p, (inner0S g x k A (C p x)) ^ 2 := by
  classical
  choose W hx B hrec horth using exists_local_metric_tensor_frame g k
  have hcover : (univ : Set M) ⊆ ⋃ a, (W a : Set M) := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun a => (W a : Set M))
    (fun a => (W a).isOpen) hcover
  refine ⟨s, fun p => B p.1.val p.2, fun x A => ?_⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨has, hxa⟩ := mem_iUnion.mp ha
  let L := (tensor0SMetricData g x k).flat A
  have h := congrArg (fun T => L T) (hrec a x hxa A)
  change L (∑ i, inner0S g x k A (B a i x) • B a i x) = L A at h
  rw [map_sum] at h
  have hdiag : inner0S g x k A A = ∑ i, (inner0S g x k A (B a i x)) ^ 2 := by
    simpa only [L, map_smul, smul_eq_mul, pow_two, inner0S,
      MetricFiberData.inner] using h.symm
  rw [hdiag, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun p : s => ∑ i, (inner0S g x k A (B p.val i x)) ^ 2)
    (fun p _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ (⟨a, has⟩ : s))

end IndexTheory.Analysis
