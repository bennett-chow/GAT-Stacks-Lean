/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarNormedSpace

/-!
# The displayed maximum intrinsic norm and the finite sum norm

The original maximum over derivative orders and points is equivalent to the
implemented uniform finite sum, with the explicit factor m+1 and actual Cm inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold ChartedSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped ContDiff Topology Manifold
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The supremum of actual intrinsic tensor norms over all points and all
orders through m, equivalent to the displayed finite maximum convention. -/
def finiteCovariantMaximumNorm (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) : ℝ :=
  ⨆ p : Fin (m + 1) × M, tensor0SFiberNorm g p.2 (0 + p.1.val)
    (finiteScalarCovariantTensor g p.1.val f
      (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ p.1.isLt)) p.2)

/-- The actual maximum intrinsic norm is nonnegative, including the empty manifold. -/
theorem finiteCovariantMaximumNorm_nonneg (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) :
    0 ≤ finiteCovariantMaximumNorm g m f hf :=
  Real.iSup_nonneg (fun _ => Real.sqrt_nonneg _)

/-- Exact equivalence of the two original intrinsic finite norm conventions.
There is no extra derivative, and the only factor is the number of orders. -/
theorem finiteCovariantMaximumNorm_equivalence [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) :
    finiteCovariantMaximumNorm g m f hf ≤ finiteCovariantNorm g m f hf ∧
      finiteCovariantNorm g m f hf ≤ (m + 1 : ℕ) * finiteCovariantMaximumNorm g m f hf := by
  classical
  obtain ⟨S, K, hc⟩ := exists_finite_preferred_core_cover (I := I) (M := M)
  obtain ⟨C, _, hb⟩ := exists_finiteCovariantNorm_observation_equivalence g K hc m
  have hp := (hb f hf).2.1
  let F (p : Fin (m + 1) × M) := tensor0SFiberNorm g p.2 (0 + p.1.val)
    (finiteScalarCovariantTensor g p.1.val f
      (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ p.1.isLt)) p.2)
  have hF (p : Fin (m + 1) × M) : F p ≤ finiteCovariantNorm g m f hf := by
    apply le_trans (b := finiteCovariantPointNorm g m f hf p.2) _ (hp p.2)
    change F p ≤ ∑ j : Fin (m + 1), F (j, p.2)
    exact Finset.single_le_sum
      (fun j _ => show 0 ≤ F (j, p.2) from Real.sqrt_nonneg _) (Finset.mem_univ p.1)
  have hbd : BddAbove (range F) := ⟨finiteCovariantNorm g m f hf,
    by rintro _ ⟨p, rfl⟩; exact hF p⟩
  refine ⟨Real.iSup_le hF (finiteCovariantNorm_nonneg g m f hf), ?_⟩
  apply Real.iSup_le _
    (mul_nonneg (Nat.cast_nonneg _) (finiteCovariantMaximumNorm_nonneg g m f hf))
  intro x
  apply (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => le_ciSup hbd (j, x))).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end FiniteCovariantComponents
