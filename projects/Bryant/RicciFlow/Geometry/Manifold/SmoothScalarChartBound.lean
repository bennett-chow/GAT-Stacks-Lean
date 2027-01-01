/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothScalarDerivativeComparison
import RicciFlow.Geometry.Manifold.SmoothScalarCovariantSeminorms
import RicciFlow.Geometry.Manifold.SmoothMapChartComparison

/-!
# Compact chart seminorms controlled by intrinsic covariant seminorms

Every compatible chart restriction is controlled at the same derivative order,
with a positive constant chosen before the smooth scalar function.
-/

noncomputable section
open Set Topology TopologicalSpace ChartedSpace IsManifold
open DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace SmoothMapTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

private theorem canonical_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (p : M) (j m : ℕ) (hjm : j ≤ m) (K : Compacts (chartAt E p).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      chartSeminorm ⟨chartAt E p, chart_mem_maximalAtlas p⟩ j K f ≤
        C * covariantSeminorm g m f := by
  let A : Set E := Subtype.val '' (K : Set (chartAt E p).target)
  have hA : IsCompact A := K.isCompact.image continuous_subtype_val
  have htarget : (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
    simp
  have hsymm : ⇑(extChartAt 𝓘(ℝ, E) p).symm = (chartAt E p).symm := by
    simp
  have hAs : A ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [htarget]
    rintro y ⟨z, hz, rfl⟩
    exact z.prop
  obtain ⟨C, hC, hbound⟩ :=
    SmoothScalarCovariantDerivatives.exists_covariant_chart_derivative_bounds g p hA hAs j
  refine ⟨C * (j + 1), mul_pos hC (by positivity), fun f => ?_⟩
  rw [chartSeminorm_apply]
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hC.le (by positivity))
    (apply_nonneg _ _))).mpr
  intro y
  have hy : (y.val.val : E) ∈ A := ⟨y.val, y.prop, rfl⟩
  have h := (hbound f y.val.val hy).2
  simp only [hsymm, htarget] at h
  change ‖iteratedFDerivWithin ℝ j (fun z => f ((chartAt E p).symm z))
    (chartAt E p).target y.val.val‖ ≤ _
  calc
    _ ≤ C * ∑ k ∈ Finset.range (j + 1),
        covariantPointSeminorm g k ((chartAt E p).symm y.val.val) f := h
    _ ≤ C * ∑ k ∈ Finset.range (j + 1), covariantSeminorm g m f := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Finset.sum_le_sum
      intro k hk
      exact covariantPointSeminorm_le_covariantSeminorm g
        (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hjm) _ f
    _ = (C * (j + 1)) * covariantSeminorm g m f := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- Every compact compatible-chart derivative seminorm is controlled by the intrinsic
covariant seminorm through the same order, uniformly over all smooth functions. -/
theorem exists_chartSeminorm_le_covariantSeminorm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : Chart E M) (m : ℕ) (K : Compacts a.val.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      chartSeminorm a m K f ≤ C * covariantSeminorm g m f := by
  classical
  obtain ⟨t, K', C, hC, hbound⟩ := exists_chartSeminorm_le_sum_canonical a m K
  have hex (p : M) (j : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      j ≤ m → chartSeminorm ⟨chartAt E p, chart_mem_maximalAtlas p⟩ j (K' p) f ≤
        D * covariantSeminorm g m f := by
    by_cases hj : j ≤ m
    · obtain ⟨D, hD, h⟩ := canonical_bound g p j m hj (K' p)
      exact ⟨D, hD, fun f _ => h f⟩
    · exact ⟨1, zero_lt_one, fun _ h => (hj h).elim⟩
  choose D hD hd using hex
  let B : ℝ := 1 + ∑ p ∈ t, ∑ j ∈ Finset.range (m + 1), D p j
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => (hD p j).le)
  refine ⟨C * B, mul_pos hC hB, fun f => ?_⟩
  calc
    chartSeminorm a m K f ≤ C *
        ∑ p ∈ t, ∑ j ∈ Finset.range (m + 1),
          chartSeminorm ⟨chartAt E p, chart_mem_maximalAtlas p⟩ j (K' p) f := hbound f
    _ ≤ C * ∑ p ∈ t, ∑ j ∈ Finset.range (m + 1),
        D p j * covariantSeminorm g m f := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j hj =>
        hd p j f (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = C * ((∑ p ∈ t, ∑ j ∈ Finset.range (m + 1), D p j) *
        covariantSeminorm g m f) := by simp only [Finset.sum_mul]
    _ ≤ C * (B * covariantSeminorm g m f) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
      dsimp [B]
      linarith
    _ = (C * B) * covariantSeminorm g m f := by ring

end SmoothMapTopology
