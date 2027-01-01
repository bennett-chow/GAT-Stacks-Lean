/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Topology.Sets.Compacts

/-!
# Compact intrinsic seminorms of smooth covariant two-tensors

The varying field is the existing smooth tensor field, with no symmetry or
positivity restriction. Covariant differentiation uses `iterCov`, and the
pointwise norm is the intrinsic Hilbert-Schmidt norm `tensor0SFiberNorm`.
Compactness bounds every real supremum, including the empty compact set.
-/

noncomputable section
open Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

namespace SmoothTensorTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- The actual iterated covariant derivative of a smooth two-tensor is linear. -/
def covariantDerivativeLM (R : SmoothRiemannianMetric I M) (j : ℕ) :
    Tensor0SField (I := I) (M := M) ∞ 2 →ₗ[ℝ]
      Tensor0SField (I := I) (M := M) ∞ (2 + j) where
  toFun A := iterCov R 2 A j
  map_add' A B := iterCov_add R 2 A B j
  map_smul' a A := by
    rw [DifferentialGeometry.Geometry.Tensor.iterCov_smul]
    rfl

/-- Evaluation of the derivative map is the pinned covariant iteration. -/
@[simp]
theorem covariantDerivativeLM_apply (R : SmoothRiemannianMetric I M) (j : ℕ)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    covariantDerivativeLM R j A = iterCov R 2 A j := rfl

/-- Intrinsic norm of a covariant derivative at a specified point. -/
def covariantPointSeminorm (R : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    Seminorm ℝ (Tensor0SField (I := I) (M := M) ∞ 2) :=
  Seminorm.of (fun A => tensor0SFiberNorm R x (2 + j) (covariantDerivativeLM R j A x))
    (fun A B => by
      rw [map_add]
      exact sqrt_normSq0S_add_le R x (2 + j) _ _)
    (fun a A => by
      rw [map_smul]
      exact sqrt_normSq0S_smul R x (2 + j) a _)

/-- The point seminorm uses the actual field and intrinsic norm. -/
theorem covariantPointSeminorm_apply (R : SmoothRiemannianMetric I M) (j : ℕ)
    (x : M) (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    covariantPointSeminorm R j x A = tensor0SFiberNorm R x (2 + j) (iterCov R 2 A j x) :=
  rfl

/-- A fixed tensor's intrinsic derivative norm varies continuously over the base. -/
theorem continuous_covariantPointSeminorm (R : SmoothRiemannianMetric I M) (j : ℕ)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    Continuous (fun x => covariantPointSeminorm R j x A) :=
  Real.continuous_sqrt.comp (normSq0S_cont R (covariantDerivativeLM R j A))

/-- At order zero, the point seminorm is the norm of the original tensor. -/
@[simp]
theorem covariantPointSeminorm_zero (R : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    covariantPointSeminorm R 0 x A = tensor0SFiberNorm R x 2 (A x) := rfl

private theorem bddAbove_pointSeminorm (R : SmoothRiemannianMetric I M)
    (K : Compacts M) (j : ℕ) :
    BddAbove (range (fun x : K => covariantPointSeminorm R j x)) := by
  apply Seminorm.bddAbove_range_iff.mpr
  intro A
  exact (isCompact_range ((continuous_covariantPointSeminorm R j A).comp
    continuous_subtype_val)).bddAbove

/-- Uniform intrinsic seminorm for one derivative order on an actual compact set. -/
def covariantOrderSeminorm (R : SmoothRiemannianMetric I M) (K : Compacts M) (j : ℕ) :
    Seminorm ℝ (Tensor0SField (I := I) (M := M) ∞ 2) :=
  Seminorm.of (fun A => ⨆ x : K, covariantPointSeminorm R j x A)
    (fun A B => by
      simp only [← Seminorm.iSup_apply (bddAbove_pointSeminorm R K j)]
      exact map_add_le_add _ A B)
    (fun a A => by
      simp only [← Seminorm.iSup_apply (bddAbove_pointSeminorm R K j)]
      exact map_smul_eq_mul _ a A)

/-- The compact fixed-order seminorm is the real supremum of pointwise norms. -/
theorem covariantOrderSeminorm_apply (R : SmoothRiemannianMetric I M)
    (K : Compacts M) (j : ℕ) (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    covariantOrderSeminorm R K j A = ⨆ x : K, covariantPointSeminorm R j x A := rfl

/-- Every point of the compact set is controlled by its uniform order seminorm. -/
theorem covariantPointSeminorm_le (R : SmoothRiemannianMetric I M)
    (K : Compacts M) (j : ℕ) {x : M} (hx : x ∈ K) :
    covariantPointSeminorm R j x ≤ covariantOrderSeminorm R K j :=
  fun A => le_ciSup (Seminorm.bddAbove_range_iff.mp (bddAbove_pointSeminorm R K j) A)
    (⟨x, hx⟩ : K)

/-- A nonnegative pointwise bound controls the compact fixed-order seminorm. -/
theorem covariantOrderSeminorm_le (R : SmoothRiemannianMetric I M)
    (K : Compacts M) (j : ℕ) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ K, covariantPointSeminorm R j x A ≤ C) :
    covariantOrderSeminorm R K j A ≤ C :=
  Real.iSup_le (fun x => h x x.property) hC

/-- Finite-order intrinsic seminorm on an actual compact restriction. -/
def covariantSeminorm (R : SmoothRiemannianMetric I M) (K : Compacts M) (m : ℕ) :
    Seminorm ℝ (Tensor0SField (I := I) (M := M) ∞ 2) :=
  (Finset.range (m + 1)).sup (covariantOrderSeminorm R K)

/-- Every order through `m` is controlled by the finite-order seminorm. -/
theorem covariantOrderSeminorm_le_covariantSeminorm (R : SmoothRiemannianMetric I M)
    (K : Compacts M) {j m : ℕ} (hjm : j ≤ m) :
    covariantOrderSeminorm R K j ≤ covariantSeminorm R K m :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjm))

/-- A common nonnegative bound on all derivatives bounds the finite-order seminorm. -/
theorem covariantSeminorm_le (R : SmoothRiemannianMetric I M) (K : Compacts M)
    (m : ℕ) (A : Tensor0SField (I := I) (M := M) ∞ 2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ≤ m, ∀ x ∈ K, covariantPointSeminorm R j x A ≤ C) :
    covariantSeminorm R K m A ≤ C :=
  Seminorm.finset_sup_apply_le hC fun j hj =>
    covariantOrderSeminorm_le R K j A hC (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Each pointwise derivative norm through the specified order is controlled. -/
theorem covariantPointSeminorm_le_covariantSeminorm (R : SmoothRiemannianMetric I M)
    (K : Compacts M) {j m : ℕ} (hjm : j ≤ m) {x : M} (hx : x ∈ K) :
    covariantPointSeminorm R j x ≤ covariantSeminorm R K m :=
  (covariantPointSeminorm_le R K j hx).trans
    (covariantOrderSeminorm_le_covariantSeminorm R K hjm)

/-- Enlarging the compact set or the derivative order enlarges the seminorm. -/
theorem covariantSeminorm_mono (R : SmoothRiemannianMetric I M)
    {K L : Compacts M} (hKL : K ≤ L) {m n : ℕ} (hmn : m ≤ n) :
    covariantSeminorm R K m ≤ covariantSeminorm R L n := by
  intro A
  apply covariantSeminorm_le R K m A (apply_nonneg _ _)
  intro j hj x hx
  exact covariantPointSeminorm_le_covariantSeminorm R L (hj.trans hmn) (hKL hx) A

/-- The empty compact set gives the zero seminorm, at every derivative order. -/
@[simp]
theorem covariantSeminorm_empty (R : SmoothRiemannianMetric I M) (m : ℕ) :
    covariantSeminorm R ⊥ m = 0 := by
  apply le_antisymm
  · intro A
    exact covariantSeminorm_le R ⊥ m A (le_refl 0) (fun _ _ _ hx => False.elim hx)
  · exact bot_le

/-- On an empty manifold every compact covariant seminorm vanishes. -/
theorem covariantSeminorm_eq_zero_of_isEmpty [IsEmpty M]
    (R : SmoothRiemannianMetric I M) (K : Compacts M) (m : ℕ) :
    covariantSeminorm R K m = 0 := by
  apply le_antisymm
  · intro A
    exact covariantSeminorm_le R K m A (le_refl 0) (fun _ _ x _ => isEmptyElim x)
  · exact bot_le

/-- The finite-order seminorm is literally the supremum over the compact set and orders. -/
theorem covariantSeminorm_apply (R : SmoothRiemannianMetric I M) (K : Compacts M)
    (m : ℕ) (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    covariantSeminorm R K m A = sSup {r : ℝ | ∃ j ≤ m, ∃ x ∈ K,
      tensor0SFiberNorm R x (2 + j) (iterCov R 2 A j x) = r} := by
  have hb : BddAbove {r : ℝ | ∃ j ≤ m, ∃ x ∈ K,
      tensor0SFiberNorm R x (2 + j) (iterCov R 2 A j x) = r} := by
    refine ⟨covariantSeminorm R K m A, ?_⟩
    rintro r ⟨j, hj, x, hx, rfl⟩
    exact covariantPointSeminorm_le_covariantSeminorm R K hj hx A
  apply le_antisymm
  · apply covariantSeminorm_le R K m A
    · exact Real.sSup_nonneg (by
        rintro r ⟨j, _, x, _, rfl⟩
        exact apply_nonneg (covariantPointSeminorm R j x) A)
    · intro j hj x hx
      exact le_csSup hb ⟨j, hj, x, hx, rfl⟩
  · apply Real.sSup_le _ (apply_nonneg _ _)
    rintro r ⟨j, hj, x, hx, rfl⟩
    exact covariantPointSeminorm_le_covariantSeminorm R K hj hx A

/-- Compactness supplies one finite bound for every derivative through a fixed order. -/
theorem exists_covariant_bound (R : SmoothRiemannianMetric I M) (K : Compacts M)
    (m : ℕ) (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ x ∈ K,
      tensor0SFiberNorm R x (2 + j) (iterCov R 2 A j x) ≤ C :=
  ⟨covariantSeminorm R K m A, apply_nonneg _ _,
    fun _ hj _ hx => covariantPointSeminorm_le_covariantSeminorm R K hj hx A⟩

/-- The triangle inequality holds for actual smooth tensor addition. -/
theorem covariantSeminorm_add_le (R : SmoothRiemannianMetric I M) (K : Compacts M)
    (m : ℕ) (A B : Tensor0SField (I := I) (M := M) ∞ 2) :
    covariantSeminorm R K m (A + B) ≤
      covariantSeminorm R K m A + covariantSeminorm R K m B :=
  map_add_le_add _ A B

/-- The seminorm is absolutely homogeneous for real scalar multiplication. -/
theorem covariantSeminorm_smul (R : SmoothRiemannianMetric I M) (K : Compacts M)
    (m : ℕ) (a : ℝ) (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    covariantSeminorm R K m (a • A) = |a| * covariantSeminorm R K m A :=
  map_smul_eq_mul _ a A

/-- The zeroth finite-order seminorm is exactly the zeroth-order compact norm. -/
@[simp]
theorem covariantSeminorm_zero (R : SmoothRiemannianMetric I M) (K : Compacts M) :
    covariantSeminorm R K 0 = covariantOrderSeminorm R K 0 := by
  simp [covariantSeminorm]

/-- On a compact base the top compact restriction gives the global intrinsic seminorm. -/
theorem covariantSeminorm_top_apply [CompactSpace M] (R : SmoothRiemannianMetric I M)
    (m : ℕ) (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    covariantSeminorm R ⊤ m A = sSup {r : ℝ | ∃ j ≤ m, ∃ x : M,
      tensor0SFiberNorm R x (2 + j) (iterCov R 2 A j x) = r} := by
  rw [covariantSeminorm_apply]
  congr 1
  ext r
  constructor
  · rintro ⟨j, hj, x, _, hx⟩
    exact ⟨j, hj, x, hx⟩
  · rintro ⟨j, hj, x, hx⟩
    exact ⟨j, hj, x, mem_univ x, hx⟩

end SmoothTensorTopology
