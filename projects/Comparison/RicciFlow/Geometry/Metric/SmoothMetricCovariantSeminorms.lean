/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorCovariantSeminorms
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

/-!
# Metric convergence norms as actual tensor covariant seminorms

The pinned metric derivative has arity `j + 2`, while `iterCov` has arity
`2 + j`. Its existing equivalence preserves numerical slot positions. The
compact supremum is exactly the intrinsic seminorm of the actual tensor
difference. The sequence conclusions concern real seminorm decay; they do
not identify the topology of the metric space.
-/

noncomputable section
open Set Filter Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open SmoothTensorTopology
open scoped Manifold ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

/-- The pinned arity equivalence preserves every numerical slot position. -/
theorem acEquiv_apply_val (j : ℕ) (i : Fin (2 + j)) : (acEquiv j i).val = i.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
      cases i using Fin.cases with
      | zero => simp [acEquiv]
      | succ i => simp [acEquiv, ih]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- The actual metric covariant derivative is `iterCov` with the pinned arity reindexing. -/
theorem metricCovDeriv_apply_iterCov (g R : SmoothRiemannianMetric I M)
    (j : ℕ) (x : M) (v : Fin (j + 2) → TangentSpace I x) :
    metricCovDeriv g R j x v = iterCov R 2 (metricTensorField g) j x (v ∘ acEquiv j) := by
  rw [metricCovDeriv_eq_covDerivOfField, covDerivOfField_eq_iterCov,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  rfl

/-- The existing metric-difference norm is the genuine pointwise tensor seminorm. -/
theorem metricDerivNorm_eq_covariantPointSeminorm (g h R : SmoothRiemannianMetric I M)
    (j : ℕ) (x : M) :
    metricDerivNorm j g h R x =
      covariantPointSeminorm R j x (metricTensorField g - metricTensorField h) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis R x
  exact metricDerivNorm_eq_iterCov g h R j b
    (metricInverseInBasis_identity_of_orthonormal R b hb)

/-- The pinned compact metric norm equals the seminorm of the actual tensor difference. -/
theorem metricDerivNormSupOn_eq_covariantSeminorm (K : Compacts M) (m : ℕ)
    (g h R : SmoothRiemannianMetric I M) :
    metricDerivNormSupOn (K : Set M) m g h R =
      covariantSeminorm R K m (metricTensorField g - metricTensorField h) := by
  rw [metricDerivNormSupOn, covariantSeminorm_apply]
  congr 1
  ext r
  simp only [metricDerivNorm_eq_covariantPointSeminorm, covariantPointSeminorm_apply]
  rfl

/-- The existing smooth metric sequence predicate is precisely compact seminorm decay. -/
theorem metricCInfConvergenceOn_iff_covariantSeminorm (K : Compacts M)
    (g : ℕ → SmoothRiemannianMetric I M) (h R : SmoothRiemannianMetric I M) :
    MetricCInfConvergenceOn (K : Set M) g h R ↔
      ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        covariantSeminorm R K m (metricTensorField (g n) - metricTensorField h) < ε := by
  simp only [MetricCInfConvergenceOn, MetricCPConvergenceOn,
    metricDerivNormSupOn_eq_covariantSeminorm]

/-- Equivalently, each real compact seminorm tends to zero along the sequence. -/
theorem metricCInfConvergenceOn_iff_tendsto_covariantSeminorm (K : Compacts M)
    (g : ℕ → SmoothRiemannianMetric I M) (h R : SmoothRiemannianMetric I M) :
    MetricCInfConvergenceOn (K : Set M) g h R ↔
      ∀ m : ℕ, Tendsto (fun n => covariantSeminorm R K m
        (metricTensorField (g n) - metricTensorField h)) atTop (𝓝 0) := by
  rw [metricCInfConvergenceOn_iff_covariantSeminorm]
  constructor
  · intro hg m
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Filter.Eventually.of_forall (fun n => ha.trans_le (apply_nonneg _ _))
    · intro b hb
      exact eventually_atTop.mpr (hg m b hb)
  · intro hg m ε hε
    exact eventually_atTop.mp ((tendsto_order.mp (hg m)).2 ε hε)

/-- Convergence on all compact sets is decay of the genuine compact tensor seminorms. -/
theorem metricCInfConvergenceOnCompacts_iff_covariantSeminorm
    (g : ℕ → SmoothRiemannianMetric I M) (h R : SmoothRiemannianMetric I M) :
    MetricCInfConvergenceOnCompacts g h R ↔
      ∀ K : Compacts M, ∀ m : ℕ, Tendsto (fun n => covariantSeminorm R K m
        (metricTensorField (g n) - metricTensorField h)) atTop (𝓝 0) := by
  constructor
  · intro hg K
    exact (metricCInfConvergenceOn_iff_tendsto_covariantSeminorm K g h R).mp
      (hg K K.isCompact)
  · intro hg K hK
    exact (metricCInfConvergenceOn_iff_tendsto_covariantSeminorm ⟨K, hK⟩ g h R).mpr
      (hg ⟨K, hK⟩)

/-- On a compact base, convergence on compacts equals convergence on the whole base. -/
theorem metricCInfConvergenceOnCompacts_iff_univ [CompactSpace M]
    (g : ℕ → SmoothRiemannianMetric I M) (h R : SmoothRiemannianMetric I M) :
    MetricCInfConvergenceOnCompacts g h R ↔ MetricCInfConvergenceOn univ g h R := by
  constructor
  · intro hg
    exact hg univ isCompact_univ
  · intro hg K hK
    change MetricCInfConvergenceOn (↑(⟨K, hK⟩ : Compacts M)) g h R
    rw [metricCInfConvergenceOn_iff_covariantSeminorm]
    have htop := (metricCInfConvergenceOn_iff_covariantSeminorm ⊤ g h R).mp hg
    intro m ε hε
    obtain ⟨N, hN⟩ := htop m ε hε
    refine ⟨N, fun n hn => ?_⟩
    exact (covariantSeminorm_mono R (show (⟨K, hK⟩ : Compacts M) ≤ ⊤ from le_top)
      (le_refl m) _).trans_lt (hN n hn)

end DifferentialGeometry.CheegerGromovCompactness
