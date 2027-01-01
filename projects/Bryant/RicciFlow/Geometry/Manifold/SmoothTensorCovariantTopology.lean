/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorGlobalComparison

/-!
# Intrinsic covariant seminorms generate the smooth tensor topology

Both uniform same-order comparison inequalities identify the existing topology
with the actual covariant seminorm topology. All filters and parameter spaces
are allowed; reference independence uses equality on the same tensor carrier.
-/

noncomputable section
open Set Topology TopologicalSpace Filter
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace SmoothTensorTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- Actual intrinsic seminorms generate the already installed smooth tensor topology. -/
theorem withCovariantSeminorms (R : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    WithSeminorms (fun m : ℕ => covariantSeminorm R (⊤ : Compacts M) m) := by
  apply (withSeminorms (E := E) (M := M)).congr
  · apply Seminorm.IsBounded.of_real
    intro m
    obtain ⟨s, _, C, _, h⟩ := exists_covariantSeminorm_le_finset_sup_chartSeminorm R m
    exact ⟨s, C, h⟩
  · apply Seminorm.IsBounded.of_real
    rintro ⟨c, i, m, K⟩
    obtain ⟨C, _, h⟩ := exists_chartSeminorm_le_covariantSeminorm R c i m K
    refine ⟨{m}, C, fun A => ?_⟩
    simpa only [Finset.sup_singleton, seminormFamily, LinearMap.id_apply] using h A

/-- Literal equality of the installed tensor topology with the intrinsic seminorm topology. -/
theorem topology_eq_covariantSeminorms (R : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (instTopologicalSpace :
      TopologicalSpace (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))) =
        (SeminormFamily.moduleFilterBasis
          (fun m : ℕ => covariantSeminorm R (⊤ : Compacts M) m)).topology :=
  (withCovariantSeminorms R).withSeminorms_eq

/-- Intrinsic seminorm topologies for any two smooth reference metrics agree. -/
theorem covariantSeminorms_topology_eq (R S : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (SeminormFamily.moduleFilterBasis
      (fun m : ℕ => covariantSeminorm R (⊤ : Compacts M) m)).topology =
        (SeminormFamily.moduleFilterBasis
          (fun m : ℕ => covariantSeminorm S (⊤ : Compacts M) m)).topology :=
  (topology_eq_covariantSeminorms R).symm.trans (topology_eq_covariantSeminorms S)

/-- Every whole-base covariant seminorm is continuous in the original tensor topology. -/
theorem continuous_covariantSeminorm (R : SmoothRiemannianMetric 𝓘(ℝ, E) M) (m : ℕ) :
    Continuous (covariantSeminorm R (⊤ : Compacts M) m) :=
  (withCovariantSeminorms R).continuous_seminorm m

/-- Arbitrary-filter convergence is detected by covariant seminorms of tensor differences. -/
theorem tendsto_iff_covariantSeminorm (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {P : Type*} (F : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) (l : Filter P)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    Tendsto F l (𝓝 A) ↔ ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ p in l, covariantSeminorm R (⊤ : Compacts M) m (F p - A) < ε :=
  (withCovariantSeminorms R).tendsto_nhds F A

/-- Equivalently, each actual real covariant seminorm of the difference tends to zero. -/
theorem tendsto_iff_tendsto_covariantSeminorm (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {P : Type*} (F : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) (l : Filter P)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    Tendsto F l (𝓝 A) ↔ ∀ m : ℕ,
      Tendsto (fun p => covariantSeminorm R (⊤ : Compacts M) m (F p - A)) l (𝓝 0) := by
  rw [tendsto_iff_covariantSeminorm]
  constructor
  · intro h m
    apply tendsto_order.mpr
    exact ⟨fun a ha => Eventually.of_forall (fun p => ha.trans_le (apply_nonneg _ _)),
      fun b hb => h m b hb⟩
  · intro h m ε hε
    exact (tendsto_order.mp (h m)).2 ε hε

/-- Every topological parameter space has the same intrinsic continuity criterion. -/
theorem continuous_iff_covariantSeminorm (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {P : Type*} [TopologicalSpace P]
    (F : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    Continuous F ↔ ∀ (p : P) (m : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ q in 𝓝 p, covariantSeminorm R (⊤ : Compacts M) m (F q - F p) < ε := by
  rw [continuous_iff_continuousAt]
  exact forall_congr' fun p => tendsto_iff_covariantSeminorm R F (𝓝 p) (F p)

end SmoothTensorTopology
