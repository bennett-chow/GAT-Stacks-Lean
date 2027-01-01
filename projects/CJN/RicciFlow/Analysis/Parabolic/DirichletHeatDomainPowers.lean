/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.DirichletSpectralSmoothing
import DifferentialGeometry.Analysis.Sobolev.DirichletHs.DomainPowers

/-!
# Positive-time Dirichlet heat evolution in all Laplacian domains

The spectral smoothing estimate places the actual Dirichlet heat semigroup in
every power domain of the variational Dirichlet Laplacian. The H¹ lift is unique
because its inclusion into L² is injective. This closes a spectral-to-variational
regularity step; pointwise regularity and a heat-kernel representation remain
separate analytic obligations.
-/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open Laplacian.WithBoundary.Dirichlet Sobolev.Hs

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

/-- The heat operator lifted continuously into a positive power domain of the
Dirichlet Laplacian, equipped with the inherited H¹ norm. -/
def dirichletHeatToDomainPow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    L2 →L[ℝ] dirichletLaplacianDomainPow g (k + 1) :=
  (dirichletHsToLaplacianDomainPowSucc g k).comp
    (dirichletHeatToHs g (show (0 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) by positivity) ht)

/-- Every power-domain lift has the prescribed L² heat evolution. -/
theorem dirichletHeatToDomainPow_realization (k : ℕ) {t : ℝ} (ht : 0 < t) (u : L2) :
    H1ComplDirichletToLp g (dirichletHeatToDomainPow g k ht u : H1ComplDirichlet g) =
      dirichletHeatSemigroup g t u := by
  rw [dirichletHeatToDomainPow, ContinuousLinearMap.comp_apply,
    H1ComplDirichletToLp_coe_dirichletHsToLaplacianDomainPowSucc,
    dirichletHeatToHs_realization]

/-- At positive time the heat solution has a unique Dirichlet H¹ representative,
and this same representative belongs to every variational Laplacian power domain. -/
theorem exists_unique_dirichletHeat_lift_all_domainPowers {t : ℝ} (ht : 0 < t)
    (u : L2) :
    ∃! v : H1ComplDirichlet g,
      H1ComplDirichletToLp g v = dirichletHeatSemigroup g t u ∧
        ∀ k : ℕ, v ∈ dirichletLaplacianDomainPow g k := by
  let v : H1ComplDirichlet g := dirichletHeatToDomainPow g 0 ht u
  refine ⟨v, ⟨dirichletHeatToDomainPow_realization g 0 ht u, ?_⟩, ?_⟩
  · intro k
    cases k with
    | zero => simp only [dirichletLaplacianDomainPow_zero, Submodule.mem_top]
    | succ k =>
      have hv : v = (dirichletHeatToDomainPow g k ht u : H1ComplDirichlet g) := by
        apply H1ComplDirichletToLp_injective g
        exact (dirichletHeatToDomainPow_realization g 0 ht u).trans
          (dirichletHeatToDomainPow_realization g k ht u).symm
      rw [hv]
      exact (dirichletHeatToDomainPow g k ht u).property
  · intro w hw
    apply H1ComplDirichletToLp_injective g
    exact hw.1.trans (dirichletHeatToDomainPow_realization g 0 ht u).symm

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
