/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityChartEnergyPointwise

/-! # Euclidean chart derivatives controlled by physical energy -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy

/-- The exact Euclidean dual norm identity, independent of coordinate smoothness. -/
theorem euclidean_dual_norm_sq_eq_sum {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖L‖^2 = ∑ i : Fin d, (L (EuclideanSpace.single i 1))^2 := by
  let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L
  have hw : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) w = L := by simp [w]
  have hn : ‖L‖ = ‖w‖ := by simp [w]
  rw [hn, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  calc
    w i = inner ℝ w (EuclideanSpace.single i 1) := by
      simpa using (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) w).symm
    _ = L (EuclideanSpace.single i 1) := by
      rw [← InnerProductSpace.toDual_apply_apply, hw]

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual Euclidean chart partial, with the native model-basis convention. -/
theorem euclidean_chart_partial_eq (α : M) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) {z : EuStd}
    (hz : (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target)
    (i : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (fun y : EuStd => scalarOnE (I := 𝓘(ℝ, E)) α u
      ((toEuclidean (E := E)).symm y)) z (EuclideanSpace.single i 1) =
      partialDeriv i (scalarOnE (I := 𝓘(ℝ, E)) α u) ((toEuclidean (E := E)).symm z) := by
  have hs : DifferentiableAt ℝ (scalarOnE (I := 𝓘(ℝ, E)) α u)
      ((toEuclidean (E := E)).symm z) :=
    ((scalarOnE_contDiffOn (I := 𝓘(ℝ, E)) α hu).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).mem_nhds hz)).differentiableAt (by simp)
  change fderiv ℝ ((scalarOnE (I := 𝓘(ℝ, E)) α u) ∘ (toEuclidean (E := E)).symm) z
    (EuclideanSpace.single i 1) = _
  rw [fderiv_comp z hs (toEuclidean (E := E)).symm.differentiableAt]
  simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply,
    partialDeriv, chartModelBasis_apply]
  rfl

/-- A full Euclidean chart gradient is controlled by the true physical
energy and the actual diagonal metric trace, with no derivative assumption. -/
theorem euclidean_chart_derivative_sq_le_gradient_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) {z : EuStd}
    (hz : (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target) :
    ‖fderiv ℝ (fun y : EuStd => scalarOnE (I := 𝓘(ℝ, E)) α u
      ((toEuclidean (E := E)).symm y)) z‖^2 ≤
      normGradSqFun g u ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z)) *
        ∑ i : Fin (Module.finrank ℝ E), chartGramMatrix g α
          ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z)) i i := by
  rw [euclidean_dual_norm_sq_eq_sum]
  simp_rw [euclidean_chart_partial_eq α hu hz]
  have hsource := (extChartAt 𝓘(ℝ, E) α).map_target hz
  have hh := chart_sum_partial_sq_le_gradient_energy g α
    (hu.mdifferentiable (by simp) _) (by simpa only [extChartAt_source] using hsource)
  simpa only [(extChartAt 𝓘(ℝ, E) α).right_inv hz] using hh

end RicciFlow.VolumeDichotomy
