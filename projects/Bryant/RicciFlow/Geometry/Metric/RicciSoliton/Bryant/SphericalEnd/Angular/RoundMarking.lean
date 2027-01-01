/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RoundFromJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionVelocity

/-! # One fixed round marking from cylindrical curvature in normal coordinates

The inputs on the original normal chart are the bounds on the ambient curvature
derivatives and the two dimensionless limits of the scalar Laplacian and squared
Ricci norm. The bound on the unrescaled curvature implies scalar decay.
-/

noncomputable section
open Filter Manifold Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
local notation "L∞" => comap (norm : V → ℝ) atTop
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The order-zero bound on the curvature scale implies that scalar curvature
tends to zero on the end. -/
theorem ScaledCurvatureEstimates.scalar_tendsto_zero (hc : C.ScaledCurvatureEstimates) :
    Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := hc.scalar_covariant_decay C 0
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun x : V => √K * ‖x‖⁻¹)
  · filter_upwards [hb] with x hx
    let p := C.chart x
    obtain ⟨b,he⟩ := exists_orthonormal_basis g p
    have h := abs_apply_le_sqrt_normSq0S g p 0 b he (scalarCurvatureTensor g p) Fin.elim0
    simp only [scalarCurvatureTensor_apply,Finset.univ_eq_empty,Finset.prod_empty,mul_one] at h
    change normSq0S g p 0 (scalarCurvatureTensor g p) ≤ K / ‖x‖ ^ 2 at hx
    have h' := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_div hK,Real.sqrt_sq (norm_nonneg _),div_eq_mul_inv] at h'
    exact h.trans h'
  · simpa using tendsto_const_nhds (x := √K) |>.mul (tendsto_inv_atTop_zero.comp
      (tendsto_comap : Tendsto (norm : V → ℝ) L∞ atTop))

/-- A height-independent change of marking gives smooth angular convergence to
the round sphere on the same full end. The scalar leading constant and all ambient
curvature bounds hold in the new chart. -/
theorem exists_round_marking_of_cylindrical_curvature
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ))) :
    ∃ (D : NormalEndChart g f) (ψ : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S), D.start = C.start ∧
      (∀ s > C.start, D.levelSphereMap s = C.levelSphereMap s ∘ ψ) ∧ D.IntrinsicRoundLimit ∧
      Tendsto (fun x => ‖x‖ * metricScalarAt g (D.chart x)) L∞ (𝓝 (3 / 2 : ℝ)) ∧
      D.ScaledCurvatureEstimates := by
  have hR := hc.scalar_tendsto_zero C
  exact C.exists_round_marking_of_intrinsic_velocity_bounds hs hc hR hlap hric
    (C.levelMetricVelocity_higher_bounded hs hc hR)

end BryantBlueprint.NormalEndChart
