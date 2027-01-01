/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGradientActionProduct
import RicciFlow.VolumeDichotomy.ClosedRiemannianProductDistance

/-! # Exact cross-height distances for the same complete signed action -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Full intrinsic Pythagoras for the original signed action and actual zero
level. It retains infinite transverse distances and introduces no factor
metric or metric-preservation assumption. -/
theorem complete_gradient_action_zero_level_pythagoras
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    (hd : Module.finrank ℝ E = m + 1)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (b : M → ℝ) (sb : ContMDiff I 𝓘(ℝ) ∞ b)
    (φ : ℝ → M → M) (sφ : ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry φ))
    (atZero : ∀ x, φ 0 x = x) (add : ∀ a c x, φ a (φ c x) = φ (a + c) x)
    (curves : ∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g b))
    (height : ∀ a x, b (φ a x) = b x + a)
    (unit : ∀ x, normGradSqFun g b x = 1) (hess : ∀ x, hessTensorAt g b x = 0) :
    ∀ (y z : LevelSetSpace (M := M) b 0) (a c : ℝ),
      riemannianEDistOf g (φ a y.val) (φ c z.val) =
        ((riemannianEDistOf g y.val z.val) ^ 2 + (edist a c) ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨cs,data⟩ := exists_zero_level_metric_product_of_complete_gradient_action
    hd g b sb φ sφ atZero add curves height unit hess
  let _ := cs
  obtain ⟨sm,data⟩ := data
  let _ := sm
  obtain ⟨h,F,_,_,_,hbase,hdistance,_⟩ := data
  intro y z a c
  have hp := riemannianEDistOf_prod_real_pythagorean h y z a c
  rw [hbase y z] at hp
  exact (hdistance y z a c).trans hp

end RicciFlow.VolumeDichotomy
