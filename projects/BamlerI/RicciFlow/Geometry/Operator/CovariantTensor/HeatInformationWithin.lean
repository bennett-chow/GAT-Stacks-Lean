/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantTensor.HeatInformation
import RicciFlow.Bundle.PartialMfderiv.TimeWithin

/-! # Actual heat-information equation within a time domain -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Operator
/-- The actual heat-information equation with time derivatives within the stated domain.
The spatial connection, Ricci correction and logarithmic Hessian are canonical. -/
theorem heat_information_tensor_ricci_corrected_within [I.Boundaryless]
    {U : Set ℝ} (hU : UniqueDiffOn ℝ U) (hacc : U ⊆ closure (interior U)) {t : ℝ} (ht : t ∈ U)
    (g : SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ) ∞ (u t)) (hpos : ∀ y, 0 < u t y)
    (hheat : ∀ y, HasDerivWithinAt (fun r => u r y) (laplacian (LeviCivita g) g (u t) y) U t)
    (x : M) (v w : TangentSpace I x) :
    derivWithin (fun r => mvfderiv (I := I) (u r) x v * mvfderiv (I := I) (u r) x w / u r x) U t +
      heatInformationTensor (u t) hu (fun y => (hpos y).ne') x (vec2 (ricciSharp g x v) w) +
      heatInformationTensor (u t) hu (fun y => (hpos y).ne') x (vec2 v (ricciSharp g x w)) -
      roughLap0SField g (heatInformationTensor (u t) hu (fun y => (hpos y).ne')) x (vec2 v w) =
      -2 * u t x * RicciFlow.Geometry.Metric.tensorSquare g
        (hessTensorAt g (fun z => Real.log (u t z)) x) (vec2 v w) := by
  classical
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have htime : (fun y => derivWithin (fun r => u r y) U t) =
      (fun y => laplacian (LeviCivita g) g (u t) y) := funext fun y => (hheat y).derivWithin
        (hU t ht)
  have hd (a : TangentSpace I x) :
      HasDerivWithinAt (fun r => mvfderiv (I := I) (u r) x a)
        (mvfderiv (I := I) (laplacian (LeviCivita g) g (u t)) x a) U t := by
    simpa only [htime] using hasDerivWithinAt_mvfderiv_time_of_contMDiffOn hU hacc ht hF x a
  have hp := ((hd v).mul (hd w)).div (hheat x) (hpos x).ne'
  change HasDerivWithinAt (fun r => mvfderiv (I := I) (u r) x v *
    mvfderiv (I := I) (u r) x w / u r x) _ U t at hp
  simp only [Pi.mul_apply] at hp
  have hc (a : TangentSpace I x) :
      roughLap0SField g (duSec (u t) hu) x (fun _ : Fin 1 => a) =
        mvfderiv (I := I) (laplacian (LeviCivita g) g (u t)) x a +
        mvfderiv (I := I) (u t) x (ricciSharp g x a) := by
    exact roughLap0SField_du_ricciSharp g (⟨u t, hu⟩ : C^∞⟮I, M; ℝ⟯) x a
  rw [hp.derivWithin (hU t ht), heatInformationTensor_apply, heatInformationTensor_apply,
    roughLap_heatInformationTensor g (u t) hu (fun y => (hpos y).ne') x B hB,
    RicciFlow.Geometry.Metric.tensorSquare_apply g B hB]
  simp_rw [hessTensorAt_apply]
  conv_rhs => rw [Finset.mul_sum]
  have heach (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      -2 * u t x *
        (hessFun g (fun z => Real.log (u t z)) x (B i) v *
         hessFun g (fun z => Real.log (u t z)) x (B i) w) =
      -2 * (u t x)⁻¹ * (hessFun g (u t) x (B i) v * hessFun g (u t) x (B i) w) -
        2 * ((u t x)⁻¹)^3 * (mvfderiv (I := I) (u t) x (B i))^2 *
          (mvfderiv (I := I) (u t) x v * mvfderiv (I := I) (u t) x w) +
        2 * ((u t x)⁻¹)^2 * mvfderiv (I := I) (u t) x (B i) *
          (hessFun g (u t) x (B i) v * mvfderiv (I := I) (u t) x w +
           mvfderiv (I := I) (u t) x v * hessFun g (u t) x (B i) w) := by
    rw [hessFun_log g hu hpos, hessFun_log g hu hpos]
    field_simp [(hpos x).ne']
    ring
  simp_rw [heach, hc]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp [(hpos x).ne']
  ring_nf
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hfactor :
      (∑ i, mvfderiv (I := I) (u t) x w * mvfderiv (I := I) (u t) x (B i) *
        hessFun g (u t) x (B i) v) * ((u t x)⁻¹)^2 =
      ∑ i, mvfderiv (I := I) (u t) x w * ((u t x)⁻¹)^2 *
        mvfderiv (I := I) (u t) x (B i) * hessFun g (u t) x (B i) v := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linear_combination (u t x)^3 * 2 * hfactor
end RicciFlow.Geometry.Operator
