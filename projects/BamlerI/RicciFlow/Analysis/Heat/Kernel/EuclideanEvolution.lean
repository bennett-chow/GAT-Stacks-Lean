/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Laplacian.Euclidean
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatSemigroup.Schauder
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatPotential.TimeRealization

/-! # Euclidean heat evolution of bounded continuous data

Scaled Gaussian convolution is jointly continuous through its initial face,
where it equals the original datum. For positive time its actual time
derivative is the actual Euclidean Laplacian. Thus it produces the finite-C2
intrinsic heat-solution interface without Holder, derivative, or integrability
assumptions on the bounded continuous datum.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff Manifold RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- Scaled Gaussian convolution is jointly continuous in time and space,
including time zero, for bounded continuous initial data. -/
theorem heatScaled_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : BoundedContinuousFunction V F) :
    Continuous (fun p : ℝ × V => heatScaled p.1 u p.2) := by
  unfold heatScaled
  apply continuous_of_dominated (bound := fun z : V => ‖u‖ * baseHeat z)
  · intro p
    apply Continuous.aestronglyMeasurable
    unfold baseHeat
    fun_prop
  · intro p
    apply Filter.Eventually.of_forall
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (baseHeat_nonneg z)]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (baseHeat_nonneg z)
  · exact (baseHeat_int (V := V)).const_mul ‖u‖
  · apply Filter.Eventually.of_forall
    intro z
    unfold heatScale
    fun_prop

/-- Gaussian convolution of bounded continuous data satisfies the actual
Euclidean heat equation at every positive time. -/
theorem heatSup_hasDerivAt_laplacian {t : ℝ} (ht : 0 < t)
    (u : BoundedContinuousFunction V ℝ) (x : V) :
    HasDerivAt (fun q => heatSup q u x)
      (Laplacian.laplacian (fun y => heatSup t u y) x) t := by
  have heq : Laplacian.laplacian (fun y => heatSup t u y) x = heatLapSup t u x := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    unfold heatLapSup
    apply Finset.sum_congr rfl
    intro i _
    simp only [heatSup_iteratedFDeriv_two_apply ht, heatSupHessian_apply ht,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  exact heatSup_time_eq_heatLapSup ht u x

/-- The continuous extension of Gaussian evolution is an actual intrinsic
heat solution on every closed slab starting at the prescribed initial time.
The initial datum is only bounded and continuous. -/
theorem isHeatSolution_heatScaled (a b : ℝ) (u : BoundedContinuousFunction V ℝ) :
    IsHeatSolution (fun _ => euclideanMetric (E := V)) a b u
      (fun t x => heatScaled (t - a) u x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((heatScaled_continuous u).comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd)).continuousOn
  · intro t ht
    have hta : 0 < t - a := sub_pos.mpr ht.1
    have heq : (fun x => heatScaled (t - a) u x) = fun x => heatSup (t - a) u x :=
      funext fun x => (heatSup_scaled hta u x).symm
    rw [heq]
    exact (heatSup_contDiff_two hta u).contMDiff
  · intro t ht x
    have hta : 0 < t - a := sub_pos.mpr ht.1
    have heq : (fun y => heatScaled (t - a) u y) = fun y => heatSup (t - a) u y :=
      funext fun y => (heatSup_scaled hta u y).symm
    have hd := (heatSup_hasDerivAt_laplacian hta u x).comp t
      ((hasDerivAt_id t).sub_const a)
    have hev : (fun q => heatScaled (q - a) u x) =ᶠ[𝓝 t]
        (fun q => heatSup (q - a) u x) := by
      filter_upwards [Ioi_mem_nhds ht.1] with q hq
      exact (heatSup_scaled (sub_pos.mpr hq) u x).symm
    have hactual := hd.congr_of_eventuallyEq hev
    simpa only [sliceLaplacian, heq, mul_one,
      laplacian_euclideanMetric_of_contDiff_two (heatSup_contDiff_two hta u)] using hactual
  · intro x
    simp only [sub_self, heatScaled_zero]

end DifferentialGeometry.Analysis.Parabolic.Euclidean
