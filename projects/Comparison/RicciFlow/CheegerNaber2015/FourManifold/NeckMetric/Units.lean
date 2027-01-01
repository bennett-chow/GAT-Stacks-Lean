/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Cartesian

/-! Scale-normalized Cartesian metric control expressed in the original physical chart. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

/-- The physical metric coefficient is the normalized one at x/r. One derivative
therefore costs exactly a factor of 1/r. The coordinate equality need only hold locally. -/
theorem metric_jet_of_normalized_parameters (g : SmoothRiemannianMetric (𝓡 4) M)
    {r : ℝ} (hr : 0 < r) {f H : V → M} {x : V} {U : Set V} (hU : IsOpen U)
    (hH : ContMDiffOn (𝓡 4) (𝓡 4) ∞ H U) (hx : r⁻¹ • x ∈ U)
    (hf : (fun z => H (r⁻¹ • z)) =ᶠ[𝓝 x] f) :
    let A := pullbackMetricCoefficients g f
    let B := pullbackMetricCoefficients (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g) H
    A x = B (r⁻¹ • x) ∧ r * ‖fderiv ℝ A x‖ ≤ ‖fderiv ℝ B (r⁻¹ • x)‖ := by
  intro A B
  let S := r⁻¹ • ContinuousLinearMap.id ℝ V
  have hS (z : V) : S z = r⁻¹ • z := rfl
  have he : A =ᶠ[𝓝 x] B ∘ S := by
    filter_upwards [hf.eventuallyEq_nhds,S.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hx)] with z hz hu
    have hsm := (hH.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt (by simp)
    ext v w
    have ht := pullbackMetricCoefficients_fderiv_of_eventuallyEq g S.differentiableAt hsm hz v w
    rw [S.fderiv] at ht
    change pullbackMetricCoefficients g f z v w = _
    rw [← ht,hS,hS,hS]
    change _ = (scaleMetric (r⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hr)) g).inner (H (r⁻¹ • z))
      (mfderiv (𝓡 4) (𝓡 4) H (r⁻¹ • z) v) (mfderiv (𝓡 4) (𝓡 4) H (r⁻¹ • z) w)
    rw [scaleMetric_inner]
    change pullbackMetricCoefficients g H (r⁻¹ • z) (r⁻¹ • v) (r⁻¹ • w) =
      r⁻¹^2 * pullbackMetricCoefficients g H (r⁻¹ • z) v w
    simp only [map_smul,smul_apply,smul_eq_mul]; ring
  refine ⟨he.eq_of_nhds,?_⟩
  have hb : ContDiffAt ℝ ∞ B (S x) := (contDiffOn_pullback_metric_coefficients
    (scaleMetric (r⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hr)) g) hU hH).contDiffAt (hU.mem_nhds hx)
  rw [he.fderiv_eq,fderiv_comp x (hb.differentiableAt (by simp)) S.differentiableAt,S.fderiv]
  have hSn : ‖S‖ = r⁻¹ := by simp [S,norm_smul,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left ((fderiv ℝ B (S x)).opNorm_comp_le S) hr.le).trans_eq ?_
  rw [hSn,hS]
  field_simp

omit [IsManifold (𝓡 4) ∞ M] in
/-- The Cartesian cover composed with an original shell embedding is smooth on its
entire natural punctured domain. -/
theorem cartesian_shell_map_domain (Q : RoundSphereQuotient V 3)
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) :
    let U := {x : V | x ≠ 0 ∧ roundShellCover Q x ∈ e.source}
    IsOpen U ∧ ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e ∘ roundShellCover Q) U := by
  intro U
  have hπ {x : V} (hx : x ≠ 0) := (roundShellCover_smooth Q).contMDiffAt
    (puncturedFourSpace.isOpen.mem_nhds hx)
  refine ⟨isOpen_iff_mem_nhds.mpr (fun x hx => ?_),fun x hx => ?_⟩
  · exact inter_mem (isOpen_compl_singleton.mem_nhds hx.1)
      ((hπ hx.1).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx.2))
  · exact ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hx.2)).comp x
      (hπ hx.1)).contMDiffWithinAt

end DifferentialGeometry.FourManifold
