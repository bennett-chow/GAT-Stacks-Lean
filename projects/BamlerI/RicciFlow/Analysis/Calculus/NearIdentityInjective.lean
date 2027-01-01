/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Quantitative injectivity on the full convex domain -/
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology
namespace RicciFlow.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform derivative closeness on a convex set gives injectivity on that
whole set and the exact lower distance bound. Derivatives are ordinary Frechet
derivatives, including at any boundary points of the chosen set. -/
theorem injOn_with_lower_bound_of_fderiv_near_id {S : Set E} (hS : Convex ℝ S)
    {F : E → E} {ε : ℝ} (hε : ε < 1)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hb : ∀ x ∈ S, ‖ContinuousLinearMap.id ℝ E - fderiv ℝ F x‖ ≤ ε) :
    InjOn F S ∧ ∀ x ∈ S, ∀ y ∈ S, (1 - ε) * ‖x - y‖ ≤ ‖F x - F y‖ :=
  ⟨DifferentialGeometry.Coordinates.injOn_of_fderiv_near_id hS hε hd hb,
    fun _ hx _ hy => DifferentialGeometry.Coordinates.norm_sub_le_of_fderiv_near_id
      hS hd hb hx hy⟩

/-- Uniform convergence of the actual derivatives to identity gives eventual
injectivity and one common quantitative lower bound on the whole convex set.
The parameter filter, ambient normed space and convex set are arbitrary. -/
theorem eventually_injOn_with_lower_bound_of_uniform_fderiv
    {ι : Type*} {l : Filter ι} {S : Set E} (hS : Convex ℝ S) {F : ι → E → E}
    (hd : ∀ᶠ i in l, ∀ x ∈ S, DifferentiableAt ℝ (F i) x)
    (hconv : TendstoUniformlyOn (fun i x => fderiv ℝ (F i) x)
      (fun _ => ContinuousLinearMap.id ℝ E) l S) :
    ∀ᶠ i in l, InjOn (F i) S ∧
      ∀ x ∈ S, ∀ y ∈ S, (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖F i x - F i y‖ := by
  have hb := Metric.tendstoUniformlyOn_iff.mp hconv (1 / 2) (by norm_num)
  filter_upwards [hd, hb] with i hdi hbi
  have he := injOn_with_lower_bound_of_fderiv_near_id hS (by norm_num : (1 / 2 : ℝ) < 1)
    hdi (fun x hx => by simpa only [dist_eq_norm] using (hbi x hx).le)
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at he
  exact he

end RicciFlow.Analysis
