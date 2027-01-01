/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.LiminfLimsup

/-! # Local bounds for values from covector control and a pointwise limit -/
noncomputable section
open Set Filter Metric Topology
open scoped Topology
namespace BryantBlueprint.SphericalEnd
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A local bound on the differentials and pointwise convergence already
give compact bounds on the values, without selecting constants in charts. -/
theorem height_value_bound_of_differential_bound {U : Set E} (hU : IsOpen U)
    (f : ℕ → E → ℝ) (u : E → ℝ) (hf : ∀ n x, x ∈ U → DifferentiableAt ℝ (f n) x)
    (hp : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hd : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ n x, x ∈ K → ‖fderiv ℝ (f n) x‖ ≤ C)
    (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, ∀ n x, x ∈ K → ‖f n x‖ ≤ C := by
  by_contra! h
  choose i x hmem hbad using fun k : ℕ => h (k : ℝ)
  obtain ⟨p,hpK,σ,hσ,hx⟩ := hK.tendsto_subseq hmem
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hKU hpK))
  let T := closedBall p r
  obtain ⟨C,hC⟩ := hd T (isCompact_closedBall p r) hrU
  have hCp : 0 ≤ C := (norm_nonneg _).trans (hC 0 p (mem_closedBall_self hr.le))
  obtain ⟨B,hB⟩ := (hp p (hKU hpK)).norm.bddAbove_range
  have htop : Tendsto (fun k => (σ k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    hσ.tendsto_atTop
  obtain ⟨k,hnear,hfar⟩ := ((hx.eventually (closedBall_mem_nhds p hr)).and
    (htop.eventually_gt_atTop (B + C * r))).exists
  have hmv := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => hf (i (σ k)) y (hrU hy)) (fun y hy => hC (i (σ k)) y hy)
    (mem_closedBall_self hr.le) hnear
  have hdle : ‖x (σ k) - p‖ ≤ r := mem_closedBall_iff_norm.mp hnear
  have hdiff := hmv.trans (mul_le_mul_of_nonneg_left hdle hCp)
  have hvalue := norm_le_norm_add_norm_sub' (f (i (σ k)) (x (σ k))) (f (i (σ k)) p)
  have hpoint := hB (mem_range_self (i (σ k)))
  change ‖f (i (σ k)) (x (σ k)) - f (i (σ k)) p‖ ≤ C * r at hdiff
  linarith only [hbad (σ k),hfar,hpoint,hvalue,hdiff]

end BryantBlueprint.SphericalEnd
