/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLocalChildren

/-! # Theorem 15.50 (iv): `C⁰` extraction of the row coordinate metrics, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`thm1550RowSliceChartMetricC0` proves `Thm1550RowSliceChartMetricC0Statement E`
(`Thm1550RowSliceChartLocalChildren.lean`): `D.slice_metric` at `p = 0` on `K × B̄ × B̄`,
evaluated at the points `(z, e_a, e_b)` (`‖e_a‖ = 1`), along the subsequence `ξ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Row child (extraction, `C⁰` of the metric), proved.** -/
theorem thm1550RowSliceChartMetricC0 : Thm1550RowSliceChartMetricC0Statement.{u} E := by
  intro _ Y Z φ R C M a hI hIn hcompat D ξ hξ c s hs hstar c' hc' K hKt hK
  have hcv := (D.slice_metric c s hs c' hc' K hKt hK (fun z _ => hstar _) 0).comp_subseq hξ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k0, hk0⟩ := hcv (ε / 2) (half_pos hε)
  refine eventually_atTop.2 ⟨k0, fun j hj z hz => ?_⟩
  refine (dist_pi_lt_iff hε).2 fun a' => (dist_pi_lt_iff hε).2 fun b' => ?_
  have he : ∀ m : Fin c.dim, rsclE m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
    fun m => by simp [rsclE]
  have h0 := hk0 j hj 0 le_rfl (z, rsclE a', rsclE b') (mk_mem_prod hz (mk_mem_prod (he a')
    (he b')))
  rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt h0 (half_lt_self hε)

end RicciFlow.Bamler.Structure
