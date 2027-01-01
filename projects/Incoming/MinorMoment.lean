/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import GermExtension
import FiniteOrderIntegral
import PoleLimit

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The analytic input for the ambient Jacobian. It is enough that
one minor be nonzero as a germ, even if it vanishes at the center. -/
theorem minor_moment {J : E → ℝ} {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) (hJ : ContinuousOn J U) {H : E → ℂ}
    (ha : AnalyticAt ℂ H x) (hn : ¬ H =ᶠ[𝓝 x] (fun _ => 0))
    {c : ℝ} (hc : 0 < c) (hl : ∀ᶠ z in 𝓝 x, c * ‖H z‖ ^ 2 ≤ J z) :
    ∃ a : ℝ, 0 < a ∧ IntegrableAtFilter (fun z => J z ^ (-a)) (𝓝 x) μ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  obtain ⟨F, v, n, hF, hle, hj⟩ := complex_germ_extension ha hn
  obtain ⟨s, a, C, hs, ks, pa, bound⟩ := finite_order_integral μ hF hj
  obtain ⟨r, hr, ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hs hU) (hle.and hl))
  let t := Metric.closedBall x r
  have kt : IsCompact t := isCompact_closedBall _ _
  have sub : t ⊆ s := fun _ hz => (ht hz).1.1
  have cj : ContinuousOn J t := hJ.mono fun _ hz => (ht hz).1.2
  let b := min c 1
  have pb : 0 < b := lt_min hc one_pos
  have hlow (z) (hz : z ∈ t) : b * F z ^ 2 ≤ J z := by
    obtain ⟨h, h'⟩ := (ht hz).2
    exact (mul_le_mul (min_le_left _ _) h (sq_nonneg _) hc.le).trans h'
  have pos (z) (hz : z ∈ t) : 0 ≤ J z :=
    (mul_nonneg pb.le (sq_nonneg _)).trans (hlow z hz)
  refine ⟨a, pa, t, Metric.closedBall_mem_nhds x hr, ?_⟩
  apply pole_limit (cj.aemeasurable kt.measurableSet)
    ((ae_restrict_mem kt.measurableSet).mono pos) (C := b ^ (-a) * C) pa
  intro ε hε h1
  have iJ := ((cj.add continuousOn_const).rpow_const (p := -a) fun z hz =>
    Or.inl (add_pos_of_nonneg_of_pos (pos z hz) hε).ne').integrableOn_compact
      (μ := μ) kt
  have iF : IntegrableOn (fun z => (F z ^ 2 + ε) ^ (-a)) s μ :=
    (((hF.continuous.pow 2).add continuous_const).rpow_const fun z =>
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg (F z)) hε).ne').continuousOn.integrableOn_compact
        ks
  have hft := (setIntegral_mono_set iF (ae_of_all _ fun z =>
    Real.rpow_nonneg (add_nonneg (sq_nonneg _) hε.le) _)
    (ae_of_all _ fun _ hz => sub hz)).trans (bound ε hε h1)
  refine ⟨iJ, ?_⟩
  calc
    _ ≤ ∫ z in t, b ^ (-a) * (F z ^ 2 + ε) ^ (-a) ∂μ := by
      apply setIntegral_mono_on iJ ((iF.mono_set sub).const_mul _) kt.measurableSet
      intro z hz
      have hpos := add_pos_of_nonneg_of_pos (sq_nonneg (F z)) hε
      rw [← Real.mul_rpow pb.le hpos.le]
      apply Real.rpow_le_rpow_of_nonpos (mul_pos pb hpos) _ (neg_nonpos.mpr pa.le)
      rw [mul_add]
      exact add_le_add (hlow z hz) (mul_le_of_le_one_left hε.le (min_le_right _ _))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hft (Real.rpow_nonneg pb.le _)

end MMPCheck
end
