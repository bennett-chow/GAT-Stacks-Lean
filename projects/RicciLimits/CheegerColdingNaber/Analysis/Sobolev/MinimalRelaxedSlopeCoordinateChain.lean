/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlopeLocalPerturbation
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact nonlinear coordinate slopes from the actual minimal slopes of linear coordinates. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If every continuous linear coordinate has its actual constant minimal
slope, then a C1 composition has exactly the norm of its ordinary derivative
as minimal slope. The function is only required to belong to the relaxed domain. -/
theorem IsMinimalRelaxedSlope.ae_eq_norm_fderiv_comp_of_linear_minima
    {F : X → E} (hF : LipschitzWith 1 F)
    (hlinear : ∀ ℓ : E →L[ℝ] ℝ,
      IsMinimalRelaxedSlope μ
        (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp hF.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {f g : Lp ℝ 2 μ} (hf : IsMinimalRelaxedSlope μ f g)
    (hrep : f =ᵐ[μ] ψ ∘ F) :
    g =ᵐ[μ] fun x => ‖fderiv ℝ ψ (F x)‖ := by
  classical
  have hD : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ y ∂μ, |g y - ‖fderiv ℝ ψ (F y)‖| ≤ 2 * ε := by
    have hlocal (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ᵐ y ∂μ, y ∈ U → |g y - ‖fderiv ℝ ψ (F y)‖| ≤ 2 * ε := by
      obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := F x)) ε hε
      let ℓ := fderiv ℝ ψ (F x)
      let R (z : E) := ψ z - ℓ z
      let U := F ⁻¹' ball (F x) r
      have hLipR : LipschitzOnWith ⟨ε, hε.le⟩ R (ball (F x) r) := by
        apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
          (fun z _ => (hdiff z).sub ℓ.differentiableAt) _ (convex_ball (F x) r)
        intro z hz
        change ‖fderiv ℝ R z‖ ≤ ε
        rw [show fderiv ℝ R z = fderiv ℝ ψ z - ℓ from
          ((hdiff z).hasFDerivAt.sub ℓ.hasFDerivAt).fderiv]
        exact (show ‖fderiv ℝ ψ z - ℓ‖ < ε from by
          simpa only [dist_eq_norm] using hclose hz).le
      have hLip : LipschitzOnWith ⟨ε, hε.le⟩
          (fun y => ψ (F y) - ℓ (F y)) U := by
        intro y hy z hz
        apply (hLipR hy hz).trans
        gcongr
        simpa only [ENNReal.coe_one, one_mul] using hF y z
      let c : Lp ℝ 2 μ := (memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)
      have hl := hf.ae_abs_sub_le_of_lipschitzOn (hlinear ℓ) hrep
        (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ)
          ⟨ℓ ∘ F, ℓ.continuous.comp hF.continuous⟩) hLip
      refine ⟨U, isOpen_ball.preimage hF.continuous, ?_, ?_⟩
      · exact mem_ball_self hr
      · filter_upwards [hl, (memLp_const ‖ℓ‖).coeFn_toLp (μ := μ) (p := 2)] with y hy hc
        intro hyU
        have hbound := hy hyU
        change c y = ‖ℓ‖ at hc
        change |g y - c y| ≤ ε at hbound
        rw [hc] at hbound
        have hnorm : |‖ℓ‖ - ‖fderiv ℝ ψ (F y)‖| ≤ ε := by
          apply (abs_norm_sub_norm_le ℓ (fderiv ℝ ψ (F y))).trans
          rw [norm_sub_rev]
          exact (show ‖fderiv ℝ ψ (F y) - ℓ‖ < ε from by
            simpa only [dist_eq_norm] using hclose hyU).le
        exact (abs_sub_le (g y) ‖ℓ‖ ‖fderiv ℝ ψ (F y)‖).trans
          (by linarith)
    choose U hU hx hloc using hlocal
    obtain ⟨s, hs, hcover⟩ := countable_cover_nhds (fun x => (hU x).mem_nhds (hx x))
    let : Encodable s := hs.toEncodable
    have hall := ae_all_iff.mpr (fun x : s => hloc x)
    filter_upwards [hall] with y hy
    have hmem : y ∈ ⋃ x : s, U x := by
      rw [iUnion_subtype, hcover]
      exact mem_univ y
    obtain ⟨x, hx⟩ := mem_iUnion.mp hmem
    exact hy x hx
  have hall := ae_all_iff.mpr (fun n : ℕ => hsmall (1 / ((n : ℝ) + 1)) (by positivity))
  filter_upwards [hall] with x hx
  have hzero : |g x - ‖fderiv ℝ ψ (F x)‖| ≤ 0 := by
    have ht : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    exact ge_of_tendsto ht (Eventually.of_forall hx)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
end MeasureTheory
