/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlope
import CheegerColdingNaber.MeasureTheory.LocalizedSlopeGluingEnergy
import CheegerColdingNaber.Topology.MetricSpace.LipschitzBallCollar
import CheegerColdingNaber.MeasureTheory.InteriorMassExhaustion
import DifferentialGeometry.Analysis.Integration.L2Convergence

/-! Boundary lower bounds for all relaxed compactly supported L2 perturbations. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A boundary-competitor lower bound for a unit-Lipschitz reference survives
relaxation. The collar error vanishes by full open-ball mass and strong L2
convergence; no energy convergence of the actual slopes is assumed. -/
theorem le_energy_relaxedSlope_of_ae_boundary_lower_bound
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X) {R : ℝ} (hR : 0 < R)
    (hmass : μ (ball p R) = 1) {H : X → ℝ} (hH : LipschitzWith 1 H)
    {r₀ : ℝ} (hr₀ : r₀ < R) {c : ℝ}
    (hlower : ∀ (V : X → ℝ) (A : ℝ≥0), LipschitzWith A V →
      ∀ s : ℝ, 0 < s → s < R → (∀ x, s ≤ dist x p → V x = H x) →
        c ≤ ∫ x, (pointwiseLipschitz V x).toReal ^ 2 ∂μ)
    {f g : Lp ℝ 2 μ}
    (hboundary : ∀ᵐ x ∂μ, r₀ ≤ dist x p → f x = H x)
    (hrel : IsRelaxedSlope μ f g) :
    c ≤ ∫ x, g x ^ 2 ∂μ := by
  obtain ⟨u, v, F, A, hF, hfu, hFv, hu, hv⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hrel
  have hFmem (i : ℕ) : MemLp (F i) 2 μ := (memLp_congr_ae (hfu i)).mpr (Lp.memLp (u i))
  have hscalar : Tendsto (fun i => eLpNorm (fun x => F i x - f x) 2 μ) atTop (𝓝 0) := by
    have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u f).mp hu
    convert hh using 1
    funext i
    apply eLpNorm_congr_ae
    exact (hfu i).mono fun x hx => by simp only [Pi.sub_apply, hx]
  have herror : Tendsto (fun i => ∫ x, (F i x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hh := DifferentialGeometry.Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two
      (f := fun i x => F i x - f x) (fun i => (hFmem i).sub (Lp.memLp f))
      (MemLp.zero : MemLp (fun _ : X => (0 : ℝ)) 2 μ)
      (by simpa only [Pi.zero_apply, sub_zero] using hscalar)
    simpa only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), integral_zero] using hh
  have henergy := DifferentialGeometry.Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two
    (fun i => Lp.memLp (v i)) (Lp.memLp g)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' v g).mp hv)
  have hbound (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
      c ≤ (1 + ε) * ((∫ x, g x ^ 2 ∂μ) + δ) := by
    obtain ⟨t₀, ht₀, ht₀R, htmass₀⟩ := exists_smaller_closedBall_compl_real_lt μ p hR hδ hmass
    obtain ⟨t, hrt, htR⟩ := exists_between (max_lt ht₀R hr₀)
    have ht : 0 < t := ht₀.trans ((le_max_left t₀ r₀).trans_lt hrt)
    have hr₀t : r₀ < t := (le_max_right t₀ r₀).trans_lt hrt
    have htmass : μ.real (closedBall p t)ᶜ < δ :=
      (measureReal_mono (compl_subset_compl.mpr
        (closedBall_subset_closedBall ((le_max_left t₀ r₀).trans hrt.le)))).trans_lt htmass₀
    obtain ⟨s, hts, hsR⟩ := exists_between htR
    obtain ⟨χ, D, hχ, hχ01, hχcore, hχout⟩ := exists_lipschitz_ball_collar p hts
    have hi (i : ℕ) : c ≤
        (1 + ε) * ((∫ x, v i x ^ 2 ∂μ) + δ) +
          ((1 + ε⁻¹) * (D : ℝ) ^ 2) * (∫ x, (F i x - f x) ^ 2 ∂μ) := by
      obtain ⟨C, hmix⟩ := exists_lipschitz_cutoff_mix (hF i) hH hχ hχ01
      have hl := hlower _ C hmix s (ht.trans hts) hsR (fun x hx => by
        simp only [hχout x hx, zero_mul, add_zero])
      apply hl.trans
      have hχlocal (x : X) (hx : x ∈ closedBall p r₀) :
          ∀ᶠ y in 𝓝 x, χ y = 1 := by
        have hxt : x ∈ ball p t := hx.trans_lt hr₀t
        filter_upwards [isOpen_ball.mem_nhds hxt] with y hy
        exact hχcore y (show dist y p ≤ t from (show dist y p < t from hy).le)
      apply (integral_pointwiseLipschitz_cutoff_mix_le_localized μ (hF i) hH hχ hχ01
        measurableSet_closedBall hχcore measurableSet_closedBall hχlocal hε).trans
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add _ htmass.le
        apply integral_mono_ae ((hF i).memLp_pointwiseLipschitz_toReal.integrable_sq)
          ((Lp.memLp (v i)).integrable_sq)
        exact (hFv i).mono fun x hx => pow_le_pow_left₀ ENNReal.toReal_nonneg hx 2
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        have heq : (∫ x in (closedBall p r₀)ᶜ, (F i x - H x) ^ 2 ∂μ) =
            ∫ x in (closedBall p r₀)ᶜ, (F i x - f x) ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hboundary,
            ae_restrict_mem measurableSet_closedBall.compl] with x hx hxout
          have hh : r₀ ≤ dist x p := (lt_of_not_ge (show ¬dist x p ≤ r₀ from hxout)).le
          rw [hx hh]
        rw [heq]
        exact setIntegral_le_integral ((hFmem i).sub (Lp.memLp f)).integrable_sq
          (Eventually.of_forall fun x => sq_nonneg _)
    have hh := ge_of_tendsto
      (((henergy.add_const δ).const_mul (1 + ε)).add
        (herror.const_mul ((1 + ε⁻¹) * (D : ℝ) ^ 2))) (Eventually.of_forall hi)
    simpa only [mul_zero, add_zero] using hh
  have hεbound (ε : ℝ) (hε : 0 < ε) : c ≤ (1 + ε) * (∫ x, g x ^ 2 ∂μ) := by
    have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    have hh := ge_of_tendsto
      (((tendsto_const_nhds (x := ∫ x, g x ^ 2 ∂μ)).add
        (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0))).const_mul (1 + ε))
      (hδpos.mono fun δ hδ => hbound ε δ hε hδ)
    simpa only [add_zero] using hh
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hh := ge_of_tendsto
    (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)).const_add 1).mul_const
      (∫ x, g x ^ 2 ∂μ)) (hεpos.mono fun ε hε => hεbound ε hε)
  simpa only [add_zero, one_mul] using hh

end MeasureTheory
