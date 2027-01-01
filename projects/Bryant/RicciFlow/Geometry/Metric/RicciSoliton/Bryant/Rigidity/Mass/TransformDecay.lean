/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.JetGrowth
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.RadialDecay

/-! # Transport of exponential shell errors to rapidly decreasing Cartesian errors -/

open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
namespace BryantBlueprint

/-- Uniformly over the exterior, every original shell derivative becomes smaller than
any inverse power of the new Euclidean radius, before differentiating the coordinate change. -/
theorem ShellJetDecay.along_radius {g : Euc 4 → ℝ} (hg : ShellJetDecay g)
    {ψ : Euc 4 → Euc 4} {ρ : ℝ → ℝ}
    (hpos : ∀ᶠ s in atTop, 0 < ρ s) (hlog : Tendsto (fun s => Real.log (ρ s) / s) atTop (𝓝 0))
    (hψ : Tendsto (fun x => ‖ψ x‖) (comap (norm : Euc 4 → ℝ) atTop) atTop)
    (hinv : ∀ᶠ x in comap (norm : Euc 4 → ℝ) atTop, ρ ‖ψ x‖ = ‖x‖) (n N : ℕ) :
    ∀ᶠ x in comap (norm : Euc 4 → ℝ) atTop, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j g (ψ x)‖ ≤ 1 / ‖x‖ ^ N := by
  obtain ⟨C, hC, b, hb, S, hS⟩ := hg n
  have he : ExpSmall (fun s => C * Real.exp (-b * s)) :=
    ⟨C, hC, b, hb, .of_forall fun s => (abs_of_pos (mul_pos hC (Real.exp_pos _))).le⟩
  have hlim := (he.tendsto_weighted_radius hpos hlog 0 N).comp hψ
  have hnorm : Tendsto (norm : Euc 4 → ℝ) (comap norm atTop) atTop := tendsto_comap
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one), hinv,
    hψ.eventually (eventually_gt_atTop S), hnorm.eventually (eventually_gt_atTop 0)]
    with x hr hρ hx hx'
  intro j hj
  change ρ ‖ψ x‖ ^ N * (‖ψ x‖ ^ 0 * (C * Real.exp (-b * ‖ψ x‖))) < 1 at hr
  rw [hρ, pow_zero, one_mul, mul_comm] at hr
  exact (hS _ hx j hj).trans ((le_div_iff₀ (pow_pos hx' _)).mpr hr.le)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Agreement outside a ball identifies all derivatives on a possibly smaller exterior. -/
theorem eventuallyEq_jet_of_eq_at_infty {f g : E → F}
    (h : f =ᶠ[comap (norm : E → ℝ) atTop] g) (j : ℕ) :
    iteratedFDeriv ℝ j f =ᶠ[comap (norm : E → ℝ) atTop] iteratedFDeriv ℝ j g := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.mp h)
  have hnorm : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  filter_upwards [hnorm.eventually (eventually_gt_atTop S)] with x hx
  have hloc : f =ᶠ[𝓝 x] g := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hS ‖y‖ hy.le y rfl
  exact (hloc.iteratedFDeriv ℝ j).self_of_nhds

/-- Off-chart extensions leave the decay estimate unchanged. -/
theorem RapidJetDecay.congr {f g : E → F} (hf : RapidJetDecay f)
    (h : f =ᶠ[comap (norm : E → ℝ) atTop] g) : RapidJetDecay g := by
  intro n N
  apply (hf n N).congr'
  filter_upwards [eventuallyEq_jet_of_eq_at_infty h n] with x hx
  rw [hx]

/-- A finite Cartesian component sum of rapidly decaying smooth errors has rapid decay. -/
theorem rapidJetDecay_sum {ι : Type*} (I : Finset ι) {f : ι → E → F}
    {U : Set E} (hU : IsOpen U) (hU_tail : U ∈ comap (norm : E → ℝ) atTop)
    (hs : ∀ i ∈ I, ContDiffOn ℝ ∞ (f i) U) (h : ∀ i ∈ I, RapidJetDecay (f i)) :
    RapidJetDecay (fun x => ∑ i ∈ I, f i x) := by
  intro n N
  have hlim := tendsto_finsetSum I (fun i hi => h i hi n N)
  simp only [Finset.sum_const_zero] at hlim
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ hlim
  filter_upwards [hU_tail] with x hx
  have hh (i) (hi : i ∈ I) : ContDiffAt ℝ n (f i) x :=
    ((hs i hi).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply hh, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg x) _)

/-- Applying a fixed continuous linear map preserves polynomial jet bounds. -/
theorem PolynomialJetGrowth.comp_linear_left {U : Set E} {f : E → F}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    (hU : IsOpen U) (hU_tail : U ∈ comap (norm : E → ℝ) atTop)
    (hf : ContDiffOn ℝ ∞ f U) (h : PolynomialJetGrowth f) : PolynomialJetGrowth (L ∘ f) := by
  intro n
  obtain ⟨m, hm⟩ := h n
  refine ⟨m + 1, ?_⟩
  have hN : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  filter_upwards [hm, hU_tail, hN.eventually (eventually_ge_atTop ‖L‖)] with x hx hxin hxL
  intro j hj
  apply (L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hU.mem_nhds hxin))
    (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  rw [pow_succ, mul_comm]
  exact mul_le_mul (hx j hj) hxL (norm_nonneg _) (by positivity)

end BryantBlueprint
