/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParameterDerivativesWithin
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Actual within-time derivatives of compact sample integrals -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis
variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
/-- Differentiate the actual Bochner integral within a compact convex time set.
Uniform domination and integrability are derived from joint smoothness and compactness. -/
theorem hasDerivWithinAt_integral_of_contMDiffOn
    (μ : Measure M) [IsFiniteMeasure μ] {J : Set ℝ}
    (hJc : IsCompact J) (hJv : Convex ℝ J) (hJd : UniqueDiffOn ℝ J)
    (f : ℝ × M → V)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ f (J ×ˢ univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    HasDerivWithinAt (fun t => ∫ x, f (t,x) ∂μ)
      (∫ x, derivWithin (fun s => f (s,x)) J t₀ ∂μ) J t₀ := by
  let Fd : ℝ × M → V := fun p => derivWithin (fun r => f (r,p.2)) J p.1
  have hf_cont := hf.continuousOn
  have hFd_joint := contMDiffOn_derivWithin_time hJd hf
  have hFd_cont : ContinuousOn Fd (J ×ˢ univ) := hFd_joint.continuousOn
  obtain ⟨C,hC⟩ := (hJc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn hFd_cont
  have hfiber_deriv : ∀ x : M, ∀ y ∈ J,
      HasDerivWithinAt (fun u => f (u,x)) (Fd (y,x)) J y := by
    intro x y hy
    have hcd : ContDiffOn ℝ ∞ (fun u => f (u,x)) J :=
      (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun u hu => ⟨hu,mem_univ x⟩)).contDiffOn
    exact (hcd.differentiableOn (by simp) y hy).hasDerivWithinAt
  have hfiber : ∀ x : M, HasDerivWithinAt (fun u => f (u,x)) (Fd (t₀,x)) J t₀ :=
    fun x => hfiber_deriv x t₀ ht₀
  have hbound : ∀ x : M, ∀ t ∈ J, ‖f (t,x) - f (t₀,x)‖ ≤ C * ‖t-t₀‖ := by
    intro x t ht
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => hfiber_deriv x y hy) (fun y hy => ?_) hJv ht₀ ht
    exact hC (y,x) ⟨hy,mem_univ x⟩
  have hf_slice_cont : ∀ t ∈ J, Continuous (fun x : M => f (t,x)) := by
    intro t ht
    have harg : ContinuousOn (fun x : M => (t,x)) (univ : Set M) := by fun_prop
    exact continuousOn_univ.mp (hf_cont.comp harg (fun x _ => ⟨ht,mem_univ x⟩))
  have hf_int : ∀ t ∈ J, Integrable (fun x : M => f (t,x)) μ := by
    intro t ht
    exact (hf_slice_cont t ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let G : ℝ → V := fun t => ∫ x, f (t,x) ∂μ
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ t : ℝ, t ∈ J \ {t₀} →
      slope G t₀ t = ∫ x, slope (fun u => f (u,x)) t₀ t ∂μ := by
    intro t ht
    rw [slope_def_module]
    change (t-t₀)⁻¹ • ((∫ x, f (t,x) ∂μ) - ∫ x, f (t₀,x) ∂μ) = _
    rw [← integral_sub (hf_int t ht.1) (hf_int t₀ ht₀), ← integral_smul]
    rfl
  have heq : (fun t => ∫ x, slope (fun u => f (u,x)) t₀ t ∂μ) =ᶠ[𝓝[J \ {t₀}] t₀]
      slope G t₀ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hslope_eq t ht).symm
  refine Filter.Tendsto.congr' heq ?_
  have hmeas : ∀ᶠ t in 𝓝[J \ {t₀}] t₀,
      AEStronglyMeasurable (fun x : M => slope (fun u => f (u,x)) t₀ t) μ := by
    refine eventually_nhdsWithin_of_forall (fun t ht => ?_)
    have hc : Continuous (fun x : M => slope (fun u => f (u,x)) t₀ t) := by
      simp only [slope_def_module]
      exact ((hf_slice_cont t ht.1).sub (hf_slice_cont t₀ ht₀)).const_smul _
    exact (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  have hbnd : ∀ᶠ t in 𝓝[J \ {t₀}] t₀,
      ∀ᵐ x ∂μ, ‖slope (fun u => f (u,x)) t₀ t‖ ≤ C := by
    refine eventually_nhdsWithin_of_forall (fun t ht => ?_)
    refine Filter.Eventually.of_forall (fun x => ?_)
    have htne : t ≠ t₀ := fun h => ht.2 (mem_singleton_iff.mpr h)
    have hpos : 0 < ‖t-t₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htne)
    rw [slope_def_module, norm_smul, norm_inv]
    rw [← div_eq_inv_mul, div_le_iff₀ hpos]
    exact hbound x t ht.1
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun t => slope (fun u => f (u,x)) t₀ t)
      (𝓝[J \ {t₀}] t₀) (𝓝 (Fd (t₀,x))) :=
    Eventually.of_forall (fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hfiber x))
  exact tendsto_integral_filter_of_dominated_convergence (bound := fun _ : M => C)
    hmeas hbnd (integrable_const C) hlim

/-- Differentiate within the closed slab at every positive gap, including its terminal time.
No regularity at the excluded lower diagonal is required. -/
theorem hasDerivWithinAt_integral_of_contMDiffOn_Ioc
    (μ : Measure M) [IsFiniteMeasure μ] {a b t : ℝ}
    (f : ℝ × M → V)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ f (Ioc a b ×ˢ univ))
    (hat : a < t) (htb : t ≤ b) :
    HasDerivWithinAt (fun r => ∫ x, f (r,x) ∂μ)
      (∫ x, derivWithin (fun r => f (r,x)) (Icc a b) t ∂μ) (Icc a b) t := by
  obtain ⟨c,hac,hct⟩ := exists_between hat
  have hcb : c < b := hct.trans_le htb
  have hsub : Icc c b ×ˢ (univ : Set M) ⊆ Ioc a b ×ˢ univ :=
    fun p hp => ⟨⟨hac.trans_le hp.1.1,hp.1.2⟩,hp.2⟩
  have hd := hasDerivWithinAt_integral_of_contMDiffOn μ isCompact_Icc
    (convex_Icc c b) (uniqueDiffOn_Icc hcb) f (hf.mono hsub) ⟨hct.le,htb⟩
  have hn : Icc c b ∈ 𝓝[Icc a b] t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hct),self_mem_nhdsWithin]
      with r hr hrab
    exact ⟨hr.le,hrab.2⟩
  have heq : Icc c b =ᶠ[𝓝 t] Icc a b := by
    filter_upwards [Ioi_mem_nhds hct] with r hr
    exact propext ⟨fun h => ⟨hac.trans_le h.1 |>.le,h.2⟩,fun h => ⟨hr.le,h.2⟩⟩
  apply (hd.mono_of_mem_nhdsWithin hn).congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  exact derivWithin_congr_set heq
end RicciFlow.Analysis
