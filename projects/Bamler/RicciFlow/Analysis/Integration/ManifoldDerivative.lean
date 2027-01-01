/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.DensityScore
import RicciFlow.Geometry.Manifold.ParameterDerivatives
/-! # First derivatives of compact manifold integrals -/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace MeasureTheory.SmoothIntegral
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
omit [IsManifold I ∞ M] in
private theorem chart_hasMFDerivAt {f : M → ℝ} {p : M}
    {L : E →L[ℝ] ℝ}
    (h : HasFDerivAt (fun z => f ((extChartAt I p).symm z)) L (extChartAt I p p)) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) f p L := by
  have hc : ContinuousAt f p := by
    have hh := h.continuousAt.comp (continuousAt_extChartAt (I := I) p)
    have he : (fun x => f ((extChartAt I p).symm (extChartAt I p x))) =ᶠ[𝓝 p] f := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) p] with x hx
      rw [(extChartAt I p).left_inv hx]
    simpa only [(extChartAt I p).left_inv (mem_extChartAt_source p)] using
      hh.congr_of_eventuallyEq he.symm
  refine ⟨hc, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps, I.range_eq_univ]
  convert! h.hasFDerivWithinAt using 1

private theorem integrand_chart_regularities (k : M → N → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry k)) (p : M) :
    ContinuousOn (fun z : E × N => k ((extChartAt I p).symm z.1) z.2)
      ((extChartAt I p).target ×ˢ univ) ∧
    ContinuousOn (fun z : E × N =>
      fderiv ℝ (fun w => k ((extChartAt I p).symm w) z.2) z.1)
      ((extChartAt I p).target ×ˢ univ) ∧
    ∀ z ∈ (extChartAt I p).target, ∀ y,
      DifferentiableAt ℝ (fun w => k ((extChartAt I p).symm w) y) z := by
  have hc : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) 1
      (fun z : E × N => k ((extChartAt I p).symm z.1) z.2)
      ((extChartAt I p).target ×ˢ univ) := by
    exact hk.comp_contMDiffOn (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
      (fun _ hz => hz.1)).prodMk contMDiffOn_snd)
  refine ⟨hc.continuousOn, ?_, ?_⟩
  · intro z hz
    have ha := hc.contMDiffAt ((isOpen_extChartAt_target p).prod isOpen_univ |>.mem_nhds hz)
    exact (ha.fderiv_fst (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  · intro z hz y
    have hs : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x => k x y) :=
      hk.comp (contMDiff_id.prodMk contMDiff_const)
    exact ((hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn.contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by norm_num)


variable [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]

/-- First-order differentiation of an actual fixed-measure compact manifold
integral. Joint C1 regularity supplies the actual derivative and integrability. -/
theorem mfderiv_integral_of_contMDiff
    (μ : Measure N) [IsFiniteMeasure μ] (k : M → N → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry k))
    (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun z => ∫ y, k z y ∂μ) x v =
      ∫ y, mfderiv I 𝓘(ℝ, ℝ) (fun z => k z y) x v ∂μ := by
  obtain ⟨hc,hD,hd⟩ := integrand_chart_regularities k hk x
  have hi := hasFDerivAt_density_average μ (isOpen_extChartAt_target x)
    (fun z y => k ((extChartAt I x).symm z) y) hc hD hd
    (fun _ => 1) continuous_const (mem_extChartAt_target x)
  simp only [one_mul,one_smul] at hi
  have hm := chart_hasMFDerivAt (I := I) (f := fun z => ∫ y, k z y ∂μ) hi
  have hDi : Integrable (fun y => fderiv ℝ (fun z => k ((extChartAt I x).symm z) y)
      (extChartAt I x x)) μ :=
    (hD.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨mem_extChartAt_target x,mem_univ y⟩)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hm.mfderiv]
  apply (ContinuousLinearMap.integral_apply hDi v).trans
  apply integral_congr_ae
  filter_upwards with y
  have hh := chart_hasMFDerivAt (I := I) (f := fun z => k z y)
    (hd _ (mem_extChartAt_target x) y).hasFDerivAt
  rw [hh.mfderiv]
  rfl
end MeasureTheory.SmoothIntegral
