/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinSmooth
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Analysis.Integration.Measure.Conformal
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Cutting off the volume rate of a time-dependent Riemannian metric

Conformal rescaling relative to a fixed reference density retains a prescribed
fraction of the logarithmic volume rate, including at both endpoints. -/

noncomputable section
open Set Bundle Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Conformal exponent retaining the indicated fraction of the log density. -/
def volumeRateCutoffExponent (q g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => ((χ x - 1) / (Module.finrank ℝ E : ℝ)) * Real.log (riemannianVolumeDensity q g x),
    ((χ.contMDiff.sub contMDiff_const).div_const _).mul (fun x =>
      (Real.contDiffAt_log.mpr (riemannianVolumeDensity_pos q g x).ne').comp_contMDiffAt
        (riemannianVolumeDensity_contMDiff q g x))⟩

/-- The metric with localized logarithmic volume variation. -/
def volumeRateCutoff (q g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) : SmoothRiemannianMetric I M :=
  conformalMetric g (volumeRateCutoffExponent q g χ)

/-- On the region where the cutoff equals one, the metric itself is unchanged. -/
theorem volumeRateCutoff_inner_of_eq_one (q g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) {x : M} (hx : χ x = 1) (v w : TangentSpace I x) :
    (volumeRateCutoff q g χ).inner x v w = g.inner x v w := by
  change Real.exp (2 * (((χ x - 1) / _) * _)) * _ = _
  rw [hx]
  simp

/-- The new density is the prescribed fractional power of the old density. -/
theorem log_volumeDensity_volumeRateCutoff (hn : 0 < Module.finrank ℝ E)
    (q g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯) (x : M) :
    Real.log (riemannianVolumeDensity q (volumeRateCutoff q g χ) x) =
      χ x * Real.log (riemannianVolumeDensity q g x) := by
  have hxd := mem_chart_source H x
  rw [← riemannianVolumeDensity_mul q g (volumeRateCutoff q g χ) x,
    Real.log_mul (riemannianVolumeDensity_pos _ _ _).ne'
      (riemannianVolumeDensity_pos _ _ _).ne',
    riemannianVolumeDensity_apply_of_mem_chart_source g _ x hxd,
    volumeRateCutoff,chartDensity_conformalMetric]
  rw [mul_div_cancel_right₀ _ (chartDensity_pos _ _ hxd).ne',Real.log_exp]
  change _ + _ * (((χ x - 1) / (Module.finrank ℝ E : ℝ)) * _) = _
  have hdim : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

private theorem joint_volumeRateCutoff_exponent (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    (hg : LocallySmoothOn g univ) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => volumeRateCutoffExponent q (g p.1) χ p.2) := by
  have hd := riemannianVolumeDensity_family_contMDiffOn q g isOpen_univ
    (chartGramMatrix_joint_contMDiffOn g univ hg.contMDiffOn)
  rw [univ_prod_univ,contMDiffOn_univ] at hd
  have hl : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => Real.log (riemannianVolumeDensity q (g p.1) p.2)) := by
    intro p
    exact (Real.contDiffAt_log.mpr (riemannianVolumeDensity_pos q (g p.1) p.2).ne').contMDiffAt.comp
      p (hd p)
  exact (((χ.contMDiff.comp contMDiff_snd).sub contMDiff_const).div_const _).mul hl

/-- The same cutoff works across every time of a globally smooth metric family. -/
theorem locallySmoothOn_volumeRateCutoff (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    (hg : LocallySmoothOn g univ) :
    LocallySmoothOn (fun t => volumeRateCutoff q (g t) χ) univ := by
  have he := joint_volumeRateCutoff_exponent q g χ hg
  have hc := metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => volumeRateCutoff q (g t) χ) univ (fun α i j => by
      have hgram := chartGramMatrix_joint_contMDiffOn g univ hg.contMDiffOn α i j
      have he' : ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M => Real.exp (2 * volumeRateCutoffExponent q (g p.1) χ p.2))
          (univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
        (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul he)).contMDiffOn
      exact (he'.mul hgram).congr (fun p _ => by
        simp [volumeRateCutoff]))
  intro p _
  refine ⟨univ,univ_mem,fun z => (volumeRateCutoff q (g z.1) χ).inner z.2,?_,fun _ _ _ => rfl⟩
  simpa only [univ_prod_univ] using hc

private theorem hasDerivAt_logVolumeDensity_volumeRateWithin
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : LocallySmoothOn g univ) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (x : M) :
    HasDerivAt (fun r => Real.log (riemannianVolumeDensity q (g r) x))
      (volumeRateWithin g a b t x) t := by
  have hd := hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn q isOpen_univ
    (chartGramMatrix_joint_contMDiffOn g univ hg.contMDiffOn) (mem_univ t) x
  have hp := (riemannianVolumeDensity_pos q (g t) x).ne'
  have hl := hd.log hp
  rw [volumeRateWithin_eq_half_trace_of_smooth_collar g isOpen_univ hg.contMDiffOn hab
    (subset_univ _) ht x]
  simpa only [mul_div_cancel_right₀ _ hp] using hl

/-- The actual within-slab volume rate is multiplied pointwise by the cutoff. -/
theorem volumeRateWithin_volumeRateCutoff (hn : 0 < Module.finrank ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hg : LocallySmoothOn g univ)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (x : M) :
    volumeRateWithin (fun r => volumeRateCutoff q (g r) χ) a b t x =
      χ x * volumeRateWithin g a b t x := by
  have h₁ := hasDerivAt_logVolumeDensity_volumeRateWithin q _
    (locallySmoothOn_volumeRateCutoff q g χ hg) hab ht x
  have h₂ := (hasDerivAt_logVolumeDensity_volumeRateWithin q g hg hab ht x).const_mul (χ x)
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall (fun r => log_volumeDensity_volumeRateCutoff hn q (g r) χ x)))

end RicciFlow.Geometry.Metric.Family
