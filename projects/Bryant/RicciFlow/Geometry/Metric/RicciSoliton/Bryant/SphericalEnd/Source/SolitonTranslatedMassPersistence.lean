/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MeanVariation
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoffTime

/-! # Forward persistence of earlier distinguished mass in a controlled source ball -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ChartCutoff
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SteadyTranslation
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Spatially fixed tests change by at most the uniform Laplacian bound times
the elapsed time under a genuine terminal-pole conjugate heat law. -/
theorem abs_mean_sub_mean_of_laplacian_bound {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {K : KernelFunction M} {a b s t T L : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (hst : s < t)
    (htT : t < T) (hTb : T ≤ b) (p : M) (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    (hΔ : ∀ v ∈ Ioo s t, ∀ x, |laplacian (LeviCivita (g v)) (g v) χ x| ≤ L) :
    |(∫ x, χ x ∂conjugateKernelMeasure g K T p t) -
      ∫ x, χ x ∂conjugateKernelMeasure g K T p s| ≤ L * (t-s) := by
  let ν := conjugateKernelMeasure g K T p
  let F := fun v => ∫ x, χ x ∂ν v
  let G := fun v => ∫ x, -laplacian (LeviCivita (g v)) (g v) χ x ∂ν v
  have hfc : ContinuousOn F (Icc s t) := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hst.trans htT)) hTb p (Icc_subset_Icc has htT.le) (fun _ => χ)
    (hχ.continuous.comp continuous_snd).continuousOn
  have hfd (v : ℝ) (hv : v ∈ Ioo s t) : HasDerivAt F (G v) v := by
    have h := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo
      (Ioo_subset_Ioo has htT.le) hv hTb p (ψ := fun _ => χ)
      (hχ.comp contMDiff_snd).contMDiffOn
    simpa only [deriv_const,zero_sub,sliceLaplacian] using h
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope F G hst hfc hfd
  let := hK.isProbabilityMeasure_conjugate (has.trans hv.1.le) (hv.2.trans htT).le hTb p
  have hG : |G v| ≤ L := by
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ _ : M, L ∂ν v := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const _) (Eventually.of_forall fun x => by simpa only [abs_neg] using hΔ v hv x)
      _ = L := by simp [ν]
  rw [hv',abs_div,abs_of_pos (sub_pos.mpr hst)] at hG
  exact (div_le_iff₀ (sub_pos.mpr hst)).mp hG

/-- A genuine original positive-mass event at an earlier time survives a short
forward displacement in a slightly enlarged ball. Both events use the spatial
labels of the later metric. The dimensional constants are uniform over manifolds. -/
theorem forward_mass_in_ball_of_curvature (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (A C₁ : ℝ) : ∃ L : ℝ, 0 < L ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] [CompactSpace M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
        {K : KernelFunction M} {a b s t T r : ℝ} (p z : M),
        IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b →
        RicciFlow.Geometry.IsRicciFlowOn g (Icc s t) → a ≤ s → s < t → t < T → T ≤ b →
        0 < r → t-s ≤ A*r^2 →
        (∀ v ∈ Icc s t, ∀ y, riemannianEDistOf (g t) z y < ENNReal.ofReal (2*r) →
          curvDerivNorm 0 (g v) y ≤ (r^2)⁻¹) →
        (∀ v ∈ Ioo s t, ∀ y, riemannianEDistOf (g t) z y < ENNReal.ofReal (r/2) →
          curvDerivNorm 1 (g v) y ≤ C₁ / (r^2 * Real.sqrt (v-s))) →
        letI : MeasurableSpace M := borel M
        let ν := conjugateKernelMeasure g K T p
        (ν s).real (riemannianBallOf (g t) z (r/4)) - L/r^2*(t-s) ≤
          (ν t).real (riemannianBallOf (g t) z (r/2)) := by
  obtain ⟨L,hL,hcut⟩ := exists_flowCutoff_of_curvature_bound.{u} E A C₁
  refine ⟨L,hL,?_⟩
  intro M _ _ _ _ _ g K a b s t T r p z hK hg hflow has hst htT hTb hr hgap hRm hDRm
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let ν := conjugateKernelMeasure g K T p
  let hs := hK.isProbabilityMeasure_conjugate has (hst.trans htT).le hTb p
  let ht := hK.isProbabilityMeasure_conjugate (has.trans hst.le) htT.le hTb p
  obtain ⟨χ,hχ,h01,hi,hsup,hΔ⟩ := hcut M g hflow z hst Subset.rfl hr hgap
    (isClosed_closure.isCompact) hRm hDRm
  have hm := abs_mean_sub_mean_of_laplacian_bound hK hg has hst htT hTb p χ hχ
    (fun v hv x => (hΔ v ⟨hv.1.le,hv.2.le⟩ x).2.1)
  let B (c : ℝ) := riemannianBallOf (g t) z c
  have hB (c : ℝ) : MeasurableSet (B c) :=
    (isOpen_lt (continuous_riemannianEDist (g t) z) continuous_const).measurableSet
  have hlow : (ν s).real (B (r/4)) ≤ ∫ x, χ x ∂ν s := by
    rw [← integral_indicator_one (hB _)]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator (hB _))
      (hχ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace χ))
    intro x
    by_cases hx : x ∈ B (r/4)
    · rw [indicator_of_mem hx,hi x hx]
    · rw [indicator_of_notMem hx]
      exact (h01 x).1
  have hupp : (∫ x, χ x ∂ν t) ≤ (ν t).real (B (r/2)) := by
    rw [← integral_indicator_one (hB _)]
    apply integral_mono (hχ.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace χ)) ((integrable_const (1 : ℝ)).indicator (hB _))
    intro x
    by_cases hx : x ∈ B (r/2)
    · rw [indicator_of_mem hx]
      exact (h01 x).2
    · rw [indicator_of_notMem hx]
      exact le_of_eq (image_eq_zero_of_notMem_tsupport (fun h => hx (hsup h)))
  change |(∫ x, χ x ∂ν t) - ∫ x, χ x ∂ν s| ≤ _ at hm
  exact (sub_le_iff_le_add.mpr (hlow.trans (by linarith only [(abs_le.mp hm).1]))).trans hupp

end BryantBlueprint.SteadyTranslation
