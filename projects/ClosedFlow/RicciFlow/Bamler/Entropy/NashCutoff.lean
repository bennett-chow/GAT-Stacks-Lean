/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.TerminalPerelman
import RicciFlow.Bamler.Entropy.NashBasepoint
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.RegularizedSquareLimit

/-!
# Pointed Nash entropy tested against a smooth square

The actual terminal-density entropy comparison applies to positive
regularizations of a smooth square. Removing the regularizer gives a
weighted pointed-entropy estimate for signed smooth functions with positive
square mass, including functions with zeros. The reference time and kernel
are unchanged. The scalar integral is retained over the whole manifold.

This is the smooth cutoff step in Bamler I, arXiv:2008.07093v3, `Thm_NLC`.
Lipschitz distance cutoffs and the final volume estimate are separate steps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same kernel's original-reference Nash entropy tested against a
smooth square. The function may change sign and vanish. Only its positive
square mass is assumed; normalization, positive approximating densities,
and all evolved-density laws are produced from the actual geometry. -/
theorem pointedNashEntropy_square_average_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hδ : 0 < δ) (ha : a ≤ t - δ) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hmass : 0 < ∫ x, h x ^ 2 ∂sliceVolume S.family.metric t) :
    let μ := sliceVolume S.family.metric t
    let m := ∫ x, h x ^ 2 ∂μ
    (2 / m) * (∫ x, pointedNashEntropy S.family.metric K (t - δ) t x * h x ^ 2 ∂μ) -
        (Module.finrank ℝ E : ℝ) * Real.log 2 ≤
      (4 * δ / m) * (∫ x, normGradSqFun (S.family.metric t) h x ∂μ) +
        (δ / m) * (∫ x, metricScalarAt (S.family.metric t) x * h x ^ 2 ∂μ) -
        (2 / m) * (∫ x, h x ^ 2 * Real.log (h x ^ 2) ∂μ) +
        2 * Real.log m -
        (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi * δ) -
        3 * (Module.finrank ℝ E : ℝ) / 2 := by
  let μ := sliceVolume S.family.metric t
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (S.family.metric t)
  have hex : ∃ x, 0 < h x ^ 2 := by
    by_contra! hzero
    exact (not_lt_of_ge (integral_nonpos hzero)) hmass
  let : Nonempty M := ⟨hex.choose⟩
  let c : ℝ → ℝ := fun ε => ∫ x, h x ^ 2 + ε ∂μ
  let w := pointedNashEntropy S.family.metric K (t - δ) t
  have hw : Continuous w :=
    (pointedNashEntropy_contMDiff hK ha (by linarith) htb).continuous
  have hq : Continuous (fun p : ℝ × M => h p.2 ^ 2 + p.1) :=
    ((hh.continuous.comp continuous_snd).pow 2).add continuous_fst
  have hc : Continuous c := continuous_integral_of_compact hq
  have hc0 : c 0 ≠ 0 := by simpa only [c, add_zero] using hmass.ne'
  have hJ : Continuous (fun ε : ℝ => ∫ x, w x * (h x ^ 2 + ε) ∂μ) :=
    continuous_integral_of_compact ((hw.comp continuous_snd).mul hq)
  have hleft : Tendsto
      (fun ε => 2 * ((∫ x, w x * (h x ^ 2 + ε) ∂μ) / c ε) -
        (Module.finrank ℝ E : ℝ) * Real.log 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 / (∫ x, h x ^ 2 ∂μ)) * (∫ x, w x * h x ^ 2 ∂μ) -
        (Module.finrank ℝ E : ℝ) * Real.log 2)) := by
    have he : ContinuousAt
        (fun ε => 2 * ((∫ x, w x * (h x ^ 2 + ε) ∂μ) / c ε) -
          (Module.finrank ℝ E : ℝ) * Real.log 2) (0 : ℝ) :=
      (continuousAt_const.mul
        (hJ.continuousAt.div hc.continuousAt hc0)).sub continuousAt_const
    have he' := he.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    convert he' using 1
    simp only [c, add_zero]
    congr 1
    ring
  have hright := (tendsto_regularized_square_entropy_majorant
    (S.family.metric t) δ hh.continuous hmass).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi : Integrable (fun x => h x ^ 2) μ :=
    (hh.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiq : Integrable (fun x => h x ^ 2 + ε) μ := hi.add (integrable_const ε)
  have hcp : 0 < c ε := hmass.trans_le
    (integral_mono hi hiq (fun x => le_add_of_nonneg_right hε.le))
  let v : M → ℝ := fun x => (h x ^ 2 + ε) / c ε
  have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := ((hh.pow 2).add contMDiff_const).div_const _
  have hvp (x : M) : 0 < v x :=
    div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hε) hcp
  have hvunit : (∫ x, v x ∂μ) = 1 := by
    rw [show v = fun x => (h x ^ 2 + ε) / c ε from rfl, integral_div, div_self hcp.ne']
  have hb := (average_pointedNashEntropy_le_terminal_W_add_N S hS hK hg hflow hcarrier
    hδ ha htb hv hvp hvunit).trans
      (regularized_square_W_add_N_le (S.family.metric t) hδ hε hh)
  have heq :
      (∫ x, w x * v x ∂μ) = (∫ x, w x * (h x ^ 2 + ε) ∂μ) / c ε := by
    simp only [v, ← mul_div_assoc, integral_div]
  change 2 * (∫ x, w x * v x ∂μ) - _ ≤ _ at hb
  rw [heq] at hb
  exact hb

end RicciFlow.Bamler.Entropy
