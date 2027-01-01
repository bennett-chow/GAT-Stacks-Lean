/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelSlabProbability
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import RicciFlow.Analysis.Manifold.Coarea.GramDeterminant

/-!
# Probability data of the actual splitting gradient Gram

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Lem_transformation_estimates` (iii) and `eq_omega_k_a_def` use the same
conjugate kernel and original coordinates on a shorter closed negative band.
Only the Gram matrix is extended by zero; the coordinates retain their original
regularity domain. Every continuous matrix test has the actual normalized
iterated integral, including singular and empty Gram matrices.
-/

noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



/-- The actual original gradient Gram supplies canonical probability data for every
continuous matrix test on the closed eta band. -/
theorem splittingGram_probability_data :
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (b η : ℝ) (p : M), 0 < b → b ≤ η → η < 1 →
    IsEvolvingHeatKernel g (-(b⁻¹)) 0 K →
    MetricFamilyLocallySmoothOn g (-(b⁻¹)) 0 →
    ∀ (k : ℕ) (y : Fin k → ℝ → M → ℝ),
    (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc (-(b⁻¹)) (-b) ×ˢ univ)) →
    let L := η⁻¹ - η
    let μ := (slabVolume g (-(η⁻¹)) (-η)).withDensity
      (fun z => ENNReal.ofReal (K p 0 z.2 z.1 / (η⁻¹ - η)))
    let ν := fun t => conjugateKernelMeasure g K 0 p t
    let G : ℝ × M → Matrix (Fin k) (Fin k) ℝ := fun z i j => (g z.1).inner z.2
      (gradientFun (g z.1) (y i z.1) z.2) (gradientFun (g z.1) (y j z.1) z.2)
    let G₀ : ℝ × M → Matrix (Fin k) (Fin k) ℝ := (slab (M := M) (-(η⁻¹)) (-η)).indicator G
    0 < L ∧ ENNReal.ofReal L ≠ 0 ∧ ENNReal.ofReal L ≠ ⊤ ∧
    IsProbabilityMeasure μ ∧
    (∀ i j, Measurable (fun z => G₀ z i j)) ∧
    (∀ z, (G₀ z).PosSemidef) ∧
    (∀ t ∈ Icc (-(η⁻¹)) (-η), ∀ x, G₀ (t, x) = G (t, x)) ∧
    (∀ z i, G z i i = normGradSqFun (g z.1) (y i z.1) z.2) ∧
    (∀ Φ : Matrix (Fin k) (Fin k) ℝ → ℝ, Continuous Φ →
      Integrable (fun z => Φ (G₀ z)) μ ∧
      (∀ t ∈ Icc (-(η⁻¹)) (-η), Integrable (fun x => Φ (G (t, x))) (ν t)) ∧
      IntervalIntegrable (fun t => ∫ x, Φ (G (t, x)) ∂ν t)
        volume (-(η⁻¹)) (-η) ∧
      (∫ z, Φ (G₀ z) ∂μ) = L⁻¹ *
        ∫ t in (-(η⁻¹))..(-η), ∫ x, Φ (G (t, x)) ∂ν t) := by
  intro g K b η p hb hbη hη hK hg k y hy
  classical
  let L := η⁻¹ - η
  let μ := (slabVolume g (-(η⁻¹)) (-η)).withDensity
    (fun z => ENNReal.ofReal (K p 0 z.2 z.1 / L))
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let G : ℝ × M → Matrix (Fin k) (Fin k) ℝ := fun z i j => (g z.1).inner z.2
    (gradientFun (g z.1) (y i z.1) z.2) (gradientFun (g z.1) (y j z.1) z.2)
  let G₀ : ℝ × M → Matrix (Fin k) (Fin k) ℝ := (slab (M := M) (-(η⁻¹)) (-η)).indicator G
  have hη₀ : 0 < η := hb.trans_le hbη
  have hL : 0 < L := sub_pos.mpr (hη.trans ((one_lt_inv₀ hη₀).mpr hη))
  have hsd : -(η⁻¹) < -η := by linarith
  have has : -(b⁻¹) ≤ -(η⁻¹) := neg_le_neg (inv_anti₀ hb hbη)
  have hband : Icc (-(η⁻¹)) (-η) ⊆ Icc (-(b⁻¹)) (-b) :=
    Icc_subset_Icc has (neg_le_neg hbη)
  have hphysical : Icc (-(η⁻¹)) (-η) ⊆ Icc (-(b⁻¹)) 0 :=
    Icc_subset_Icc has (neg_nonpos.mpr hη₀.le)
  have hlen : -η - -(η⁻¹) = L := by dsimp [L]; ring
  have hdata := conjugateSlab_probability_integrals g K (-(b⁻¹)) 0 (-(η⁻¹)) (-η) 0 p
    hK hg has hsd (neg_neg_of_pos hη₀) le_rfl
  dsimp only at hdata
  simp only [normalizedConjugateSlabMeasure, hlen] at hdata
  change 0 < L ∧ ENNReal.ofReal L ≠ 0 ∧ ENNReal.ofReal L ≠ ⊤ ∧
    IsProbabilityMeasure μ ∧ (∀ i j, Measurable (fun z => G₀ z i j)) ∧
    (∀ z, (G₀ z).PosSemidef) ∧
    (∀ t ∈ Icc (-(η⁻¹)) (-η), ∀ x, G₀ (t, x) = G (t, x)) ∧
    (∀ z i, G z i i = normGradSqFun (g z.1) (y i z.1) z.2) ∧ _
  have hmetric := hg.contMDiffOn.mono (prod_mono hphysical Subset.rfl)
  have hGc : ContinuousOn G (slab (M := M) (-(η⁻¹)) (-η)) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact gradient_pairing_continuousOn_family g hmetric (y i) (y j)
      ((hy i).mono (prod_mono hband Subset.rfl))
      ((hy j).mono (prod_mono hband Subset.rfl))
  have heq (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) (x : M) :
      G₀ (t, x) = G (t, x) := indicator_of_mem (s := slab (M := M) (-(η⁻¹)) (-η)) ⟨ht, mem_univ x⟩ G
  have hG₀c : ContinuousOn G₀ (slab (M := M) (-(η⁻¹)) (-η)) :=
    hGc.congr (fun z hz => heq z.1 hz.1 z.2)
  have hG₀m (i j : Fin k) : Measurable (fun z => G₀ z i j) := by
    have hc : ContinuousOn (fun z => G z i j)
        (slab (M := M) (-(η⁻¹)) (-η)) :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hGc)
    have hm : Measurable ((slab (M := M) (-(η⁻¹)) (-η)).indicator
        (fun z => G z i j)) := hc.measurable_piecewise continuousOn_const
      (measurableSet_Icc.prod MeasurableSet.univ)
    convert hm using 1
    funext z
    by_cases hz : z ∈ slab (M := M) (-(η⁻¹)) (-η)
    · rw [show G₀ z = G z from indicator_of_mem hz G, indicator_of_mem hz]
    · rw [show G₀ z = 0 from indicator_of_notMem hz G, indicator_of_notMem hz]
      rfl
  refine ⟨hL, hdata.2.1, hdata.2.2.1, hdata.2.2.2.2.1, hG₀m, ?_, heq, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ slab (M := M) (-(η⁻¹)) (-η)
    · rw [show G₀ z = G z from indicator_of_mem hz G]
      exact RicciFlow.Analysis.Manifold.Coarea.posSemidef_bilin_gram
        ((g z.1).inner z.2).toBilinForm ((g z.1).symm z.2)
        (metric_inner_self_nonneg (g z.1) z.2)
        (fun i => gradientFun (g z.1) (y i z.1) z.2)
    · rw [show G₀ z = 0 from indicator_of_notMem hz G]
      exact Matrix.PosSemidef.zero
  · intro z i
    rfl
  · intro Φ hΦ
    have hFc : ContinuousOn (fun z => Φ (G z))
        (slab (M := M) (-(η⁻¹)) (-η)) := hΦ.comp_continuousOn hGc
    have hF₀c : ContinuousOn (fun z => Φ (G₀ z))
        (slab (M := M) (-(η⁻¹)) (-η)) := hΦ.comp_continuousOn hG₀c
    have hFi : Integrable (fun z => Φ (G z)) μ :=
      (hdata.2.2.2.2.2.2.2.2.2.2 _ hFc).2
    have hF₀i : Integrable (fun z => Φ (G₀ z)) μ :=
      (hdata.2.2.2.2.2.2.2.2.2.2 _ hF₀c).2
    have htime := hK.continuousOn_conjugate_moving_integral hg
      (neg_neg_of_pos (inv_pos.mpr hb)) le_rfl p hphysical
      (fun t x => Φ (G (t, x))) hFc
    refine ⟨hF₀i, ?_, htime.intervalIntegrable_of_Icc hsd.le, ?_⟩
    · intro t ht
      let := hK.isProbabilityMeasure_conjugate (hphysical ht).1 (hphysical ht).2 le_rfl p
      exact (continuousOn_univ.mp (hFc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨ht, mem_univ _⟩))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · have hmem : ∀ᵐ z ∂μ, z ∈ slab (M := M) (-(η⁻¹)) (-η) := by
        rw [ae_iff]
        exact hdata.2.2.2.2.2.1
      have hsame : (fun z => Φ (G₀ z)) =ᵐ[μ] (fun z => Φ (G z)) := by
        filter_upwards [hmem] with z hz
        rw [heq z.1 hz.1 z.2]
      rw [integral_congr_ae hsame]
      have hi := (hdata.2.2.2.2.2.2.2.2.2.1 _ hFi).2.2
      simpa only [slabTime, intervalIntegral.integral_of_le hsd.le,
        integral_Icc_eq_integral_Ioc] using hi

end RicciFlow.Bamler.Structure
