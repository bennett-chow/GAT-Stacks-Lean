/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityNormalization

/-! # Vanishing scalar selfsimilar error at the selected original Nash constant

The source scalar bracket and probability measure use the same actual closed
kernel. On every fixed negative band its L1 spacetime error tends to zero after
normalization by a convergent subsequence of the original unit Nash anchors.
This is the source side of Bamler III, arXiv v2, eq_soliton_eq_limit_2.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- No integrability or tail estimate is assumed: the actual almost-selfsimilar
L1 bound and compact-kernel probability normalize the scalar error to W.
The time band and W are fixed; spatial points are integrated over the entire
ordinary closed source manifold. -/
theorem scalar_selfsimilar_error_energy_at_anchor_limit {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W)) {l r : ℝ} (hr : r < 0) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let B i t x := perelmanDifferentialBracket (P.metric i t) (0-t)
      (kernelPotential (P.metric i) (K i) t 0 (P.pole i)) x
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    Tendsto (fun i => ∫⁻ t in Icc l r, ∫⁻ x, ENNReal.ofReal |B i t x - W| ∂ν i t)
      atTop (𝓝 0) := by
  intro K B ν
  have hinv : Tendsto (fun i => (ε i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hε, hgood.mono fun _ h => h.epsilon_pos⟩)
  have hband : ∀ᶠ i in atTop, Icc l r ⊆ Icc (splittingStart 0 (ε i) 1)
      (splittingEnd 0 (ε i) 1) := by
    filter_upwards [hinv.eventually (eventually_gt_atTop (-l)),
      hε.eventually (Iio_mem_nhds (neg_pos.mpr hr))] with i hlo hhi
    change ε i < -r at hhi
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    exact Icc_subset_Icc (by linarith only [hlo]) (by linarith only [hhi])
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hupper : Tendsto
      (fun i => ENNReal.ofReal ((ε i + |P.unitNashAnchor i - W|) * (r-l)))
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, add_zero, zero_mul, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((hε.add (hW.sub_const W).abs).mul_const (r-l))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hgood, hband, hdepth.eventually (eventually_gt_atTop (-l))]
    with i hi hb hd
  have hs (t : ℝ) (ht : t ∈ Icc l r) :
      (∫⁻ x, ENNReal.ofReal |B i t x - W| ∂ν i t) ≤
        ENNReal.ofReal (ε i) + ENNReal.ofReal |P.unitNashAnchor i - W| := by
    let q := -((P.depth i : ℝ) + 1)
    have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
    have hqt : q ≤ t := by dsimp only [q]; linarith [ht.1]
    have ht0 : t < 0 := ht.2.trans_lt hr
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
      ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    let : IsProbabilityMeasure (ν i t) :=
      hK.isProbabilityMeasure_conjugate hqt ht0.le le_rfl (P.pole i)
    have herr := hi.scalar_error t (hb ht)
    change selfsimilarScalarError (P.metric i) (K i) 0 1 (P.pole i) t ≤
      ENNReal.ofReal (ε i) at herr
    have herr' : (∫⁻ x, ENNReal.ofReal |B i t x - P.unitNashAnchor i| ∂ν i t) ≤
        ENNReal.ofReal (ε i) := by
      simpa only [B, ν, K, unitNashAnchor, selfsimilarScalarError, one_pow, zero_sub] using herr
    exact (lintegral_abs_sub_anchor_le (ν i t) (B i t) (P.unitNashAnchor i) W).trans
      (add_le_add herr' le_rfl)
  calc
    _ ≤ ∫⁻ _t in Icc l r,
        ENNReal.ofReal (ε i) + ENNReal.ofReal |P.unitNashAnchor i - W| := by
      exact setLIntegral_mono' measurableSet_Icc hs
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_add hi.epsilon_pos.le (abs_nonneg _),
        ← ENNReal.ofReal_mul (add_nonneg hi.epsilon_pos.le (abs_nonneg _))]

/-- The actual closed rows select a finite nonpositive scalar constant and
retain the same target Q. Their full scalar bracket has vanishing L1 error
about that constant on every fixed negative band. Identification of W with
Nash entropy of Q is a separate entropy-convergence obligation. -/
theorem exists_scalar_selfsimilarity_constant {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    ∃ W ∈ Icc L (0 : ℝ), ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ,
      let R := P.subsequence σ hσ.tendsto_atTop
      Tendsto R.unitNashAnchor atTop (𝓝 W) ∧ Tendsto (ε ∘ σ) atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, R.rowAlmostSelfsimilar i 0 (R.pole i) (ε (σ i)) 1) ∧
      ∀ (l r : ℝ), r < 0 →
        let K i := heatKernelOverOfLocallySmooth (R.metric i) ordConnected_Icc
          (R.ricciFlow i).locallySmooth
        let B i t x := perelmanDifferentialBracket (R.metric i t) (0-t)
          (kernelPotential (R.metric i) (K i) t 0 (R.pole i)) x
        let ν i t := conjugateKernelMeasure (R.metric i) (K i) 0 (R.pole i) t
        Tendsto (fun i => ∫⁻ t in Icc l r, ∫⁻ x, ENNReal.ofReal |B i t x - W| ∂ν i t)
          atTop (𝓝 0) := by
  obtain ⟨W, hW, σ, hσ, hlim, hε', hgood'⟩ :=
    P.exists_unitNashAnchor_limit_with_selfsimilar_rows hε hgood
  refine ⟨W, hW, σ, hσ, ?_⟩
  intro R
  have heq : R.unitNashAnchor = P.unitNashAnchor ∘ σ := rfl
  have hlim' : Tendsto R.unitNashAnchor atTop (𝓝 W) := by
    simpa only [heq] using hlim
  exact ⟨hlim', hε', hgood', fun _ _ hr =>
    R.scalar_selfsimilar_error_energy_at_anchor_limit hε' hgood' hlim' hr⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
