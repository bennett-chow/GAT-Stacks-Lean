/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashFatou
import RicciFlow.Bamler.Structure.Box210BoundsIdent

/-! # The rows' integrand is `-log v_i - c` (`Box27NashFatouRowDensityStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.657–659, with Bamler II, Theorem 9.12 (d).

`box27NashFatouRowDensity` proves `Box27NashFatouRowDensityStatement`, hence
`box27NashLimitFatou : Box27NashLimitFatouStatement`.

Proof. Write `u(p) = ∫ K_i(y, -τ/2; p, -τ) dμ_{i,-τ/2}(y)`, continuous on the compact `M_i`. By the
reproduction formula, the smooth kernel measures `ν_{y;-τ} = K_i(y, -τ/2; ·, -τ) dg_{i,-τ}`
(`metricFlowOfRicciFlowOn_kernel`) and Tonelli, `μ_{i,-τ} = u dg_{i,-τ}`. The identity chart of the
row over a window `J ∋ -τ` (`regularChartOfRicciFlowOn`), carried to the support pair
(`ofConjugateHeatFlowSupportFlowIsometry`, full support `SmoothSeq.support_μ_eq_univ`) and lifted
from `J` (as in `nashBaseBounds_restrictSupport_of_regularChart`), is a regular chart `ψ` of the
support pair whose slice at `-τ` is the inverse of the inclusion. So `u` is a continuous density of
the pair's `μ_{-τ}` in `ψ`, as is `v_i ∘ ψ` (`comap_eq_withDensity_nonterminalDensity`), and
continuous densities of one measure agree (`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`):
`v_i = u ∘ val` at every point, which is the claim since `rowIntegrand = -log u - c`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open _root_.Bamler _root_.Bamler.SmoothFlow _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open _root_.Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **`Box27NashFatouRowDensityStatement`.** See the module docstring. -/
theorem box27NashFatouRowDensity : Box27NashFatouRowDensityStatement := by
  intro n _ S i τ h
  refine ae_of_all _ fun z => ?_
  have : BorelSpace (S.M i) := borelSpace_borelOf (S.M i)
  have : SecondCountableTopology (S.M i) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) (S.M i)
  set D := limitTimes (S.T i) with hDdef
  have hD : D.OrdConnected := limitTimes_ordConnected _
  have hlt : -τ < -(τ / 2) := by linarith [h.1]
  -- the window `J = D ∩ (s₀, 0)` and the identity chart of the row
  obtain ⟨s₀, hs₀, hs₀s⟩ := limitTimes_leftOpen _ (-τ) h.2.1
  obtain ⟨hJc, hJl, hopen, hleft⟩ := window_properties hD (T := 0) hs₀
  have hJD : D ∩ Ioo s₀ 0 ⊆ D := inter_subset_left
  have hsJ : -τ ∈ D ∩ Ioo s₀ 0 := ⟨h.2.1, hs₀s, h.2.1.1⟩
  let c : ((S.rowFlow i).restrict hJD).RegularChart :=
    regularChartOfRicciFlowOn hJc hJl ((S.isRicciFlowOn i).mono hJD) ((S.isKernel i).mono hJD)
  have hfull : ∀ t : (D ∩ Ioo s₀ 0 : Set ℝ),
      ((S.μ i).probability ⟨t, hJD t.2⟩ : Measure ((S.rowFlow i).Slice ⟨t, hJD t.2⟩)).support =
        univ := fun t => S.support_μ_eq_univ i _
  let iso := ofConjugateHeatFlowSupportFlowIsometry (S.μ i) hJD hfull
  let c' := c.mapFlowIsometry iso.symm
  let ψ : (S.pair i).flow.RegularChart := c'.liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hcn : c.times ∈ 𝓝[D] (-τ) :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hsJ.2.1 hsJ.2.2))
  have hψO : -τ ∈ ψ.openTimes := ⟨hsJ, hcn⟩
  have hsm : ¬ IsGreatest (S.pair i).times (-τ) := fun hg =>
    absurd (hg.2 h.2.2) (not_le.2 hlt)
  -- the kernel and the density `u`
  have hK1 : IsEvolvingHeatKernel (S.g i) (-τ) (-(τ / 2)) (S.K i) :=
    S.isKernel i _ _ hlt (hD.out h.2.1 h.2.2)
  have hk : Continuous fun q : S.M i × S.M i => S.K i q.1 (-(τ / 2)) q.2 (-τ) :=
    continuous_of_kernelSmoothOn hK1.smooth le_rfl hlt le_rfl
  obtain ⟨p₁, -, hp₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hk.continuousOn
  set C₀ : ℝ := S.K i p₁.1 (-(τ / 2)) p₁.2 (-τ) with hC₀
  have hk0 : ∀ y p : S.M i, 0 ≤ S.K i y (-(τ / 2)) p (-τ) := fun y p =>
    (hK1.positive _ _ le_rfl hlt le_rfl y p).le
  have hkC : ∀ y p : S.M i, S.K i y (-(τ / 2)) p (-τ) ≤ C₀ := fun y p =>
    isMaxOn_iff.1 hp₁ (y, p) (mem_univ _)
  set μt : Measure ((S.rowFlow i).Slice ⟨-(τ / 2), h.2.2⟩) :=
    ((S.μ i).probability ⟨-(τ / 2), h.2.2⟩ :
      Measure ((S.rowFlow i).Slice ⟨-(τ / 2), h.2.2⟩)) with hμt
  have hkm : ∀ p : S.M i,
      Measurable fun y : (S.rowFlow i).Slice ⟨-(τ / 2), h.2.2⟩ => S.K i y (-(τ / 2)) p (-τ) :=
    fun p => (hk.comp (continuous_id.prodMk continuous_const)).measurable
  have hint : ∀ p : S.M i,
      Integrable (fun y : (S.rowFlow i).Slice ⟨-(τ / 2), h.2.2⟩ => S.K i y (-(τ / 2)) p (-τ))
        μt := fun p =>
    Integrable.of_bound (hkm p).aestronglyMeasurable C₀
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hk0 y p)]; exact hkC y p)
  have : TopologicalSpace.MetrizableSpace (S.M i) := Manifold.metrizableSpace (𝓡 n) (S.M i)
  have hjm : Measurable (Function.uncurry fun (p : S.M i)
      (y : (S.rowFlow i).Slice ⟨-(τ / 2), h.2.2⟩) => S.K i y (-(τ / 2)) p (-τ)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun y => hk.comp (continuous_const.prodMk continuous_id)) hkm
  set u : S.M i → ℝ := fun p => ∫ y, S.K i y (-(τ / 2)) p (-τ) ∂μt with hu
  have huc : Continuous u :=
    continuous_of_dominated (bound := fun _ => C₀) (fun p => (hkm p).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hk0 y p)]; exact hkC y p)
      (integrable_const C₀)
      (Eventually.of_forall fun y => hk.comp (continuous_const.prodMk continuous_id))
  have hu0 : ∀ p, 0 ≤ u p := fun p => integral_nonneg fun y => hk0 y p
  -- `μ_{i,-τ} = u dg_{i,-τ}` on `M_i`
  set vol : Measure (S.M i) := riemannianVolumeMeasure (𝓡 n) (S.M i) (S.g i (-τ)) with hvol
  have : IsLocallyFiniteMeasure vol := riemannianVolumeMeasure_isLocallyFiniteMeasure _
  have : IsFiniteMeasure vol := ⟨isCompact_univ.measure_lt_top⟩
  have hreprod : ((S.μ i).probability ⟨-τ, h.2.1⟩ : Measure ((S.rowFlow i).Slice ⟨-τ, h.2.1⟩)) =
      vol.withDensity fun p => ENNReal.ofReal (u p) := by
    have hle : (⟨-τ, h.2.1⟩ : D) ≤ ⟨-(τ / 2), h.2.2⟩ := hlt.le
    ext B hB
    rw [(S.μ i).reproduction _ _ hle, Measure.bind_apply hB
      (ProbabilityTheory.Kernel.measurable _).aemeasurable]
    refine Eq.trans ?_ (withDensity_apply (μ := vol) (fun p => ENNReal.ofReal (u p)) hB).symm
    have h1 : ∀ y : (S.rowFlow i).Slice ⟨-(τ / 2), h.2.2⟩,
        (S.rowFlow i).kernel ⟨-τ, h.2.1⟩ ⟨-(τ / 2), h.2.2⟩ hle y B =
          ∫⁻ p in B, ENNReal.ofReal (S.K i y (-(τ / 2)) p (-τ)) ∂vol := fun y => by
      refine (congrArg (fun m : Measure (S.M i) => m B)
        ((metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (S.T i)) (S.isRicciFlowOn i)
          (S.isKernel i) hle y).trans (conjugateKernelMeasure_of_lt _ _ hlt _))).trans ?_
      exact withDensity_apply (μ := vol) _ hB
    refine (lintegral_congr h1).trans ?_
    have : IsFiniteMeasure (vol.restrict B) :=
      isFiniteMeasure_restrict.2 (measure_ne_top vol B)
    refine (lintegral_lintegral_swap (μ := μt) (ν := vol.restrict B)
      (f := fun y p => ENNReal.ofReal (S.K i y (-(τ / 2)) p (-τ)))
      ((hjm.ennreal_ofReal.comp measurable_swap).aemeasurable)).trans ?_
    refine lintegral_congr fun p => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hint p) (ae_of_all _ fun y => hk0 y p)).symm
  -- `u` is the density of the pair's `μ_{-τ}` in `ψ`
  set P : Measure ((S.pair i).flow.Slice ⟨-τ, h.2.1⟩) :=
    ((S.pair i).conjugate.probability ⟨-τ, h.2.1⟩ :
      Measure ((S.pair i).flow.Slice ⟨-τ, h.2.1⟩)) with hP
  let e := (iso.symm.slice ⟨-τ, c.times_subset hsJ⟩).toHomeomorph.toMeasurableEquiv
  have hmap := ofConjugateHeatFlowSupport_map_probability (S.μ i) ⟨-τ, h.2.1⟩
  have hdu : Measure.comap (ψ.slice ⟨-τ, hψO.1⟩) P =
      (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric (-τ))).withDensity
        fun p => ENNReal.ofReal (u p) := by
    have hcomp := Measure.comap_comap
      (fun A hA => (c.measurableEmbedding_slice_of_sigmaCompact hsJ).measurableSet_image.mpr hA)
      e.injective (fun A hA => e.measurableSet_image.mpr hA) P
    refine hcomp.symm.trans ?_
    refine (congrArg (Measure.comap (c.slice ⟨_, hsJ⟩)) (MeasurableEquiv.map_symm e).symm).trans ?_
    refine (congrArg (Measure.comap (c.slice ⟨_, hsJ⟩)) hmap).trans ?_
    exact (Measure.comap_id _).trans hreprod
  have hdv := comap_eq_withDensity_nonterminalDensity (limitTimes_ordConnected (S.T i))
    (S.pair i).conjugate ψ hψO hsm
  have heq := RegularChart.density_eq_of_slice_eq_of_sigmaCompact ψ ψ hψO.1 hψO.1 P
    (continuous_nonterminalDensity (limitTimes_ordConnected (S.T i)) (S.pair i).conjugate ψ hψO
      hsm) huc (fun _ => nonterminalDensity_nonneg _ _ _) hu0 hdv hdu
    (p := z.val) (q := z.val) rfl
  exact congrArg (fun r => -Real.log r - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) heq.symm

/-- **`Box27NashLimitFatouStatement`, proved.** -/
theorem box27NashLimitFatou : Box27NashLimitFatouStatement :=
  box27NashLimitFatou_of_children box27NashFatouRowDensity

/-- **`Box27NashLimitBoundsStatement`, proved** (`box27NashLimitBounds_of_children` over
`box27NashLimitFatou` and `box27NashLimitMeasurable`). -/
theorem box27NashLimitBounds : Box27NashLimitBoundsStatement :=
  box27NashLimitBounds_of_children box27NashLimitFatou box27NashLimitMeasurable

end RicciFlow.Bamler.Structure
