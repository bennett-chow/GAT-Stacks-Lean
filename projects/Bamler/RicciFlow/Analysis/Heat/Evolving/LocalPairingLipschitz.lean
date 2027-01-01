/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalPairingLipschitzChart
import RicciFlow.Analysis.Calculus.AntitoneOfIntegralDeriv
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pairing monotonicity for chart-Lipschitz viscosity heat subsolutions

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`), the Claim in its proof (arXiv v2 source `synthflow31-arxiv-2.tex`,
around lines 5205–5225): for a barrier subsolution `u` with compact support and a conjugate heat
solution `v ≥ 0`, `t ↦ ∫ u_t v_t dg_t` is nonincreasing.

This file proves the statement for every continuous, compactly supported viscosity heat
subsolution `u` whose chart expressions are locally Lipschitz on the open slab, without any
compactness of `M`. It removes, for such `u`, the hypothesis `LocalViscosityPairing` of
`RicciFlow.Analysis.Heat.Evolving.LocalPairing`.

## Route

1. In each chart, `u` is a distributional subsolution and the chart adjoint identity turns this
   into `0 ≤ ∫ û ρ (□_- f)` for every `C²` function `f ≥ 0` compactly supported in the chart slab
   (`LocalPairingLipschitzChart`), with `□_- = ∂_t + Δ + (1/2) tr ∂_t g = -□*`.
2. `backwardHeat_eq_chartBackwardHeat`: at chart points `□_-` of a function on `M` is the chart
   operator of its chart expression; hence, by Fubini and the chart formula for the Riemannian
   volume, `0 ≤ ∫∫ u (□_- Φ) dg_t dt` for smooth `Φ ≥ 0` compactly supported in `(a, b)` times a
   chart (`integral_integral_mul_backwardHeat_nonneg_of_chart`).
3. `exists_chart_partition_of_isCompact`: a finite smooth partition of unity subordinate to
   charts near the compact support of `u`.
4. Summing step 2 over the partition with `Φ_α = ψ(t) v θ_α` and using `□* v = 0`:
   `∫ ψ'(t) (∫ u_t v_t dg_t) dt ≥ 0` for every smooth `ψ ≥ 0` compactly supported in `(a, b)`,
   and the one-dimensional lemma `antitoneOn_of_integral_deriv_mul_nonneg` gives the headline
   `antitoneOn_integral_mul_of_isViscosityHeatSubsolutionOn_of_locallyLipschitz`.

`locallyLipschitzOn_chart_of_contMDiffOn` supplies the chart-Lipschitz premise for `C¹`
functions.
-/

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature (MetricFamilySmoothOn RealTimeInterval)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsViscosityHeatSubsolutionOn)
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn)
open RicciFlow.Analysis.LipschitzWeightedPairing (integrable_of_continuousOn_of_eq_zero_off)
open RicciFlow.Analysis.AntitoneOfIntegralDeriv (antitoneOn_of_integral_deriv_mul_nonneg)
open scoped Topology ContDiff Manifold

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The backward heat operator with the volume potential.** For a family `g` of metrics and a
function `Φ` on `ℝ × M`,
`(□_- Φ)(t, x) = ∂_t Φ + Δ_{g_t} Φ_t + (1/2) tr_{g_t}(∂_t g_t) Φ`, which is `-□* Φ`: a classical
solution `v` of the conjugate heat equation (`IsConjugateHeatOn`) has `□_- v = 0`. -/
def backwardHeat (g : ℝ → SmoothRiemannianMetric I M) (Φ : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s => Φ s x) t + laplacian (LeviCivita (g t)) (g t) (Φ t) x +
    (1 / 2) * traceTimeDerivMetric I g t x * Φ t x

/-- **The backward heat operator in a chart.** If `f : ℝ × E → ℝ` is smooth and agrees through
the chart at `α` with `Φ` (`f (s, φ y) = Φ s y` on the chart source), and `Φ_t` is smooth at a
point `x` of the chart source, then `(□_- Φ)(t, x)` is the chart operator `chartBackwardHeat` of
`f` at `(t, φ x)`. -/
theorem backwardHeat_eq_chartBackwardHeat [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {Φ : ℝ → M → ℝ} {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (α : M) {t : ℝ} {x : M} (hx : x ∈ (chartAt H α).source)
    (hfΦ : ∀ s, ∀ y ∈ (chartAt H α).source, f (s, extChartAt I α y) = Φ s y)
    (hΦt : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (Φ t) x) :
    backwardHeat g Φ t x = chartBackwardHeat g α f (t, extChartAt I α x) := by
  have hxs : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have hd : HasDerivAt (fun s => Φ s x) (fderiv ℝ f (t, extChartAt I α x) (1, 0)) t := by
    have h := ((hf.differentiable (by simp)) (t, extChartAt I α x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (extChartAt I α x)))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => (hfΦ s x hx).symm)
  have hev : Φ t =ᶠ[𝓝 x] fun y => f (t, extChartAt I α y) := by
    filter_upwards [(chartAt H α).open_source.mem_nhds hx] with y hy using (hfΦ t y hy).symm
  have hft : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => f (t, extChartAt I α y)) x := by
    have hs : ContDiffAt ℝ ∞ (fun v : E => f (t, v)) (extChartAt I α x) :=
      hf.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    exact hs.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)
  have hlap := laplacian_time_slice_comp_extChartAt (g t) α (t := t) hx f
    ((hf.of_le (by norm_num)).contDiffAt)
  unfold backwardHeat chartBackwardHeat
  rw [hd.deriv, laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t) hΦt hft hev, hlap,
    (extChartAt I α).left_inv hxs, hfΦ t x hx]

/-- **Step 2, manifold form in one chart.** Let `g` be smooth on `[a, b]`, `u` a continuous
viscosity heat subsolution with `u ∘ (id × φ⁻¹)` locally Lipschitz on the chart slab of the chart
at `α`, and `Φ ≥ 0` jointly smooth on `(a, b) × M` with `Φ t x ≠ 0` only for `t` in a compact
`T ⊆ (a, b)` and `x` in a compact `C ⊆ (chartAt H α).source`. Then
`x ↦ u_t (□_- Φ)_t` is integrable for every `t`, so is `t ↦ ∫ u_t (□_- Φ)_t dg_t`, and
`0 ≤ ∫ (∫ u_t (□_- Φ)_t dg_t) dt`. -/
theorem integral_integral_mul_backwardHeat_nonneg_of_chart [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u : ℝ → M → ℝ} (hvisc : IsViscosityHeatSubsolutionOn g u a b)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ)) (α : M)
    (hu : LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I α).target)
      (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2)))
    {Φ : ℝ → M → ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => Φ p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hΦ0 : ∀ t x, 0 ≤ Φ t x) {T : Set ℝ} {C : Set M} (hT : IsCompact T) (hTab : T ⊆ Ioo a b)
    (hC : IsCompact C) (hCα : C ⊆ (chartAt H α).source)
    (hΦz : ∀ t x, Φ t x ≠ 0 → t ∈ T ∧ x ∈ C) :
    (∀ t, Integrable (fun x => u t x * backwardHeat g Φ t x)
      (riemannianVolumeMeasure I M (g t))) ∧
    Integrable (fun t => ∫ x, u t x * backwardHeat g Φ t x ∂riemannianVolumeMeasure I M (g t)) ∧
    0 ≤ ∫ t, ∫ x, u t x * backwardHeat g Φ t x ∂riemannianVolumeMeasure I M (g t) := by
  classical
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have htgt : IsOpen (extChartAt I α).target := isOpen_extChartAt_target α
  have hΩ : IsOpen (Ioo a b ×ˢ interior (extChartAt I α).target) :=
    isOpen_Ioo.prod isOpen_interior
  have hsrc : (chartAt H α).source = (extChartAt I α).source := (extChartAt_source I α).symm
  -- the chart expression of `Φ`
  let f : ℝ × E → ℝ := fun z =>
    (extChartAt I α).target.indicator (fun y => Φ z.1 ((extChartAt I α).symm y)) z.2
  have hfS : ∀ z ∈ Ioo a b ×ˢ (extChartAt I α).target,
      f z = Φ z.1 ((extChartAt I α).symm z.2) := fun z hz => indicator_of_mem hz.2 _
  have hS : ContDiffOn ℝ ∞ (fun z : ℝ × E => Φ z.1 ((extChartAt I α).symm z.2))
      (Ioo a b ×ˢ (extChartAt I α).target) := by
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × E → ℝ)
        (Ioo a b ×ˢ (extChartAt I α).target) :=
      (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (Prod.snd : ℝ × E → E)
        (Ioo a b ×ˢ (extChartAt I α).target) :=
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn
    have hc := hfst.prodMk ((contMDiffOn_extChartAt_symm (I := I) α).comp hsnd
      (fun _ hp => hp.2))
    exact (hΦ.comp hc (fun z hz => ⟨hz.1, mem_univ _⟩)).contDiffOn
  -- the support of the chart expression
  have hCim : IsCompact (extChartAt I α '' C) :=
    hC.image_of_continuousOn ((continuousOn_extChartAt α).mono (hsrc ▸ hCα))
  have hKc : IsCompact (T ×ˢ (extChartAt I α '' C)) := hT.prod hCim
  have hKΩ : T ×ˢ (extChartAt I α '' C) ⊆ Ioo a b ×ˢ (extChartAt I α).target := by
    rintro ⟨t, y⟩ ⟨ht, x, hx, rfl⟩
    exact ⟨hTab ht, (extChartAt I α).map_source (hsrc ▸ hCα hx)⟩
  have hKΩ' : T ×ˢ (extChartAt I α '' C) ⊆ Ioo a b ×ˢ interior (extChartAt I α).target := by
    rw [htgt.interior_eq]
    exact hKΩ
  have hsupp : Function.support f ⊆ T ×ˢ (extChartAt I α '' C) := by
    intro z hz
    have hz2 : z.2 ∈ (extChartAt I α).target := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    have hne : Φ z.1 ((extChartAt I α).symm z.2) ≠ 0 := by
      intro h0
      apply hz
      simp only [f, indicator_of_mem hz2, h0]
    obtain ⟨h1, h2⟩ := hΦz _ _ hne
    exact ⟨h1, _, h2, (extChartAt I α).right_inv hz2⟩
  have hts : tsupport f ⊆ T ×ˢ (extChartAt I α '' C) := closure_minimal hsupp hKc.isClosed
  have hfC : ContDiff ℝ ∞ f :=
    (hS.congr fun z hz => hfS z hz).contDiff_of_tsupport_subset (isOpen_Ioo.prod htgt)
      (hts.trans hKΩ)
  have hfc : HasCompactSupport f := hKc.of_isClosed_subset (isClosed_tsupport f) hts
  have hf0 : ∀ z, 0 ≤ f z := fun z => indicator_nonneg (fun y _ => hΦ0 _ _) _
  have hfs : tsupport f ⊆ Ioo a b ×ˢ interior (extChartAt I α).target := hts.trans hKΩ'
  have hf2 : ContDiff ℝ 2 f := hfC.of_le (by norm_num)
  -- the chart inequality
  have hineq := integral_mul_chartBackwardHeat_nonneg_of_isViscosityHeatSubsolutionOn hab hg
    hvisc α hu ((volume : Measure ℝ).prod (modelHaar (E := E))) hf2 hfc hfs hf0
  let F : ℝ × E → ℝ := fun z => u z.1 ((extChartAt I α).symm z.2) *
    chartDensityOnE (g z.1) α z.2 * chartBackwardHeat g α f z
  have hFz : ∀ z ∉ T ×ˢ (extChartAt I α '' C), F z = 0 := fun z hz => by
    simp only [F, chartBackwardHeat_eq_zero_of_notMem_tsupport g α (fun h => hz (hts h)),
      mul_zero]
  have hρc : ContinuousOn (fun z : ℝ × E => chartDensityOnE (g z.1) α z.2)
      (Ioo a b ×ˢ interior (extChartAt I α).target) :=
    (chartDensityOnE_family_contDiffOn hg (J := Ioo a b) subset_rfl α).continuousOn.mono
      (prod_mono subset_rfl interior_subset)
  have hFint : Integrable F ((volume : Measure ℝ).prod (modelHaar (E := E))) :=
    integrable_of_continuousOn_of_eq_zero_off hΩ hKc hKΩ'
      ((hu.continuousOn.mul hρc).mul (continuousOn_chartBackwardHeat hab hg α hf2)) hFz
  -- the slices
  have hslice : ∀ t, Integrable (fun x => u t x * backwardHeat g Φ t x)
      (riemannianVolumeMeasure I M (g t)) ∧
      ∫ x, u t x * backwardHeat g Φ t x ∂riemannianVolumeMeasure I M (g t) =
        ∫ y, F (t, y) ∂modelHaar := by
    intro t
    by_cases htT : t ∈ T
    · have ht : t ∈ Ioo a b := hTab htT
      have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have hfΦ : ∀ s, ∀ y ∈ (chartAt H α).source, f (s, extChartAt I α y) = Φ s y := by
        intro s y hy
        have hys : y ∈ (extChartAt I α).source := hsrc ▸ hy
        simp only [f, indicator_of_mem ((extChartAt I α).map_source hys),
          (extChartAt I α).left_inv hys]
      have hΦt (x : M) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (Φ t) x :=
        (hΦ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have hpt (x : M) (hx : x ∈ (chartAt H α).source) :
          backwardHeat g Φ t x = chartBackwardHeat g α f (t, extChartAt I α x) :=
        backwardHeat_eq_chartBackwardHeat g hfC α hx hfΦ (hΦt x)
      have hQC (x : M) (hx : x ∉ C) : backwardHeat g Φ t x = 0 := by
        have h1 : (fun s => Φ s x) = fun _ => (0 : ℝ) :=
          funext fun s => by_contra fun h => hx (hΦz s x h).2
        have h2 : Φ t =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
          by_contra h
          exact hy (hΦz t y h).2
        have h3 : Φ t x = 0 := congrFun h1 t
        unfold backwardHeat
        rw [h1, deriv_const, laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t) (hΦt x)
          contMDiffAt_const h2, laplacian_const, h3]
        ring
      have hzC : ∀ x ∉ C, u t x * backwardHeat g Φ t x = 0 := fun x hx => by
        rw [hQC x hx, mul_zero]
      have hut : Continuous fun x => u t x := by
        refine continuousOn_univ.mp ?_
        exact huc.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x _ => ⟨htI, mem_univ x⟩)
      have hcontOn : ContinuousOn (fun x => u t x * backwardHeat g Φ t x)
          (chartAt H α).source := by
        refine hut.continuousOn.mul ?_
        have hm : ContinuousOn (fun x => chartBackwardHeat g α f (t, extChartAt I α x))
            (chartAt H α).source := by
          refine (continuousOn_chartBackwardHeat hab hg α hf2).comp
            (continuousOn_const.prodMk ((continuousOn_extChartAt α).mono hsrc.subset)) ?_
          intro x hx
          refine ⟨ht, ?_⟩
          rw [htgt.interior_eq]
          exact (extChartAt I α).map_source (hsrc ▸ hx)
        exact hm.congr fun x hx => hpt x hx
      have hcs : HasCompactSupport (fun x => u t x * backwardHeat g Φ t x) :=
        HasCompactSupport.intro hC hzC
      have htsC' : tsupport (fun x => u t x * backwardHeat g Φ t x) ⊆ C :=
        closure_minimal (fun x hx => by_contra fun h => hx (hzC x h)) hC.isClosed
      have htsC := htsC'.trans hCα
      have hcont : Continuous (fun x => u t x * backwardHeat g Φ t x) :=
        hcontOn.continuous_of_tsupport_subset (chartAt H α).open_source htsC
      have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (g t)
      refine ⟨hcont.integrable_of_hasCompactSupport hcs, ?_⟩
      rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset (g t) α hcs htsC
        hcont.aestronglyMeasurable]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (extChartAt I α).target)
        (fun y hy => hFz _ (fun h => hy (hKΩ h).2))]
      refine setIntegral_congr_fun htgt.measurableSet fun y hy => ?_
      have hys : (extChartAt I α).symm y ∈ (chartAt H α).source :=
        hsrc ▸ (extChartAt I α).map_target hy
      simp only [F, hpt _ hys, (extChartAt I α).right_inv hy, chartDensityOnE]
      ring
    · have hQ : ∀ x, backwardHeat g Φ t x = 0 := by
        intro x
        have hev : (fun s => Φ s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [hT.isClosed.isOpen_compl.mem_nhds htT] with s hs
          by_contra h
          exact hs (hΦz s x h).1
        have hΦt : Φ t = fun _ => (0 : ℝ) := funext fun y => by_contra fun h => htT (hΦz t y h).1
        unfold backwardHeat
        rw [hev.deriv_eq, deriv_const, hΦt, laplacian_const]
        ring
      have hF0 : ∀ y, F (t, y) = 0 := fun y => hFz _ fun h => htT h.1
      refine ⟨?_, ?_⟩
      · simp only [hQ, mul_zero]
        exact integrable_zero _ _ _
      · simp only [hQ, mul_zero, hF0, integral_zero]
  refine ⟨fun t => (hslice t).1, ?_, ?_⟩
  · exact hFint.integral_prod_left.congr (Eventually.of_forall fun t => ((hslice t).2).symm)
  · calc (0 : ℝ) ≤ ∫ z, F z ∂((volume : Measure ℝ).prod (modelHaar (E := E))) := hineq
      _ = ∫ t, ∫ y, F (t, y) ∂modelHaar := integral_prod F hFint
      _ = _ := integral_congr_ae (Eventually.of_forall fun t => ((hslice t).2).symm)

/-- **A finite chart partition of unity near a compact set.** For a compact `K` in a Hausdorff,
σ-compact manifold there are a finite set `S` of chart centres, smooth functions `θ α ≥ 0` with
compact topological support inside the source of the chart at `α`, and an open `W ⊇ K` on which
`Σ_{α ∈ S} θ α = 1`. -/
theorem exists_chart_partition_of_isCompact [T2Space M] [SigmaCompactSpace M] {K : Set M}
    (hK : IsCompact K) :
    ∃ (S : Finset M) (θ : M → M → ℝ) (W : Set M), IsOpen W ∧ K ⊆ W ∧
      (∀ α, ContMDiff I 𝓘(ℝ, ℝ) ∞ (θ α)) ∧ (∀ α x, 0 ≤ θ α x) ∧
      (∀ α, IsCompact (tsupport (θ α))) ∧ (∀ α, tsupport (θ α) ⊆ (chartAt H α).source) ∧
      ∀ x ∈ W, ∑ α ∈ S, θ α x = 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  obtain ⟨K₂, hK₂, hK₁K₂⟩ := exists_compact_superset hK₁
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK₁.isClosed
    (fun α : M => (chartAt H α).source ∩ interior K₂)
    (fun α => (chartAt H α).open_source.inter isOpen_interior)
    (fun x hx => mem_iUnion.2 ⟨x, mem_chart_source H x, hK₁K₂ hx⟩)
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact hK₂
  refine ⟨hfin.toFinset, fun α => ρ α, interior K₁, isOpen_interior, hKK₁,
    fun α => (ρ α).contMDiff, fun α x => ρ.nonneg α x, fun α => ?_, fun α => ?_, fun x hx => ?_⟩
  · exact hK₂.of_isClosed_subset (isClosed_tsupport _)
      ((hρ α).trans (inter_subset_right.trans interior_subset))
  · exact (hρ α).trans inter_subset_left
  · rw [← ρ.sum_eq_one (interior_subset hx)]
    refine (finsum_eq_sum_of_support_subset _ fun α hα => ?_).symm
    refine (hfin.mem_toFinset).2 ⟨x, hα, ?_⟩
    exact interior_subset (hρ α (subset_tsupport _ hα)).2

/-- **Pairing monotonicity for chart-Lipschitz viscosity heat subsolutions.** Let `M` be a
boundaryless, Hausdorff, σ-compact manifold (not necessarily compact), `g` a family of metrics
smooth on `[a, b]`, and `u` continuous on `[a, b] × M`, vanishing off a compact set `K` at all
times of `[a, b]`, a viscosity heat subsolution on `(a, b]`, and locally Lipschitz in every chart
on the open slab: `(t, y) ↦ u t (φ_α⁻¹ y)` is locally Lipschitz on
`(a, b) × interior (extChartAt I α).target` for every `α`. Let `v ≥ 0` be a classical solution of
the conjugate heat equation on `[a, b]`. Then `t ↦ ∫ u_t v_t dg_t` is antitone on `[a, b]`.

This is `LocalViscosityPairing` (label K in `LocalPairing`) for chart-Lipschitz subsolutions,
proved: Ishii's theorem in each chart, the chart adjoint identity, a partition of unity and the
one-dimensional lemma. -/
theorem antitoneOn_integral_mul_of_isViscosityHeatSubsolutionOn_of_locallyLipschitz
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0)
    (hvisc : IsViscosityHeatSubsolutionOn g u a b)
    (hlip : ∀ α : M, LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I α).target)
      (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2)))
    (hv : IsConjugateHeatOn g a b v) (hv0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x) :
    AntitoneOn (fun t => ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t)) (Icc a b) := by
  classical
  obtain ⟨S, θ, W, hW, hKW, hθs, hθ0, hθc, hθα, hθ1⟩ :=
    exists_chart_partition_of_isCompact (I := I) hK
  refine antitoneOn_of_integral_deriv_mul_nonneg
    (continuousOn_integral_mul_of_compact_support hab hg hK huc hv.jointCont hzero) ?_
  intro ψ hψ hψc hψs hψ0
  let Φ : M → ℝ → M → ℝ := fun α t x => ψ t * v t x * θ α x
  have hΦsm (α : M) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Φ α p.1 p.2) (Ioo a b ×ˢ univ) :=
    (((hψ.contMDiff.comp contMDiff_fst).contMDiffOn).mul hv.jointSmooth).mul
      ((hθs α).comp contMDiff_snd).contMDiffOn
  have hψout (t : ℝ) (ht : t ∉ Ioo a b) : t ∉ tsupport ψ := fun h => ht (hψs h)
  have hΦ0 (α : M) (t : ℝ) (x : M) : 0 ≤ Φ α t x := by
    by_cases ht : t ∈ Ioo a b
    · exact mul_nonneg (mul_nonneg (hψ0 t) (hv0 t (Ioo_subset_Icc_self ht) x)) (hθ0 α x)
    · simp only [Φ, image_eq_zero_of_notMem_tsupport (hψout t ht), zero_mul, le_refl]
  have hΦz (α : M) (t : ℝ) (x : M) (h : Φ α t x ≠ 0) :
      t ∈ tsupport ψ ∧ x ∈ tsupport (θ α) := by
    refine ⟨subset_tsupport _ fun h0 => h ?_, subset_tsupport _ fun h0 => h ?_⟩
    · simp only [Φ, h0, zero_mul]
    · simp only [Φ, h0, mul_zero]
  have hchart (α : M) := integral_integral_mul_backwardHeat_nonneg_of_chart hab hg hvisc huc α
    (hlip α) (hΦsm α) (hΦ0 α) hψc hψs (hθc α) (hθα α) (hΦz α)
  -- the pointwise identity `Σ_α u (□_- Φ_α) = ψ' u v`
  have hpt (t : ℝ) (x : M) :
      deriv ψ t * (u t x * v t x) = ∑ α ∈ S, u t x * backwardHeat g (Φ α) t x := by
    by_cases ht : t ∈ Ioo a b
    · have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
      by_cases hx : x ∈ K
      · have hxW : x ∈ W := hKW hx
        have hsum1 : ∑ α ∈ S, θ α x = 1 := hθ1 x hxW
        have hvt : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t) := hv.sliceSmooth t htI
        have hderiv (α : M) : deriv (fun s => Φ α s x) t =
            (deriv ψ t * v t x + ψ t * (-sliceLaplacian g t (v t) x -
              (1 / 2) * traceTimeDerivMetric I g t x * v t x)) * θ α x :=
          (((hψ.differentiable (by simp) t).hasDerivAt.mul (hv.equation t ht x)).mul_const
            (θ α x)).deriv
        have hsm (α : M) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Φ α t) :=
          (contMDiff_const.mul hvt).mul (hθs α)
        have hlapsum : ∑ α ∈ S, laplacian (LeviCivita (g t)) (g t) (Φ α t) x =
            ψ t * laplacian (LeviCivita (g t)) (g t) (v t) x := by
          rw [← laplacian_finset_sum_at (LeviCivita (g t)) (g t) S
            (fun α _ => Eventually.of_forall fun y => (hsm α).mdifferentiableAt (by simp))
            (fun α _ => gradientFun_mdiffAt (g t) (hsm α) x)]
          have hev : (fun y => ∑ α ∈ S, Φ α t y) =ᶠ[𝓝 x] (ψ t • v t) := by
            filter_upwards [hW.mem_nhds hxW] with y hy
            simp only [Φ, ← Finset.mul_sum, hθ1 y hy, mul_one, Pi.smul_apply, smul_eq_mul]
          rw [laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t)
            (contMDiff_finsetSum fun α _ => hsm α).contMDiffAt
            (show ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ t • v t) from contMDiff_const.mul hvt).contMDiffAt hev]
          exact laplacian_smul_at (LeviCivita (g t)) (g t) (ψ t)
            (Eventually.of_forall fun y => hvt.mdifferentiableAt (by simp))
            (gradientFun_mdiffAt (g t) hvt x)
        have hA : ∑ α ∈ S, deriv (fun s => Φ α s x) t =
            deriv ψ t * v t x + ψ t * (-sliceLaplacian g t (v t) x -
              (1 / 2) * traceTimeDerivMetric I g t x * v t x) := by
          rw [Finset.sum_congr rfl fun α _ => hderiv α, ← Finset.mul_sum, hsum1, mul_one]
        have hC : ∑ α ∈ S, (1 / 2) * traceTimeDerivMetric I g t x * Φ α t x =
            (1 / 2) * traceTimeDerivMetric I g t x * (ψ t * v t x) := by
          simp only [Φ]
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsum1, mul_one]
        have hQsum : ∑ α ∈ S, backwardHeat g (Φ α) t x = deriv ψ t * v t x := by
          unfold backwardHeat
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hlapsum, hC]
          unfold sliceLaplacian
          ring
        rw [← Finset.mul_sum, hQsum]
        ring
      · simp only [hzero t htI x hx, zero_mul, mul_zero, Finset.sum_const_zero]
    · have hψt : ψ t = 0 := image_eq_zero_of_notMem_tsupport (hψout t ht)
      have hd : deriv ψ t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hψout t ht (tsupport_deriv_subset h)
      have hQ (α : M) : backwardHeat g (Φ α) t x = 0 := by
        have hev : (fun s => Φ α s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds (hψout t ht)] with s hs
          simp only [Φ, image_eq_zero_of_notMem_tsupport hs, zero_mul]
        have hΦt : Φ α t = fun _ => (0 : ℝ) := funext fun y => by simp only [Φ, hψt, zero_mul]
        unfold backwardHeat
        rw [hev.deriv_eq, deriv_const, hΦt, laplacian_const]
        ring
      simp only [hd, hQ, zero_mul, mul_zero, Finset.sum_const_zero]
  have hpt' (t : ℝ) : deriv ψ t * ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t) =
      ∑ α ∈ S, ∫ x, u t x * backwardHeat g (Φ α) t x ∂riemannianVolumeMeasure I M (g t) := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun α _ => (hchart α).1 t]
    exact integral_congr_ae (Eventually.of_forall fun x => hpt t x)
  calc (0 : ℝ) ≤ ∑ α ∈ S,
        ∫ t, ∫ x, u t x * backwardHeat g (Φ α) t x ∂riemannianVolumeMeasure I M (g t) :=
        Finset.sum_nonneg fun α _ => (hchart α).2.2
    _ = ∫ t, ∑ α ∈ S,
        ∫ x, u t x * backwardHeat g (Φ α) t x ∂riemannianVolumeMeasure I M (g t) :=
        (integral_finsetSum _ fun α _ => (hchart α).2.1).symm
    _ = ∫ t, deriv ψ t * ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t) :=
        integral_congr_ae (Eventually.of_forall fun t => (hpt' t).symm)

omit [FiniteDimensional ℝ E] in
/-- **`C¹` functions are chart-Lipschitz.** If `u` is jointly `C¹` on `(a, b) × M`, then its
chart expression `(t, y) ↦ u t (φ_α⁻¹ y)` is locally Lipschitz on
`(a, b) × interior (extChartAt I α).target` for every `α`. -/
theorem locallyLipschitzOn_chart_of_contMDiffOn {u : ℝ → M → ℝ} {a b : ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => u p.1 p.2)
      (Ioo a b ×ˢ univ)) (α : M) :
    LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I α).target)
      (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2)) := by
  have hS : ContDiffOn ℝ 1 (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2))
      (Ioo a b ×ˢ (extChartAt I α).target) := by
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) 1 (Prod.fst : ℝ × E → ℝ)
        (Ioo a b ×ˢ (extChartAt I α).target) :=
      (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) 1 (Prod.snd : ℝ × E → E)
        (Ioo a b ×ˢ (extChartAt I α).target) :=
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn
    have hc := hfst.prodMk ((contMDiffOn_extChartAt_symm (I := I) α).comp hsnd
      (fun _ hp => hp.2))
    exact (hu.comp hc (fun z hz => ⟨hz.1, mem_univ _⟩)).contDiffOn
  intro z hz
  obtain ⟨K, t, ht, hK⟩ := ((hS.mono (prod_mono subset_rfl interior_subset)).contDiffAt
    ((isOpen_Ioo.prod isOpen_interior).mem_nhds hz)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

end RicciFlow.Analysis.Heat.Evolving
