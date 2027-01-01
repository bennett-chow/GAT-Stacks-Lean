/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalPairing
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula
import DifferentialGeometry.Analysis.Viscosity.Parabolic
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import DifferentialGeometry.Analysis.Integration.Integral.DivergenceForm
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import DifferentialGeometry.Analysis.Integration.Lp.Lipschitz
import RicciFlow.Analysis.Calculus.LipschitzWeightedPairing

/-!
# Pairing monotonicity for Lipschitz viscosity subsolutions: the chart step

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19,
the Claim in its proof: `d/dt ∫ u_t v_t dg_t ≤ 0` for a barrier subsolution `u` and a conjugate
heat solution `v ≥ 0`. This file proves the chart-local half of the route through Ishii's
equivalence of viscosity and distributional solutions, for a viscosity heat subsolution `u` that
is locally Lipschitz in the chart coordinates.

Fix a family `g` of metrics smooth on `[a, b]` and a chart at `α`, with open chart slab
`Ω = (a, b) × interior (extChartAt I α).target`. Write `û(t, y) = u t (φ⁻¹ y)` for the chart
expression, `ρ` for the chart volume density, `A = (g^{ij})`, `Γ` for the chart Christoffel symbols
and `β_k = Σ_{ij} g^{ij} Γ_{ij}^k`.

## Results

* `chart_upper_test_of_isViscosityHeatSubsolutionOn`: a viscosity heat subsolution satisfies the
  Euclidean upper-test inequality in every chart (the tests of DifferentialGeometry's parabolic
  Ishii theorem).
* `heat_distribution_le_in_chart_of_isViscosityHeatSubsolutionOn`: if `û` is locally Lipschitz on
  `Ω`, then `û` is a distributional subsolution of the chart heat operator: for every `C²` test
  `φ ≥ 0` compactly supported in `Ω`,
  `-Σ_{ij} ∫ û ∂_j∂_i(g^{ij} φ) - ∫ û ∂_t φ - Σ_k ∫ û ∂_k(β_k φ) ≤ 0`.
* `chartBackwardHeat`: the backward heat operator with the volume potential in the chart,
  `∂_t f + Σ_{ij} g^{ij} (∂_i∂_j f - Σ_k Γ_{ij}^k ∂_k f) + (1/2) tr_g(∂_t g) f`, which is `-□* f`.
* `integral_chart_adjoint_eq_neg_integral_chartBackwardHeat`: the chart adjoint identity in weak
  form, `L*(ρ f) = -ρ (∂_t + Δ + (1/2) tr ∂_t g) f`, tested against any `w` locally Lipschitz on
  `Ω` (`L*` the formal adjoint of the chart heat operator).
* `integral_mul_chartBackwardHeat_nonneg_of_isViscosityHeatSubsolutionOn`: hence, for every `C²`
  function `f ≥ 0` compactly supported in `Ω`, `0 ≤ ∫ û ρ (∂_t + Δ + (1/2) tr ∂_t g) f`.

The pointwise identity `L*(ρ f) = ρ (□* f)` is used only in this weak form: the step from the
divergence-form identity of DifferentialGeometry to the trace form is an integration by parts
against the Lipschitz function, so no third derivative of the metric is needed.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory):
`heat_distribution_le_in_chart_of_isViscosityHeatSubsolutionOn` from
`conjugate_heat_distribution_le_in_chart_of_upper_tests` in
`Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Viscosity.lean`. Changes: the heat operator of a
smooth family of metrics and viscosity subsolutions in place of the conjugate heat operator and
upper test functions.
-/

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature (MetricFamilySmoothOn RealTimeInterval)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis chartGramMatrix partialDeriv
  extChartAt_symm_mem_trivializationAt_baseSet)
open DifferentialGeometry.Analysis.Parabolic (heatOperator IsViscosityHeatSubsolutionOn)
open RicciFlow.Analysis.Heat.SmoothKernel (leviCivitaFamily)
open RicciFlow.Analysis.LipschitzWeightedPairing
open scoped Topology ContDiff Manifold

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Bridge

variable [I.Boundaryless] [T2Space M]

/-- **The chart bridge for viscosity heat subsolutions.** A viscosity heat subsolution `u` of a
family `g` satisfies, at every point `z` of the chart slab `(a, b) × target` of the chart at `α`,
the Euclidean upper-test inequality of the chart heat operator: for every test `ψ` that is `C²`
at `z` and touches `û = u ∘ (id × φ⁻¹)` from above at `z` (a local maximum of `û - ψ`),
`∂_t ψ - Σ_{ij} g^{ij} (∂_i∂_j ψ - Σ_k Γ_{ij}^k ∂_k ψ) ≤ 0` at `z`. -/
theorem chart_upper_test_of_isViscosityHeatSubsolutionOn
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ} {a b : ℝ}
    (hvisc : IsViscosityHeatSubsolutionOn g u a b) (α : M) {z : ℝ × E}
    (hz : z ∈ Ioo a b ×ˢ (extChartAt I α).target) (ψ : ℝ × E → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ z)
    (hmax : IsLocalMax (fun w : ℝ × E => u w.1 ((extChartAt I α).symm w.2) - ψ w) z) :
    fderiv ℝ ψ z (1, 0) -
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g z.1) α i j z.2 *
          (fderiv ℝ (fderiv ℝ ψ) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
            ∑ k : Fin (Module.finrank ℝ E), chartChristoffel (g z.1) α i j k z.2 *
              fderiv ℝ ψ z (0, chartModelBasis E k)) ≤ 0 := by
  obtain ⟨t, w⟩ := z
  obtain ⟨ht, hw⟩ := hz
  simp only at ht hw ⊢
  set y : M := (extChartAt I α).symm w with hy_def
  have hysrc : y ∈ (extChartAt I α).source := (extChartAt I α).map_target hw
  have hyc : y ∈ (chartAt H α).source := by rwa [extChartAt_source] at hysrc
  have hyw : extChartAt I α y = w := (extChartAt I α).right_inv hw
  set m : ℝ := u t y - ψ (t, w) with hm_def
  let φ : ℝ × E → ℝ := fun q => ψ q + m
  have hφ : ContDiffAt ℝ 2 φ (t, w) := hψ.add contDiffAt_const
  let Ψ : ℝ → M → ℝ := fun s x => φ (s, extChartAt I α x)
  -- time derivative of the test at the contact point
  have hdt : HasDerivAt (fun s => Ψ s y) (fderiv ℝ ψ (t, w) (1, 0)) t := by
    have h1 := (hψ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
    have h2 := h1.add_const m
    simp only [Ψ, φ, hyw]
    exact h2
  -- spatial regularity
  have hspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (Ψ t) y := by
    have hs : ContDiffAt ℝ 2 (fun v : E => φ (t, v)) (extChartAt I α y) := by
      rw [hyw]
      exact hφ.comp w (contDiffAt_const.prodMk contDiffAt_id)
    exact hs.contMDiffAt.comp y (contMDiffAt_extChartAt' hyc)
  have hcontact : Ψ t y = u t y := by
    simp only [Ψ, φ, hyw, hm_def]
    ring
  have hupper : ∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a t}] (t, y), u p.1 p.2 ≤ Ψ p.1 p.2 := by
    apply nhdsWithin_le_nhds
    have hF : ContinuousAt (fun p : ℝ × M => (p.1, extChartAt I α p.2)) (t, y) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := (extChartAt I α : M → E))
        (f := (Prod.snd : ℝ × M → M)) (continuousAt_extChartAt' hysrc) continuousAt_snd)
    have hFz : (fun p : ℝ × M => (p.1, extChartAt I α p.2)) (t, y) = (t, w) := by
      simp only [hyw]
    have hmax' : ∀ᶠ p : ℝ × M in 𝓝 (t, y),
        u p.1 ((extChartAt I α).symm (extChartAt I α p.2)) - ψ (p.1, extChartAt I α p.2) ≤
          u t y - ψ (t, w) := by
      have h := hF.tendsto.eventually (hFz ▸ hmax)
      filter_upwards [h] with p hp
      rw [(extChartAt I α).right_inv hw] at hp
      exact hp
    have hsrc : ∀ᶠ p : ℝ × M in 𝓝 (t, y), p.2 ∈ (extChartAt I α).source :=
      continuousAt_snd.eventually ((isOpen_extChartAt_source α).mem_nhds hysrc)
    filter_upwards [hmax', hsrc] with p hp hps
    rw [(extChartAt I α).left_inv hps] at hp
    simp only [Ψ, φ, hm_def]
    linarith
  have hheat := hvisc t ⟨ht.1, ht.2.le⟩ y Ψ hdt.differentiableAt hspace hcontact hupper
  unfold heatOperator at hheat
  rw [hdt.deriv] at hheat
  have hlap := laplacian_time_slice_comp_extChartAt (g t) α hyc φ (by rwa [hyw])
  have hΨ : Ψ t = fun x => φ (t, extChartAt I α x) := rfl
  rw [hΨ, hlap, hyw] at hheat
  have hd1 : fderiv ℝ φ = fderiv ℝ ψ := by
    funext q
    exact fderiv_add_const m
  rw [hd1] at hheat
  exact hheat

open scoped Matrix.Norms.Elementwise in
/-- **The per-chart distributional inequality.** Let `g` be smooth on `[a, b]`, `u` a viscosity
heat subsolution, and `û = u ∘ (id × φ⁻¹)` locally Lipschitz on the chart slab
`Ω = (a, b) × interior (extChartAt I α).target`. For every `C²` test `φ ≥ 0` compactly supported
in `Ω` and every additive Haar measure `μ` on `ℝ × E`,
`-Σ_{ij} ∫ û ∂_j∂_i(g^{ij} φ) - ∫ û ∂_t φ - Σ_k ∫ û ∂_k(β_k φ) ≤ 0`, with
`β_k = Σ_{ij} g^{ij} Γ_{ij}^k`: DifferentialGeometry's parabolic Ishii theorem with the chart
coefficients, the tests supplied by `chart_upper_test_of_isViscosityHeatSubsolutionOn`. -/
theorem heat_distribution_le_in_chart_of_isViscosityHeatSubsolutionOn
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u : ℝ → M → ℝ} (hvisc : IsViscosityHeatSubsolutionOn g u a b) (α : M)
    (hu : LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I α).target)
      (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2)))
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo a b ×ˢ interior (extChartAt I α).target) (hφ0 : ∀ z, 0 ≤ φ z) :
    let A := fun w : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (g w.1) α i j w.2
    let beta := fun w : ℝ × E => fun k : Fin (Module.finrank ℝ E) =>
      ∑ i, ∑ j, A w i j * chartChristoffel (g w.1) α i j k w.2;
    -(∑ i, ∑ j, ∫ w, u w.1 ((extChartAt I α).symm w.2) *
        fderiv ℝ (fderiv ℝ (fun z => A z i j * φ z)) w
          (0, chartModelBasis E j) (0, chartModelBasis E i) ∂μ) -
      (∫ w, u w.1 ((extChartAt I α).symm w.2) * fderiv ℝ φ w (1, 0) ∂μ) -
      (∑ k, ∫ w, u w.1 ((extChartAt I α).symm w.2) *
        fderiv ℝ (fun z => beta z k * φ z) w (0, chartModelBasis E k) ∂μ) ≤ 0 := by
  classical
  let A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun w i j => chartInvGramOnE (I := I) (g w.1) α i j w.2
  let Gamma := fun w : ℝ × E => fun i j k : Fin (Module.finrank ℝ E) =>
    chartChristoffel (I := I) (g w.1) α i j k w.2
  let beta := fun w : ℝ × E => fun k : Fin (Module.finrank ℝ E) =>
    ∑ i, ∑ j, A w i j * Gamma w i j k
  let e := chartModelBasis E
  let bv := fun w : ℝ × E => e.equivFunL.symm (beta w)
  let Ω := Ioo a b ×ˢ interior (extChartAt I α).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_interior
  have hAc (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun w => A w i j) Ω := by
    have h := MetricFamilySmoothOn.chartInvGramOnE_contDiffOn (I := I) (M := M)
      (D := RealTimeInterval.closed a b hab) (g_fam := g) hg
      (J := (RealTimeInterval.closed a b hab).regular) Subset.rfl α i j
    exact h
  have hGc (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun w => Gamma w i j k) Ω := by
    have h := MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) (M := M)
      (D := RealTimeInterval.closed a b hab) (g_fam := g) hg
      (J := (RealTimeInterval.closed a b hab).regular) Subset.rfl
      (RealTimeInterval.closed a b hab).regular_isOpen.uniqueDiffOn α i j k
    exact h
  have hbetac (k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun w => beta w k) Ω :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hAc i j).mul (hGc i j k)
  have hb : ContDiffOn ℝ ∞ bv Ω :=
    e.equivFunL.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hbetac)
  have hbrepr (w : ℝ × E) (k : Fin (Module.finrank ℝ E)) : e.repr (bv w) k = beta w k := by
    change e.equivFun (e.equivFun.symm (beta w)) k = _
    rw [e.equivFun.apply_symm_apply]
  have hbexpand (w : ℝ × E) : ((0 : ℝ), bv w) = ∑ k, beta w k • (0, e k) := by
    change (0, e.equivFun.symm (beta w)) = _
    rw [Module.Basis.equivFun_symm_apply]
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero]
  have hop (w : ℝ × E) (D : (ℝ × E) →L[ℝ] ℝ) :
      D (1, bv w) = D (1, 0) + ∑ i, ∑ j, A w i j * ∑ k, Gamma w i j k * D (0, e k) := by
    have hsplit : D (1, bv w) = D (1, 0) + D (0, bv w) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit, hbexpand, map_sum]
    simp only [map_smul, smul_eq_mul, beta, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h := Analysis.Viscosity.parabolic_distribution_le_of_upper_tests_of_locallyLipschitzOn
    (μ := μ) e hΩ hu ((contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hAc i)).of_le
      (WithTop.coe_le_coe.mpr le_top))
    (fun w hw => chartInvGramOnE_posDef (g w.1) α (interior_subset hw.2))
    (hb.of_le (by norm_num)) (c := fun _ => 0)
    (LipschitzWith.const (0 : ℝ)).locallyLipschitz.locallyLipschitzOn
    (r := fun _ => 0) (LipschitzWith.const (0 : ℝ)).locallyLipschitz.locallyLipschitzOn
    (fun w hw ψ hψ hm => ?_) hφ hφc hφs hφ0
  · simp only [hbrepr, zero_mul, sub_zero, integral_zero, add_zero] at h
    exact h
  · have hupper := chart_upper_test_of_isViscosityHeatSubsolutionOn g hvisc α
      ⟨hw.1, interior_subset hw.2⟩ ψ (hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt hm
    change fderiv ℝ ψ w (1, 0) -
      (∑ i, ∑ j, A w i j * (fderiv ℝ (fderiv ℝ ψ) w (0, e i) (0, e j) -
        ∑ k, Gamma w i j k * fderiv ℝ ψ w (0, e k))) ≤ 0 at hupper
    simp only [zero_mul, add_zero]
    rw [hop]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hupper
    linarith only [hupper]

end Bridge

section Coefficients

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

/-- The chart volume density of a family smooth on `[a, b]` is smooth on the chart slab. -/
private theorem chartDensity_contDiffOn_slab (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) (α : M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => chartDensityOnE (g z.1) α z.2)
      (Ioo a b ×ˢ interior (extChartAt I α).target) :=
  (chartDensityOnE_family_contDiffOn hg (J := Ioo a b) subset_rfl α).mono
    (prod_mono subset_rfl interior_subset)

/-- The inverse chart Gram matrix of a family smooth on `[a, b]` is smooth on the chart slab. -/
private theorem chartInvGram_contDiffOn_slab (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => chartInvGramOnE (g z.1) α i j z.2)
      (Ioo a b ×ˢ interior (extChartAt I α).target) :=
  MetricFamilySmoothOn.chartInvGramOnE_contDiffOn (I := I) (M := M)
    (D := RealTimeInterval.closed a b hab) (g_fam := g) hg
    (J := (RealTimeInterval.closed a b hab).regular) Subset.rfl α i j

/-- The chart Christoffel symbols of a family smooth on `[a, b]` are smooth on the chart slab. -/
private theorem chartChristoffel_contDiffOn_slab (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => chartChristoffel (g z.1) α i j k z.2)
      (Ioo a b ×ˢ interior (extChartAt I α).target) :=
  MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) (M := M)
    (D := RealTimeInterval.closed a b hab) (g_fam := g) hg
    (J := (RealTimeInterval.closed a b hab).regular) Subset.rfl
    (RealTimeInterval.closed a b hab).regular_isOpen.uniqueDiffOn α i j k

/-- The time derivative of the chart volume density: `∂_t ρ = (1/2) tr_g(∂_t g) ρ` on the chart
slab. -/
private theorem chartDensity_time_deriv (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) (α : M) {z : ℝ × E}
    (hz : z ∈ Ioo a b ×ˢ interior (extChartAt I α).target) :
    fderiv ℝ (fun q : ℝ × E => chartDensityOnE (g q.1) α q.2) z (1, 0) =
      (1 / 2) * traceTimeDerivMetric I g z.1 ((extChartAt I α).symm z.2) *
        chartDensityOnE (g z.1) α z.2 := by
  have hΩ : IsOpen (Ioo a b ×ˢ interior (extChartAt I α).target) :=
    isOpen_Ioo.prod isOpen_interior
  have hG : ∀ (β : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) β p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) β).baseSet) := fun β i j =>
    MetricFamilySmoothOn.chartGramMatrix_contDiffOn
      (G := (leviCivitaFamily g).restrict (RealTimeInterval.closed a b hab)) hg subset_rfl β i j
  have h₁ := hasDerivAt_chartDensity_of_chartGram_contMDiffOn isOpen_Ioo hG hz.1 α
    (extChartAt_symm_mem_trivializationAt_baseSet α (interior_subset hz.2))
  have h₃ := (((chartDensity_contDiffOn_slab hab hg α).contDiffAt
    (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  exact h₃.unique h₁

/-- The divergence identity of the chart coefficients:
`Σ_i ∂_i(g^{ij} ρ) + β_j ρ = 0` on the chart slab. -/
private theorem chart_divergence_eq_zero (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) (α : M) {z : ℝ × E}
    (hz : z ∈ Ioo a b ×ˢ interior (extChartAt I α).target) (j : Fin (Module.finrank ℝ E)) :
    (∑ i, fderiv ℝ (fun q : ℝ × E => chartInvGramOnE (g q.1) α i j q.2 *
        chartDensityOnE (g q.1) α q.2) z (0, chartModelBasis E i)) +
      (∑ i, ∑ k, chartInvGramOnE (g z.1) α i k z.2 * chartChristoffel (g z.1) α i k j z.2) *
        chartDensityOnE (g z.1) α z.2 = 0 := by
  have hΩ : IsOpen (Ioo a b ×ˢ interior (extChartAt I α).target) :=
    isOpen_Ioo.prod isOpen_interior
  have hρ := chartDensity_contDiffOn_slab hab hg α
  have hρpos : 0 < chartDensityOnE (g z.1) α z.2 :=
    chartDensity_pos (g z.1) α
      (extChartAt_symm_mem_trivializationAt_baseSet α (interior_subset hz.2))
  have heq (i : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (fun q : ℝ × E => chartInvGramOnE (g q.1) α i j q.2 *
        chartDensityOnE (g q.1) α q.2) z (0, chartModelBasis E i) =
          partialDeriv i (fun y => chartDensityOnE (g z.1) α y *
            chartInvGramOnE (g z.1) α j i y) z.2 := by
    have hf := (((chartInvGram_contDiffOn_slab hab hg α i j).mul hρ).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
    have hc := hf.hasFDerivAt.comp z.2
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
    have hfun : (fun y => chartInvGramOnE (g z.1) α i j y * chartDensityOnE (g z.1) α y) =
          (fun y => chartDensityOnE (g z.1) α y * chartInvGramOnE (g z.1) α j i y) := by
      funext y
      rw [chartInvGramOnE_symm (g z.1) α i j y, mul_comm]
    have h := congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E i)) hc.fderiv
    simp only [Function.comp_def, id_eq] at h
    rw [hfun] at h
    simpa only [partialDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply] using h.symm
  simp_rw [heq]
  have h := chartContractedChristoffel_holds (g z.1) α z.2 j hz.2
  change (∑ i, ∑ k, chartInvGramOnE (g z.1) α i k z.2 * chartChristoffel (g z.1) α i k j z.2) =
    -(1 / chartDensityOnE (g z.1) α z.2) *
      ∑ i, partialDeriv i (fun y => chartDensityOnE (g z.1) α y *
        chartInvGramOnE (g z.1) α j i y) z.2 at h
  have hn := hρpos.ne'
  field_simp [hn] at h
  linarith only [h]

/-- The volume potential `(1/2) tr_g(∂_t g)` of a family smooth on `[a, b]` is continuous on the
chart slab: there it is `∂_t ρ / ρ`. -/
private theorem continuousOn_chart_potential (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) (α : M) :
    ContinuousOn (fun z : ℝ × E =>
      (1 / 2) * traceTimeDerivMetric I g z.1 ((extChartAt I α).symm z.2))
      (Ioo a b ×ˢ interior (extChartAt I α).target) := by
  have hΩ : IsOpen (Ioo a b ×ˢ interior (extChartAt I α).target) :=
    isOpen_Ioo.prod isOpen_interior
  have hρ := chartDensity_contDiffOn_slab hab hg α
  have hd : ContinuousOn (fun z : ℝ × E =>
      fderiv ℝ (fun q : ℝ × E => chartDensityOnE (g q.1) α q.2) z (1, 0))
      (Ioo a b ×ˢ interior (extChartAt I α).target) :=
    (hρ.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  refine (hd.div hρ.continuousOn fun z hz => (chartDensity_pos (g z.1) α
    (extChartAt_symm_mem_trivializationAt_baseSet α (interior_subset hz.2))).ne').congr ?_
  intro z hz
  have hpos : chartDensityOnE (g z.1) α z.2 ≠ 0 := (chartDensity_pos (g z.1) α
    (extChartAt_symm_mem_trivializationAt_baseSet α (interior_subset hz.2))).ne'
  change _ = fderiv ℝ (fun q : ℝ × E => chartDensityOnE (g q.1) α q.2) z (1, 0) /
    chartDensityOnE (g z.1) α z.2
  rw [chartDensity_time_deriv hab hg α hz, mul_div_assoc, div_self hpos, mul_one]

end Coefficients

section Adjoint

/-- **The backward heat operator with the volume potential, in a chart.** For `f : ℝ × E → ℝ`
and the chart at `α`,
`∂_t f + Σ_{ij} g^{ij} (∂_i∂_j f - Σ_k Γ_{ij}^k ∂_k f) + (1/2) tr_g(∂_t g) f`. At chart points
this is `∂_t f + Δ_{g_t} f + (1/2) tr_{g_t}(∂_t g_t) f = -□* f`, the operator whose kernel is the
conjugate heat equation of `IsConjugateHeatOn`. -/
def chartBackwardHeat (g : ℝ → SmoothRiemannianMetric I M) (α : M) (f : ℝ × E → ℝ)
    (z : ℝ × E) : ℝ :=
  fderiv ℝ f z (1, 0) +
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      chartInvGramOnE (g z.1) α i j z.2 *
        (fderiv ℝ (fderiv ℝ f) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
          ∑ k : Fin (Module.finrank ℝ E), chartChristoffel (g z.1) α i j k z.2 *
            fderiv ℝ f z (0, chartModelBasis E k)) +
    (1 / 2) * traceTimeDerivMetric I g z.1 ((extChartAt I α).symm z.2) * f z

/-- The chart backward heat operator vanishes off the topological support of `f`. -/
theorem chartBackwardHeat_eq_zero_of_notMem_tsupport (g : ℝ → SmoothRiemannianMetric I M)
    (α : M) {f : ℝ × E → ℝ} {z : ℝ × E} (hz : z ∉ tsupport f) :
    chartBackwardHeat g α f z = 0 := by
  have h0 : f z = 0 := image_eq_zero_of_notMem_tsupport hz
  have h1 : fderiv ℝ f z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have h2 : fderiv ℝ (fderiv ℝ f) z = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hz (tsupport_fderiv_subset ℝ h))
  simp only [chartBackwardHeat, h0, h1, h2, zero_apply, mul_zero, sub_zero,
    Finset.sum_const_zero, add_zero]

/-- The chart backward heat operator of a `C²` function is continuous on the chart slab of a
family smooth on `[a, b]`. -/
theorem continuousOn_chartBackwardHeat {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hab : a ≤ b) (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) (α : M)
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContinuousOn (chartBackwardHeat g α f) (Ioo a b ×ˢ interior (extChartAt I α).target) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hd2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  refine ((hd1.clm_apply continuous_const).continuousOn.add ?_).add
    ((continuousOn_chart_potential hab hg α).mul hf.continuous.continuousOn)
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  refine (chartInvGram_contDiffOn_slab hab hg α i j).continuousOn.mul
    (((hd2.clm_apply continuous_const).clm_apply continuous_const).continuousOn.sub ?_)
  exact continuousOn_finsetSum _ fun k _ =>
    (chartChristoffel_contDiffOn_slab hab hg α i j k).continuousOn.mul
      (hd1.clm_apply continuous_const).continuousOn

/-- Exchange of a double sum with an inner sum. -/
private theorem sum_sum_mul_sum_eq {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (d : ι → ℝ) :
    ∑ i, ∑ j, A i j * ∑ k, Γ i j k * d k = ∑ k, (∑ i, ∑ j, A i j * Γ i j k) * d k := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The chart adjoint identity, weak form.** Let `g` be smooth on `[a, b]`, `ρ`, `A`, `β` the
chart density, inverse Gram matrix and contracted Christoffel symbols of the chart at `α`, `w`
locally Lipschitz on the chart slab `Ω`, and `f` a `C²` function compactly supported in `Ω`.
Then, for every additive Haar measure `μ` on `ℝ × E`,
`-Σ_{ij} ∫ w ∂_j∂_i(g^{ij} ρ f) - ∫ w ∂_t(ρ f) - Σ_k ∫ w ∂_k(β_k ρ f) = -∫ w ρ (□_- f)`, with
`□_- = chartBackwardHeat` (`= -□*`): the formal adjoint of the chart heat operator applied to
`ρ f` is `-ρ □_- f = ρ □* f`. -/
theorem integral_chart_adjoint_eq_neg_integral_chartBackwardHeat
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) (α : M)
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {w : ℝ × E → ℝ} (hw : LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I α).target) w)
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ioo a b ×ˢ interior (extChartAt I α).target) :
    -(∑ i, ∑ j, ∫ z, w z * fderiv ℝ (fderiv ℝ (fun q : ℝ × E =>
        chartInvGramOnE (g q.1) α i j q.2 * (chartDensityOnE (g q.1) α q.2 * f q))) z
          (0, chartModelBasis E j) (0, chartModelBasis E i) ∂μ) -
      (∫ z, w z * fderiv ℝ (fun q : ℝ × E => chartDensityOnE (g q.1) α q.2 * f q) z (1, 0) ∂μ) -
      (∑ k, ∫ z, w z * fderiv ℝ (fun q : ℝ × E =>
        (∑ i, ∑ j, chartInvGramOnE (g q.1) α i j q.2 * chartChristoffel (g q.1) α i j k q.2) *
          (chartDensityOnE (g q.1) α q.2 * f q)) z (0, chartModelBasis E k) ∂μ) =
      -∫ z, w z * chartDensityOnE (g z.1) α z.2 * chartBackwardHeat g α f z ∂μ := by
  classical
  have hΩ : IsOpen (Ioo a b ×ˢ interior (extChartAt I α).target) :=
    isOpen_Ioo.prod isOpen_interior
  have hρ := chartDensity_contDiffOn_slab hab hg α
  have hA := chartInvGram_contDiffOn_slab hab hg α
  have hdiv (z : ℝ × E) (hz : z ∈ Ioo a b ×ˢ interior (extChartAt I α).target)
      (j : Fin (Module.finrank ℝ E)) :
      (∑ i, fderiv ℝ (fun q : ℝ × E => chartInvGramOnE (g q.1) α i j q.2 *
        chartDensityOnE (g q.1) α q.2) z (0, chartModelBasis E i)) +
      (∑ i, ∑ k, chartInvGramOnE (g z.1) α i k z.2 * chartChristoffel (g z.1) α i k j z.2) *
        chartDensityOnE (g z.1) α z.2 = 0 := chart_divergence_eq_zero hab hg α hz j
  have hDG : -(∑ i, ∑ j, ∫ z, w z * fderiv ℝ (fderiv ℝ (fun q : ℝ × E =>
        chartInvGramOnE (g q.1) α i j q.2 * (chartDensityOnE (g q.1) α q.2 * f q))) z
          (0, chartModelBasis E j) (0, chartModelBasis E i) ∂μ) -
      (∫ z, w z * fderiv ℝ (fun q : ℝ × E => chartDensityOnE (g q.1) α q.2 * f q) z (1, 0) ∂μ) -
      (∑ k, ∫ z, w z * fderiv ℝ (fun q : ℝ × E =>
        (∑ i, ∑ j, chartInvGramOnE (g q.1) α i j q.2 * chartChristoffel (g q.1) α i j k q.2) *
          (chartDensityOnE (g q.1) α q.2 * f q)) z (0, chartModelBasis E k) ∂μ) +
      (∫ z, (1 / 2) * traceTimeDerivMetric I g z.1 ((extChartAt I α).symm z.2) * w z *
        (chartDensityOnE (g z.1) α z.2 * f z) ∂μ) =
      (∑ i, ∑ j, ∫ z, (chartInvGramOnE (g z.1) α i j z.2 * chartDensityOnE (g z.1) α z.2) *
        lineDeriv ℝ w z (0, chartModelBasis E j) * fderiv ℝ f z (0, chartModelBasis E i) ∂μ) -
      ∫ z, chartDensityOnE (g z.1) α z.2 * w z * fderiv ℝ f z (1, 0) ∂μ :=
    Analysis.integral_weighted_parabolic_adjoint_eq_divergence (μ := μ) hΩ hw
      (A := fun i j z => chartInvGramOnE (g z.1) α i j z.2)
      (b := fun k z => ∑ i, ∑ j, chartInvGramOnE (g z.1) α i j z.2 *
        chartChristoffel (g z.1) α i j k z.2)
      (ρ := fun z => chartDensityOnE (g z.1) α z.2)
      (c := fun z => (1 / 2) * traceTimeDerivMetric I g z.1 ((extChartAt I α).symm z.2))
      (fun i j => ((hA i j).mul hρ).of_le (WithTop.coe_le_coe.mpr le_top))
      (hρ.of_le (by norm_num)) (fun i => (0, chartModelBasis E i))
      (fun j => (0, chartModelBasis E j)) (1, 0) hdiv
      (fun z hz => chartDensity_time_deriv hab hg α hz) hf hfc hfs
  have hIBP := sum_integral_weighted_lineDeriv_mul_fderiv_eq (μ := μ) hΩ hw
    (A := fun i j z => chartInvGramOnE (g z.1) α i j z.2)
    (ρ := fun z => chartDensityOnE (g z.1) α z.2)
    (b := fun k z => ∑ i, ∑ j, chartInvGramOnE (g z.1) α i j z.2 *
      chartChristoffel (g z.1) α i j k z.2)
    (fun i j => ((hA i j).mul hρ).of_le (by norm_num))
    (fun i j z => chartInvGramOnE_symm (g z.1) α i j z.2)
    (fun i => (0, chartModelBasis E i)) hdiv hf hfc hfs
  -- integrability of the three parts of the right side
  have hKΩ := hfs
  have hK : IsCompact (tsupport f) := hfc
  have hd1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hlap : ContinuousOn (fun z : ℝ × E =>
      (∑ i, ∑ j, chartInvGramOnE (g z.1) α i j z.2 *
        fderiv ℝ (fderiv ℝ f) z (0, chartModelBasis E i) (0, chartModelBasis E j)) -
      ∑ k, (∑ i, ∑ j, chartInvGramOnE (g z.1) α i j z.2 * chartChristoffel (g z.1) α i j k z.2) *
        fderiv ℝ f z (0, chartModelBasis E k)) (Ioo a b ×ˢ interior (extChartAt I α).target) := by
    have hd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hA i j).continuousOn.mul
        ((hd2.clm_apply continuous_const).clm_apply continuous_const).continuousOn).sub
      (continuousOn_finsetSum _ fun k _ => ?_)
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hA i j).continuousOn.mul (chartChristoffel_contDiffOn_slab hab hg α i j k).continuousOn).mul
        (hd1.clm_apply continuous_const).continuousOn
  have hzero (z : ℝ × E) (hz : z ∉ tsupport f) :
      f z = 0 ∧ fderiv ℝ f z = 0 ∧ fderiv ℝ (fderiv ℝ f) z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz,
      fderiv_of_notMem_tsupport ℝ (fun h => hz (tsupport_fderiv_subset ℝ h))⟩
  have hi₁ : Integrable (fun z => chartDensityOnE (g z.1) α z.2 * w z * fderiv ℝ f z (1, 0)) μ :=
    integrable_of_continuousOn_of_eq_zero_off hΩ hK hKΩ
      ((hρ.continuousOn.mul hw.continuousOn).mul (hd1.clm_apply continuous_const).continuousOn)
      fun z hz => by simp only [(hzero z hz).2.1, zero_apply, mul_zero]
  have hi₂ : Integrable (fun z => w z * chartDensityOnE (g z.1) α z.2 *
      ((∑ i, ∑ j, chartInvGramOnE (g z.1) α i j z.2 *
        fderiv ℝ (fderiv ℝ f) z (0, chartModelBasis E i) (0, chartModelBasis E j)) -
      ∑ k, (∑ i, ∑ j, chartInvGramOnE (g z.1) α i j z.2 * chartChristoffel (g z.1) α i j k z.2) *
        fderiv ℝ f z (0, chartModelBasis E k))) μ :=
    integrable_of_continuousOn_of_eq_zero_off hΩ hK hKΩ
      ((hw.continuousOn.mul hρ.continuousOn).mul hlap)
      fun z hz => by
        simp only [(hzero z hz).2.1, (hzero z hz).2.2, zero_apply, mul_zero,
          Finset.sum_const_zero, sub_zero]
  have hi₃ : Integrable (fun z => (1 / 2) * traceTimeDerivMetric I g z.1
      ((extChartAt I α).symm z.2) * w z * (chartDensityOnE (g z.1) α z.2 * f z)) μ :=
    integrable_of_continuousOn_of_eq_zero_off hΩ hK hKΩ
      (((continuousOn_chart_potential hab hg α).mul hw.continuousOn).mul
        (hρ.continuousOn.mul hf.continuous.continuousOn))
      fun z hz => by simp only [(hzero z hz).1, mul_zero]
  have hsplit : ∫ z, w z * chartDensityOnE (g z.1) α z.2 * chartBackwardHeat g α f z ∂μ =
      (∫ z, chartDensityOnE (g z.1) α z.2 * w z * fderiv ℝ f z (1, 0) ∂μ) +
      (∫ z, w z * chartDensityOnE (g z.1) α z.2 *
        ((∑ i, ∑ j, chartInvGramOnE (g z.1) α i j z.2 *
          fderiv ℝ (fderiv ℝ f) z (0, chartModelBasis E i) (0, chartModelBasis E j)) -
        ∑ k, (∑ i, ∑ j, chartInvGramOnE (g z.1) α i j z.2 *
          chartChristoffel (g z.1) α i j k z.2) * fderiv ℝ f z (0, chartModelBasis E k)) ∂μ) +
      ∫ z, (1 / 2) * traceTimeDerivMetric I g z.1 ((extChartAt I α).symm z.2) * w z *
        (chartDensityOnE (g z.1) α z.2 * f z) ∂μ := by
    have h12 := integral_add hi₁ hi₂
    have h123 := integral_add (hi₁.add hi₂) hi₃
    simp only [Pi.add_apply] at h123
    rw [← h12, ← h123]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [chartBackwardHeat, mul_sub, Finset.sum_sub_distrib]
    rw [sum_sum_mul_sum_eq (fun i j => chartInvGramOnE (g z.1) α i j z.2)
      (fun i j k => chartChristoffel (g z.1) α i j k z.2)
      (fun k => fderiv ℝ f z (0, chartModelBasis E k))]
    ring
  rw [hsplit]
  linarith only [hDG, hIBP]

/-- **Step 2: the chart inequality.** Let `g` be smooth on `[a, b]`, `u` a viscosity heat
subsolution with `û = u ∘ (id × φ⁻¹)` locally Lipschitz on the chart slab `Ω` of the chart at
`α`, and `f ≥ 0` a `C²` function compactly supported in `Ω`. Then for every additive Haar measure
`μ` on `ℝ × E`, `0 ≤ ∫ û ρ (□_- f) dμ` with `□_- = chartBackwardHeat` the chart form of
`∂_t + Δ + (1/2) tr ∂_t g = -□*`. -/
theorem integral_mul_chartBackwardHeat_nonneg_of_isViscosityHeatSubsolutionOn [I.Boundaryless]
    [T2Space M] [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u : ℝ → M → ℝ} (hvisc : IsViscosityHeatSubsolutionOn g u a b) (α : M)
    (hu : LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I α).target)
      (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2)))
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ioo a b ×ˢ interior (extChartAt I α).target) (hf0 : ∀ z, 0 ≤ f z) :
    0 ≤ ∫ z, u z.1 ((extChartAt I α).symm z.2) * chartDensityOnE (g z.1) α z.2 *
      chartBackwardHeat g α f z ∂μ := by
  have hΩ : IsOpen (Ioo a b ×ˢ interior (extChartAt I α).target) :=
    isOpen_Ioo.prod isOpen_interior
  have hρ := chartDensity_contDiffOn_slab hab hg α
  have hs : tsupport (fun z : ℝ × E => chartDensityOnE (g z.1) α z.2 * f z) ⊆
      Ioo a b ×ˢ interior (extChartAt I α).target := tsupport_mul_subset_right.trans hfs
  have hφ : ContDiff ℝ 2 (fun z : ℝ × E => chartDensityOnE (g z.1) α z.2 * f z) :=
    ((hρ.of_le (by norm_num)).mul hf.contDiffOn).contDiff_of_tsupport_subset hΩ hs
  have hφ0 (z : ℝ × E) : 0 ≤ chartDensityOnE (g z.1) α z.2 * f z :=
    mul_nonneg (Real.sqrt_nonneg _) (hf0 z)
  have h1 := heat_distribution_le_in_chart_of_isViscosityHeatSubsolutionOn g hab hg hvisc α hu μ
    hφ hfc.mul_left hs hφ0
  have h2 := integral_chart_adjoint_eq_neg_integral_chartBackwardHeat hab hg α μ hu hf hfc hfs
  simp only at h1
  linarith only [h1, h2]

end Adjoint

end RicciFlow.Analysis.Heat.Evolving
