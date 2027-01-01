/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.MetricFlowRescaleChartSplit
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding

/-! # (c3) `MetricFlowRescaleChartHeatStatement`: the heat field of the scaled chart (J366)

Bamler II, arXiv:2008.09298v2, Lemma 3.4 (parabolic rescaling) and Definition 9.11 (4) (regular
charts); used in Bamler III, arXiv:2009.03243v2, the reduction to `T_∞ > 1` (l.4471–4480).

For a regular chart `d` of `F^{λ, 0}` with metrics `g'_{t'}`, the scaled chart
`rescaleChart d` of `F` has metrics `g_t = λ⁻² g'_{λ² t}`. Condition (4) for it:

1. a bounded heat flow `u` of `F|J` is a bounded heat flow `u'` of `F^{λ, 0}|λ² J`
   (`rescaleHeatFlow`; the kernels correspond by `map_symm_parabolicRescale_kernel`);
2. `λ² J` is order connected and left open, so condition (4) of `d` gives that
   `v'(t', y) = v(λ⁻² t', y)` solves `∂_{t'} v' = Δ_{g'_{t'}} v'`;
3. `Δ_{λ⁻² g'} = λ² Δ_{g'}` (`laplacianAt_leviCivitaFamily_scaleMetric_comp_mul`, from
   `lcConn_scaleMetric` and `laplacian_scaleMetric`) and the chain rule along `t ↦ λ² t` give
   `∂_t v = λ² Δ_{g'_{λ² t}} v = Δ_{g_t} v` (`isHeatOn_scaleMetric_comp_mul`).

`metricFlowRescaleChartHeat` proves (c3) outright, and
`noncollapsedSpacetimeStarCoverFinite_of_rescaleChartConjugate` gives (F) over Assumption 15.6 at
`Δ = 4`, (W), (R1) and the remaining child (c4) `MetricFlowRescaleChartConjugateStatement`.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'`,
`NashRowOriginalRadius*`, `Lem_tdrrm`(g), SC / FX inputs or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciFlow.Bamler.Structure

open MetricFlowRescaleChartAux

attribute [local instance] borelOf

/-! ## Parabolic scaling of classical heat solutions (general) -/

section HeatScale

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- **Laplacian of a parabolically rescaled family**: for `κ > 0`,
`Δ_{κ⁻¹ g_{κ t}} f = κ Δ_{g_{κ t}} f` for smooth `f` (the Levi-Civita connection is scale
invariant and the gradient scales by `κ`). -/
theorem laplacianAt_leviCivitaFamily_scaleMetric_comp_mul (g : ℝ → SmoothRiemannianMetric IM M)
    {κ : ℝ} (hκ : 0 < κ) (t : ℝ) {f : M → ℝ} (hf : ContMDiff IM 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    laplacianAt (leviCivitaFamily fun τ => scaleMetric κ⁻¹ (inv_pos.mpr hκ) (g (κ * τ))) t f x =
      κ * laplacianAt (leviCivitaFamily g) (κ * t) f x := by
  simp only [laplacianAt, leviCivitaFamily, LeviCivita_eq_leviCivitaConnectionOfMetric,
    lcConn_scaleMetric]
  rw [laplacian_scaleMetric κ⁻¹ (inv_pos.mpr hκ) _ _ (gradientFun_mdiffAt (g (κ * t)) hf x),
    inv_inv]

/-- **A classical heat solution under parabolic rescaling**: if `w` solves the heat equation of
`g` on `[κ a, κ b]`, then `(τ, y) ↦ w (κ τ) y` solves the heat equation of
`τ ↦ κ⁻¹ g_{κ τ}` on `[a, b]`. -/
theorem isHeatOn_scaleMetric_comp_mul {g : ℝ → SmoothRiemannianMetric IM M} {w : ℝ → M → ℝ}
    {a b κ : ℝ} (hκ : 0 < κ) (hab : a ≤ b)
    (h : IsHeatOn (RealTimeInterval.closed (κ * a) (κ * b)
      (mul_le_mul_of_nonneg_left hab hκ.le)) (leviCivitaFamily g) w) :
    IsHeatOn (RealTimeInterval.closed a b hab)
      (leviCivitaFamily fun τ => scaleMetric κ⁻¹ (inv_pos.mpr hκ) (g (κ * τ)))
      (fun τ y => w (κ * τ) y) := by
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞
      (fun z : ℝ × M => (κ * z.1, z.2)) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hIoo : ∀ t ∈ Ioo a b, κ * t ∈ Ioo (κ * a) (κ * b) := fun t ht =>
    ⟨mul_lt_mul_of_pos_left ht.1 hκ, mul_lt_mul_of_pos_left ht.2 hκ⟩
  have hIcc : ∀ t ∈ Icc a b, κ * t ∈ Icc (κ * a) (κ * b) := fun t ht =>
    ⟨mul_le_mul_of_nonneg_left ht.1 hκ.le, mul_le_mul_of_nonneg_left ht.2 hκ.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.jointSmooth.comp hT.contMDiffOn fun z hz => ⟨hIoo z.1 hz.1, trivial⟩
  · exact h.jointCont.comp hT.continuous.continuousOn fun z hz => ⟨hIcc z.1 hz.1, trivial⟩
  · intro t ht
    exact h.sliceSmooth (κ * t) (hIcc t ht)
  · intro t ht x
    have ht' : t ∈ Ioo a b := ht
    have hlin : HasDerivAt (fun s : ℝ => κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have h1 := (h.equation (κ * t) (hIoo t ht') x).comp t hlin
    have hlap := laplacianAt_leviCivitaFamily_scaleMetric_comp_mul g hκ t
      (h.sliceSmooth (κ * t) (hIcc t (Ioo_subset_Icc_self ht'))) x
    refine h1.congr_deriv ?_
    rw [hlap]
    simp only [zero_mul, add_zero]
    ring

end HeatScale

/-! ## Heat flows under parabolic rescaling of a metric flow -/

section HeatFlowRescale

variable {I : Set ℝ}

/-- A heat flow of `F|J` as a heat flow of the rescaled restriction `F^{c, t₀}|_{c² (J - t₀)}`
(general scale; the `c = 1` case is `shiftHeatFlow`). -/
def rescaleHeatFlow {F : MetricFlow.{u} I} {c : ℝ≥0} [NeZero c] {t₀ : ℝ} {J : Set ℝ}
    (hJ : J ⊆ I) (hK : parabolicTimes J c t₀ ⊆ parabolicTimes I c t₀)
    (u : (F.restrict hJ).HeatFlow) : ((F.parabolicRescale c t₀).restrict hK).HeatFlow where
  value t' x := u.value ⟨((t' : ℝ) - t₀) / (c : ℝ) ^ 2, t'.2⟩
    ((F.parabolicRescaleEquiv c t₀ ⟨t', hK t'.2⟩).symm x)
  integrable s' t' hst x := by
    have hle : (⟨((s' : ℝ) - t₀) / (c : ℝ) ^ 2, s'.2⟩ : J) ≤
        ⟨((t' : ℝ) - t₀) / (c : ℝ) ^ 2, t'.2⟩ := by
      have h0 : (s' : ℝ) ≤ t' := hst
      change ((s' : ℝ) - t₀) / (c : ℝ) ^ 2 ≤ ((t' : ℝ) - t₀) / (c : ℝ) ^ 2
      exact div_le_div_of_nonneg_right (sub_le_sub_right h0 _) (sq_scale_pos (c := c)).le
    have h2 := F.map_symm_parabolicRescale_kernel c t₀ (s' := ⟨s', hK s'.2⟩)
      (t' := ⟨t', hK t'.2⟩) hst x
    have h3 := (congrArg (fun μ => Integrable
      (u.value ⟨((s' : ℝ) - t₀) / (c : ℝ) ^ 2, s'.2⟩) μ) h2).mpr (u.integrable _ _ hle _)
    exact (integrable_map_equiv _ _).1 h3
  reproduction s' t' hst x := by
    have hle : (⟨((s' : ℝ) - t₀) / (c : ℝ) ^ 2, s'.2⟩ : J) ≤
        ⟨((t' : ℝ) - t₀) / (c : ℝ) ^ 2, t'.2⟩ := by
      have h0 : (s' : ℝ) ≤ t' := hst
      change ((s' : ℝ) - t₀) / (c : ℝ) ^ 2 ≤ ((t' : ℝ) - t₀) / (c : ℝ) ^ 2
      exact div_le_div_of_nonneg_right (sub_le_sub_right h0 _) (sq_scale_pos (c := c)).le
    have h2 := F.map_symm_parabolicRescale_kernel c t₀ (s' := ⟨s', hK s'.2⟩)
      (t' := ⟨t', hK t'.2⟩) hst x
    have h4 := integral_map_equiv (μ := (F.parabolicRescale c t₀).kernel _ _ hst x)
      (F.parabolicRescaleEquiv c t₀ ⟨s', hK s'.2⟩).symm (u.value ⟨_, s'.2⟩)
    rw [h2] at h4
    exact (u.reproduction _ _ hle _).trans h4

end HeatFlowRescale

/-! ## Condition (4) of the scaled chart -/

namespace MetricFlowRescaleChartAux

variable {I : Set ℝ} {F : MetricFlow.{0} I} {lam : ℝ≥0} [NeZero lam]

/-- The scaled slice at the original time of a chart time `t'` is the rescaling inverse of the
chart slice at `t'`. -/
theorem rescaleChartSlice_eq (d : (F.parabolicRescale lam 0).RegularChart) (t' : ℝ)
    (ht' : t' ∈ d.times) (hτ : (t' - 0) / (lam : ℝ) ^ 2 ∈ rescaleChartTimes d)
    (y : d.Carrier) :
    rescaleChartSlice d ⟨_, hτ⟩ y =
      (F.parabolicRescaleEquiv lam 0 ⟨t', d.times_subset ht'⟩).symm (d.slice ⟨t', ht'⟩ y) := by
  have key : ∀ (a : ℝ) (ha : a ∈ d.times), a = t' →
      ∀ hpre : parabolicPreTime (⟨a, d.times_subset ha⟩ : parabolicTimes I lam 0) =
        ⟨(t' - 0) / (lam : ℝ) ^ 2, rescaleChartTimes_subset d hτ⟩,
      F.sliceCongr hpre ((F.parabolicRescaleEquiv lam 0 _).symm (d.slice ⟨a, ha⟩ y)) =
        (F.parabolicRescaleEquiv lam 0 ⟨t', d.times_subset ht'⟩).symm
          (d.slice ⟨t', ht'⟩ y) := by
    rintro a ha rfl hpre
    rfl
  exact key _ hτ
    (by simp only [sub_zero]; exact mul_div_cancel₀ _ (sq_scale_pos (c := lam)).ne') _

/-- **Condition (4) for the scaled chart** (child (c3) of (b2-i)). -/
theorem rescaleChartHeat (d : (F.parabolicRescale lam 0).RegularChart) : RescaleChartHeat d := by
  intro J hJ hJord hJleft u hu v hv c hc b hb hcb
  have hl := sq_scale_pos (c := lam)
  have hpost : ∀ τ ∈ J, (lam : ℝ) ^ 2 * τ ∈ parabolicTimes J lam 0 := by
    intro τ hτ
    change ((lam : ℝ) ^ 2 * τ - 0) / (lam : ℝ) ^ 2 ∈ J
    rwa [sq_mul_div_sq]
  have hKd : parabolicTimes J lam 0 ⊆ d.times := by
    intro t' ht'
    have h1 : (lam : ℝ) ^ 2 * ((t' - 0) / (lam : ℝ) ^ 2) ∈ d.times :=
      hJ (a := (t' - 0) / (lam : ℝ) ^ 2) ht'
    rwa [sub_zero, mul_div_cancel₀ _ hl.ne'] at h1
  have hKord : (parabolicTimes J lam 0).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    exact hJord.out hx hy ⟨div_le_div_of_nonneg_right (sub_le_sub_right hz.1 _) hl.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hz.2 _) hl.le⟩
  have hKleft : ∀ t ∈ parabolicTimes J lam 0, ∃ s ∈ parabolicTimes J lam 0, s < t := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := hJleft _ ht
    refine ⟨(lam : ℝ) ^ 2 * s, hpost s hs, ?_⟩
    have h1 := mul_lt_mul_of_pos_left hst hl
    simp only [sub_zero] at h1
    rwa [mul_div_cancel₀ _ hl.ne'] at h1
  let u' := rescaleHeatFlow (F := F) (c := lam) (t₀ := 0)
    (hJ.trans (rescaleChartTimes_subset d)) (hKd.trans d.times_subset) u
  let v' : ℝ → d.Carrier → ℝ := fun t' y => v ((t' - 0) / (lam : ℝ) ^ 2) y
  have hv' : ∀ (t' : ℝ) (ht' : t' ∈ parabolicTimes J lam 0) (y : d.Carrier),
      v' t' y = u'.value ⟨t', ht'⟩ (d.slice ⟨t', hKd ht'⟩ y) := by
    intro t' ht' y
    change v ((t' - 0) / (lam : ℝ) ^ 2) y = _
    rw [hv _ ht' y]
    exact congrArg (u.value _)
      (rescaleChartSlice_eq d t' (hKd ht') (hJ (a := (t' - 0) / (lam : ℝ) ^ 2) ht') y)
  have hbd : ∃ C : ℝ, ∀ t y, |u'.value t y| ≤ C := by
    obtain ⟨C, hC⟩ := hu
    exact ⟨C, fun t y => hC _ _⟩
  have hheat := d.heat _ hKd hKord hKleft u' hbd v' hv' _ (hpost c hc) _ (hpost b hb)
    (mul_le_mul_of_nonneg_left hcb hl.le)
  have hsc := isHeatOn_scaleMetric_comp_mul hl hcb hheat
  have hfun : (fun τ y => v' ((lam : ℝ) ^ 2 * τ) y) = v := by
    funext τ y
    simp only [v', sq_mul_div_sq]
  rw [hfun] at hsc
  exact hsc

end MetricFlowRescaleChartAux

/-- **Child (c3) of (b2-i) proved**: the heat field (4) of the scaled chart. -/
theorem metricFlowRescaleChartHeat : MetricFlowRescaleChartHeatStatement :=
  fun _ _ _ d => rescaleChartHeat d

/-- **(F) over Assumption 15.6 at `Δ = 4`, (W), (R1) and the conjugate field child (c4)** of
(b2-i) ((c2) and (c3) proved). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_rescaleChartConjugate
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hconj : MetricFlowRescaleChartConjugateStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_rescaleChartFields hcsr hW hR1
    metricFlowRescaleChartHeat hconj

/-! ## (c4) split: the conjugate field of the scaled chart over two general children -/

/-- **Child (c4-i) of (b2-i): classical conjugate heat solutions under parabolic rescaling.**
If `w` solves `-∂_t w = Δ_{g_t} w + ½ tr_{g_t}(∂_t g_t) w` on `[κ a, κ b]`, then for every constant
`A` the function `(τ, y) ↦ A w(κ τ, y)` solves the conjugate heat equation of
`τ ↦ κ⁻¹ g_{κ τ}` on `[a, b]`.
In TeX: $\partial_\tau (A w_{\kappa\tau}) = \kappa A (\partial_t w)_{\kappa\tau}$,
$\Delta_{\kappa^{-1} g} = \kappa \Delta_g$ and
$\mathrm{tr}_{\kappa^{-1}g_{\kappa\tau}} \partial_\tau(\kappa^{-1} g_{\kappa\tau})
= \kappa\,\mathrm{tr}_{g}(\partial_t g)_{\kappa\tau}$.
*Why true:* `laplacianAt_leviCivitaFamily_scaleMetric_comp_mul` (here, `sliceLaplacian` is
`laplacianAt (leviCivitaFamily g)` by `rfl`), `laplacian_const_smul`, and the trace scaling:
the chart Gram matrix of `κ⁻¹ g` is `κ⁻¹` times that of `g` (`scaleMetric_inner`), so its inverse
is `κ` times, and `deriv (fun s => κ⁻¹ G(κ s)) t = G'(κ t)` (`deriv_comp_mul_left`,
`deriv_const_mul_field'`); the joint fields as in `isHeatOn_scaleMetric_comp_mul`.
*Size:* 70–110 lines. -/
def ConjugateHeatParabolicScaleStatement : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (w : ℝ → M → ℝ) (a b κ A : ℝ) (hκ : 0 < κ),
    IsConjugateHeatOn g (κ * a) (κ * b) w →
      IsConjugateHeatOn (fun τ => scaleMetric κ⁻¹ (inv_pos.mpr hκ) (g (κ * τ))) a b
        (fun τ y => A * w (κ * τ) y)

/-- **Child (c4-ii) of (b2-i): densities under metric scaling.** For `λ > 0`,
`(λ^n f) dvol_{λ⁻² g} = f dvol_g` on an `n`-manifold.
*Why true:* `volume_scaleMetric`: `dvol_{λ⁻² g} = (√(λ⁻²))^n dvol_g = λ^{-n} dvol_g`, then
`withDensity_smul_measure`-type algebra and `ENNReal.ofReal_mul` (`λ^n ≥ 0`).
*Size:* 15–30 lines. -/
def ScaleMetricVolumeDensityStatement : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (lam : ℝ) (hlam : 0 < (lam ^ 2)⁻¹) (f : M → ℝ),
    (riemannianVolumeMeasure (𝓡 n) M (scaleMetric (lam ^ 2)⁻¹ hlam g)).withDensity
        (fun y => ENNReal.ofReal (|lam| ^ n * f y)) =
      (riemannianVolumeMeasure (𝓡 n) M g).withDensity fun y => ENNReal.ofReal (f y)

/-- **Child (c4-ii) proved**: `(λ^n f) dvol_{λ⁻² g} = f dvol_g`. -/
theorem scaleMetricVolumeDensity : ScaleMetricVolumeDensityStatement := by
  intro n M _ _ _ _ _ g lam hlam f
  have hlam0 : 0 < |lam| := by
    refine abs_pos.mpr ?_
    rintro rfl
    simp at hlam
  have ha : ENNReal.ofReal (Real.sqrt (lam ^ 2)⁻¹) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) *
      ENNReal.ofReal (|lam| ^ n) = 1 := by
    rw [finrank_euclideanSpace_fin, Real.sqrt_inv, Real.sqrt_sq_eq_abs,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr (abs_nonneg lam)),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (abs_nonneg lam)) n), inv_pow,
      inv_mul_cancel₀ (pow_pos hlam0 n).ne', ENNReal.ofReal_one]
  have hf : (fun y => ENNReal.ofReal (|lam| ^ n * f y)) =
      ENNReal.ofReal (|lam| ^ n) • fun y => ENNReal.ofReal (f y) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (pow_nonneg (abs_nonneg lam) n)]
  rw [volume_scaleMetric, withDensity_smul_measure, hf,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul, ha, one_smul]

namespace MetricFlowRescaleChartAux

variable {I : Set ℝ} {F : MetricFlow.{0} I} {lam : ℝ≥0} [NeZero lam]

/-- Relabelling the time of a conjugate heat flow inside a comap. -/
theorem rescale_comap_sliceCongr_probability {J : Set ℝ} (hJI : J ⊆ I) {X : Type*}
    [MeasurableSpace X] (μ : (F.restrict hJI).ConjugateHeatFlow) {σ τ : ℝ} (hσ : σ ∈ J)
    (hτ : τ ∈ J) (h : σ = τ) (hI : (⟨σ, hJI hσ⟩ : I) = ⟨τ, hJI hτ⟩)
    (f : X → F.Slice ⟨σ, hJI hσ⟩) :
    Measure.comap (fun y => F.sliceCongr hI (f y)) (μ.probability ⟨τ, hτ⟩).toMeasure =
      Measure.comap f (μ.probability ⟨σ, hσ⟩).toMeasure := by
  subst h
  rfl

/-- **(c4) for one chart over the children (c4-i), (c4-ii)**: condition (5) for the scaled chart,
with density `v(τ, y) = λ^n v'(λ² τ, y)`. -/
theorem rescaleChartConjugate_of_children (hpde : ConjugateHeatParabolicScaleStatement)
    (hvol : ScaleMetricVolumeDensityStatement) (d : (F.parabolicRescale lam 0).RegularChart) :
    RescaleChartConjugate d := by
  intro J hJ hJord hJright μ
  have hl := sq_scale_pos (c := lam)
  have hpost : ∀ τ ∈ J, (lam : ℝ) ^ 2 * τ ∈ parabolicTimes J lam 0 := by
    intro τ hτ
    change ((lam : ℝ) ^ 2 * τ - 0) / (lam : ℝ) ^ 2 ∈ J
    rwa [sq_mul_div_sq]
  have hKd : parabolicTimes J lam 0 ⊆ d.times := by
    intro t' ht'
    have h1 : (lam : ℝ) ^ 2 * ((t' - 0) / (lam : ℝ) ^ 2) ∈ d.times :=
      hJ (a := (t' - 0) / (lam : ℝ) ^ 2) ht'
    rwa [sub_zero, mul_div_cancel₀ _ hl.ne'] at h1
  have hKord : (parabolicTimes J lam 0).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    exact hJord.out hx hy ⟨div_le_div_of_nonneg_right (sub_le_sub_right hz.1 _) hl.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hz.2 _) hl.le⟩
  have hKright : ∀ s ∈ parabolicTimes J lam 0, ∃ t ∈ parabolicTimes J lam 0, s < t := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hJright _ hs
    refine ⟨(lam : ℝ) ^ 2 * t, hpost t ht, ?_⟩
    have h1 := mul_lt_mul_of_pos_left hst hl
    simp only [sub_zero] at h1
    rwa [mul_div_cancel₀ _ hl.ne'] at h1
  let hJH := hJ.trans (rescaleChartTimes_subset d)
  let μ' : ((F.parabolicRescale lam 0).restrict (hKd.trans d.times_subset)).ConjugateHeatFlow :=
    μ.parabolicRescale (F.restrict hJH) lam 0
  obtain ⟨v', hv0, hvm, hvpde⟩ := d.conjugate _ hKd hKord hKright μ'
  refine ⟨fun τ y => |(lam : ℝ)| ^ d.dim * v' ((lam : ℝ) ^ 2 * τ) y,
    fun τ hτ y => mul_nonneg (by positivity) (hv0 _ (hpost τ hτ) y), ?_, ?_⟩
  · intro τ hτ
    have hτd : (lam : ℝ) ^ 2 * τ ∈ d.times := hKd (hpost τ hτ)
    have hmeas : Measure.comap (rescaleChartSlice d ⟨τ, hJ hτ⟩) (μ.probability ⟨τ, hτ⟩).toMeasure =
        Measure.comap (d.slice ⟨(lam : ℝ) ^ 2 * τ, hτd⟩)
          (μ'.probability ⟨(lam : ℝ) ^ 2 * τ, hpost τ hτ⟩).toMeasure := by
      set E := F.parabolicRescaleEquiv lam 0 ⟨(lam : ℝ) ^ 2 * τ, d.times_subset hτd⟩
      have hA := rescale_comap_sliceCongr_probability hJH μ
        (σ := ((lam : ℝ) ^ 2 * τ - 0) / (lam : ℝ) ^ 2) (hpost τ hτ) hτ (sq_mul_div_sq lam τ)
        (rescaleChart_preTime_eq d ⟨τ, hJ hτ⟩) (fun y => E.symm (d.slice ⟨_, hτd⟩ y))
      refine hA.trans ?_
      have hf' : ∀ s, MeasurableSet s → MeasurableSet (d.slice ⟨_, hτd⟩ '' s) :=
        fun s hs => (d.measurableEmbedding_slice_of_sigmaCompact hτd).measurableSet_image.mpr hs
      have hc := Measure.comap_comap (f := d.slice ⟨_, hτd⟩) (g := E.symm) hf'
        E.symm.injective (fun s hs => E.symm.measurableSet_image.mpr hs)
        (μ.probability ⟨_, hpost τ hτ⟩).toMeasure
      exact hc.symm.trans (congrArg (Measure.comap _) (MeasurableEquiv.comap_symm E))
    rw [hmeas, hvm _ (hpost τ hτ)]
    exact (hvol d.dim d.Carrier (d.metric ((lam : ℝ) ^ 2 * τ)) (lam : ℝ) _
      (v' ((lam : ℝ) ^ 2 * τ))).symm
  · intro a ha b hb hab
    exact hpde d.dim d.Carrier d.metric v' a b ((lam : ℝ) ^ 2) (|(lam : ℝ)| ^ d.dim) hl
      (hvpde _ (hpost a ha) _ (hpost b hb) (mul_le_mul_of_nonneg_left hab hl.le))

end MetricFlowRescaleChartAux

/-- **(c4) over its children (c4-i), (c4-ii).** -/
theorem metricFlowRescaleChartConjugate_of_children (hpde : ConjugateHeatParabolicScaleStatement)
    (hvol : ScaleMetricVolumeDensityStatement) : MetricFlowRescaleChartConjugateStatement :=
  fun _ _ _ d => rescaleChartConjugate_of_children hpde hvol d

/-- **(F) over Assumption 15.6 at `Δ = 4`, (W), (R1) and the general children (c4-i), (c4-ii).**
-/
theorem noncollapsedSpacetimeStarCoverFinite_of_conjugateScaleChildren
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hpde : ConjugateHeatParabolicScaleStatement) (hvol : ScaleMetricVolumeDensityStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_rescaleChartConjugate hcsr hW hR1
    (metricFlowRescaleChartConjugate_of_children hpde hvol)

/-- **(F) over Assumption 15.6 at `Δ = 4`, (W), (R1) and the conjugate heat scaling child (c4-i)**
((c2), (c3), (c4-ii) proved). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_conjugateHeatScale
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hpde : ConjugateHeatParabolicScaleStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_conjugateScaleChildren hcsr hW hR1 hpde
    scaleMetricVolumeDensity

end RicciFlow.Bamler.Structure
