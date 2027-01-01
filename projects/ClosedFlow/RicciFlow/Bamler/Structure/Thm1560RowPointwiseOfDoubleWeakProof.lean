/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTranslationAsymptoticChildren
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Theorem 15.60, the pointwise row translation law from the doubly tested one

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5470–5498.

The leaf `Thm1560RowPointwiseOfDoubleWeakStatement E`
(`Thm1560RowTranslationAsymptoticChildren`) asks to pass from the doubly tested row differences
`∫ w(q) (Fₖ(h, q) - Fₖ(s₀, q)) dg_{s₁}(q) → 0` (for every test function `w` supported in a fixed
open `O ∋ p₁`) to the pointwise statement `Fₖ(h, p₁) - Fₖ(s₀, p₁) → 0`.

Proved here, with no new hypothesis:

* `continuousOn_snd_mul_of_tsupport_subset`, `abs_integral_mul_sub_integral_mul_le`: two small
  generic facts (continuity of a product cut off by a test function in the second variable; the
  `L¹` bound of a uniformly small difference);
* `continuous_thm1560LimitChartPair`: the limit quantity
  `F(h, q) = ∫ v(p) K(c₁(q, h + τ); c₀(p, h)) dμ(p)` is continuous in `q`;
* `thm1560RowChartPair_doubleTested`: at an admissible `h`, for `w` supported where
  `c₁(·, h + τ) ∈ W_α`, the rows `q ↦ w(q) Fₖ(h, q)` are eventually integrable and
  `∫ w Fₖ(h, ·) → ∫ w F(h, ·)` (the two-point kernel convergence `kernel_pairs` on the compact
  set `{(c₁(q, h + τ), c₀(p, h)) : q ∈ supp w, p ∈ supp v}`, uniformly in `q`);
* `thm1560RowPointwiseOfDoubleWeak`: the leaf. For `h` near `s₀`, `F(h, ·) - F(s₀, ·)` is
  continuous and has vanishing integral against every test function supported in an open
  `O' ∋ p₁`, so it vanishes on `O'` (Mathlib's fundamental lemma
  `IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero` and the open positivity of the
  Riemannian volume); `tendsto_rowChartPairIntegral` at `h` and at `s₀` concludes.

Δ = 1 route: no level-2 premise, no fixed-time nullity, nothing downstream of Prop 16.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Generic facts -/

/-- **A product cut off by a test function in the second variable.** If `w` is continuous on
`U × V` and `tsupport v ⊆ V` (`U`, `V` open), then `(x, y) ↦ v(y) w(x, y)` is continuous on
`U × Y`. -/
theorem continuousOn_snd_mul_of_tsupport_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {v : Y → ℝ} {w : X × Y → ℝ} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hv : Continuous v) (hw : ContinuousOn w (U ×ˢ V))
    (hvV : tsupport v ⊆ V) : ContinuousOn (fun z : X × Y => v z.2 * w z) (U ×ˢ univ) := by
  intro z hz
  by_cases hzV : z.2 ∈ V
  · exact (((hv.comp continuous_snd).continuousOn.mul hw).continuousAt
      ((hU.prod hV).mem_nhds ⟨hz.1, hzV⟩)).continuousWithinAt
  · have h0 : v =ᶠ[𝓝 z.2] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hzV (hvV h)
    have hz0 : (fun z : X × Y => v z.2 * w z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(continuous_snd.tendsto z).eventually h0] with y hy
      simp only [hy, Pi.zero_apply, zero_mul]
    exact (continuousAt_const.congr hz0.symm).continuousWithinAt

/-- **The `L¹` bound of a uniformly small difference against a test function.** -/
theorem abs_integral_mul_sub_integral_mul_le {N : Type*} [TopologicalSpace N]
    [MeasurableSpace N] {μ : Measure N} {v g G : N → ℝ} {ε : ℝ}
    (hv : Integrable v μ) (hg : Integrable (fun p => v p * g p) μ)
    (hG : Integrable (fun p => v p * G p) μ) (hu : ∀ p ∈ tsupport v, |G p - g p| ≤ ε) :
    |∫ p, v p * G p ∂μ - ∫ p, v p * g p ∂μ| ≤ ε * ∫ p, |v p| ∂μ := by
  rw [← integral_sub hG hg]
  have hb : ∀ p, ‖v p * G p - v p * g p‖ ≤ ε * |v p| := by
    intro p
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_comm]
    by_cases hp : p ∈ tsupport v
    · exact mul_le_mul_of_nonneg_right (hu p hp) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hp]
      simp
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hv.abs.const_mul _) (Eventually.of_forall hb)

/-! ## The limit quantity -/

/-- The limit chart-pair integral `F(h, q) = ∫ v(p) K(c₁(q, h + τ); c₀(p, h)) dμ(p)`, the limit
of `thm1560RowChartPair`. -/
def thm1560LimitChartPair {I : Set ℝ} {F : MetricFlow.{u} I} (c₁ c₀ : F.RegularChart)
    (v : c₀.Carrier → ℝ) (μ : Measure c₀.Carrier) (h τ : ℝ) (q : c₁.Carrier) : ℝ :=
  ∫ p, v p * c₁.chartValue (fun x => c₀.chartValue (F.regularPartHeatKernel x) h p) (h + τ) q ∂μ

/-- **The limit quantity is continuous in the endpoint**, when the chart integrand is jointly
continuous. -/
theorem continuous_thm1560LimitChartPair {I : Set ℝ} {F : MetricFlow.{u} I}
    (c₁ c₀ : F.RegularChart) {v : c₀.Carrier → ℝ} (hv : Continuous v)
    (hvc : HasCompactSupport v) (μ : Measure c₀.Carrier) [IsFiniteMeasureOnCompacts μ]
    {h τ : ℝ}
    (hΨ : Continuous fun z : c₁.Carrier × c₀.Carrier => c₁.chartValue (fun x =>
      c₀.chartValue (F.regularPartHeatKernel x) h z.2) (h + τ) z.1) :
    Continuous (thm1560LimitChartPair c₁ c₀ v μ h τ) := by
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (μ := μ) hvc.isCompact
    (f := fun q p => v p * c₁.chartValue (fun x =>
      c₀.chartValue (F.regularPartHeatKernel x) h p) (h + τ) q) ?_ ?_
  · exact ((hv.comp continuous_snd).mul hΨ).continuousOn.mono (subset_univ _)
  · intro q p _ hp
    simp only [image_eq_zero_of_notMem_tsupport hp, zero_mul]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The rows, tested also in the endpoint -/

/-- **The doubly tested row quantities converge.** At an admissible `h` (`h ∈ I'₀`,
`h + τ ∈ I'₁`, `c₀(supp v, h) ⊆ W_β`, `τ > 0`) and for a test function `w` with
`c₁(supp w, h + τ) ⊆ W_α`, the functions `q ↦ w(q) Fₖ(h, q)` are eventually integrable and
`∫ w(q) Fₖ(h, q) dμ₁(q) → ∫ w(q) F(h, q) dμ₁(q)`. -/
theorem thm1560RowChartPair_doubleTested [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (hκ : StrictMono κ)
    (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α β : A.ι)
    (c₁ c₀ : R.flow.RegularChart) {h τ : ℝ} (hτ : 0 < τ) (hh₀ : h ∈ c₀.times)
    (hh₁ : h + τ ∈ c₁.times) {v : c₀.Carrier → ℝ} (hv : Continuous v)
    (hvc : HasCompactSupport v)
    (hvU : ∀ p ∈ tsupport v, c₀.toSpaceTime (p, ⟨h, hh₀⟩) ∈ A.dom β)
    (μ₀ : Measure c₀.Carrier) [IsFiniteMeasureOnCompacts μ₀]
    (μ₁ : Measure c₁.Carrier) [IsFiniteMeasureOnCompacts μ₁]
    {w : c₁.Carrier → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hwU : ∀ q ∈ tsupport w, c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩) ∈ A.dom α)
    (hΨ : Continuous fun z : c₁.Carrier × c₀.Carrier => c₁.chartValue (fun x =>
      c₀.chartValue (R.flow.regularPartHeatKernel x) h z.2) (h + τ) z.1) :
    (∀ᶠ k in atTop, Integrable (fun q => w q * thm1560RowChartPair (Z (φ (κ k))) (A.map α k)
      (A.map β k) c₁ c₀ v μ₀ h τ q) μ₁) ∧
    Tendsto (fun k => ∫ q, w q * thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k)
      c₁ c₀ v μ₀ h τ q ∂μ₁) atTop
      (𝓝 (∫ q, w q * thm1560LimitChartPair c₁ c₀ v μ₀ h τ q ∂μ₁)) := by
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : BorelSpace c₁.Carrier := ⟨rfl⟩
  have hLc : Continuous fun q => thm1560LimitChartPair c₁ c₀ v μ₀ h τ q :=
    continuous_thm1560LimitChartPair c₁ c₀ hv hvc μ₀ hΨ
  simp only [thm1560RowChartPair, thm1560LimitChartPair, c₁.chartValue_of_mem _ hh₁,
    c₀.chartValue_of_mem _ hh₀, RegularChart.toSpaceTime_time] at hΨ hLc ⊢
  have hxc : Continuous fun q : c₁.Carrier => c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩) :=
    c₁.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have hyc : Continuous fun p : c₀.Carrier => c₀.toSpaceTime (p, ⟨h, hh₀⟩) :=
    c₀.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set Uα : Set c₁.Carrier := {q | c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩) ∈ A.dom α}
  set Uβ : Set c₀.Carrier := {p | c₀.toSpaceTime (p, ⟨h, hh₀⟩) ∈ A.dom β}
  have hUαo : IsOpen Uα := (A.dom_open α).preimage hxc
  have hUβo : IsOpen Uβ := (A.dom_open β).preimage hyc
  -- for large `k`, the row integrand is continuous on `Uα × M'₀`
  have hjoint : ∀ᶠ k in atTop, ContinuousOn (fun z : c₁.Carrier × c₀.Carrier =>
      v z.2 * (Z (φ (κ k))).K (A.map α k (c₁.toSpaceTime (z.1, ⟨h + τ, hh₁⟩)))
        ((Z (φ (κ k))).T + (h + τ)) (A.map β k (c₀.toSpaceTime (z.2, ⟨h, hh₀⟩)))
        ((Z (φ (κ k))).T + h)) (Uα ×ˢ univ) := by
    filter_upwards [A.eventually_slice_smooth α, A.eventually_slice_smooth β,
      lrgt_eventually_shiftStart_lt hlt hκ] with k hsα hsβ hk
    set Zk := Z (φ (κ k))
    rw [LimitRow.shiftStart_eq] at hk
    refine continuousOn_snd_mul_of_tsupport_subset hUαo hUβo hv ?_ hvU
    intro z hz
    have hz1 : c₁.toSpaceTime (z.1, ⟨h + τ, hh₁⟩) ∈ A.dom α := hz.1
    have hz2 : c₀.toSpaceTime (z.2, ⟨h, hh₀⟩) ∈ A.dom β := hz.2
    have hah : a < h := by
      obtain ⟨hsw, -⟩ := A.dom_subset β hz2
      exact hsw.1
    have hxa : h + τ < 0 := by
      obtain ⟨hsw, -⟩ := A.dom_subset α hz1
      exact hsw.2
    have e1 : splittingStart Zk.T Zk.tolerance 1 ≤ Zk.T + h := by linarith
    have e2 : Zk.T + h < Zk.T + (h + τ) := by linarith
    have e3 : Zk.T + (h + τ) ≤ Zk.T := by linarith
    have hKc : Continuous fun xy : Zk.M × Zk.M => Zk.K xy.1 (Zk.T + (h + τ)) xy.2 (Zk.T + h) :=
      Zk.heatKernel.smooth.continuousOn.comp_continuous
        (f := fun xy : Zk.M × Zk.M => ((Zk.T + (h + τ), xy.1), (Zk.T + h, xy.2)))
        (by fun_prop) (fun _ => ⟨e1, e2, e3⟩)
    have hpair : ContinuousOn (fun z : c₁.Carrier × c₀.Carrier =>
        (A.map α k (c₁.toSpaceTime (z.1, ⟨h + τ, hh₁⟩)),
          A.map β k (c₀.toSpaceTime (z.2, ⟨h, hh₀⟩)))) (Uα ×ˢ Uβ) :=
      ((hsα c₁ (h + τ) hh₁).continuousOn.comp continuousOn_fst fun z hz => hz.1).prodMk
        ((hsβ c₀ h hh₀).continuousOn.comp continuousOn_snd fun z hz => hz.2)
    exact hKc.continuousAt.comp_continuousWithinAt (hpair z hz)
  -- consequences: continuity in `p` and in `q`
  have hrowp : ∀ᶠ k in atTop, ∀ q ∈ Uα, Integrable (fun p =>
      v p * (Z (φ (κ k))).K (A.map α k (c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩)))
        ((Z (φ (κ k))).T + (h + τ)) (A.map β k (c₀.toSpaceTime (p, ⟨h, hh₀⟩)))
        ((Z (φ (κ k))).T + h)) μ₀ := by
    filter_upwards [hjoint] with k hk q hq
    have hc := hk.comp_continuous (Continuous.prodMk_right q) fun p => ⟨hq, mem_univ p⟩
    refine Continuous.integrable_of_hasCompactSupport hc ?_
    exact hvc.mul_right
  have hrowq : ∀ᶠ k in atTop, Integrable (fun q => w q * ∫ p,
      v p * (Z (φ (κ k))).K (A.map α k (c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩)))
        ((Z (φ (κ k))).T + (h + τ)) (A.map β k (c₀.toSpaceTime (p, ⟨h, hh₀⟩)))
        ((Z (φ (κ k))).T + h) ∂μ₀) μ₁ := by
    filter_upwards [hjoint] with k hk
    have hF := continuousOn_integral_of_compact_support (μ := μ₀) hvc.isCompact
      (f := fun q p => v p * (Z (φ (κ k))).K (A.map α k (c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩)))
        ((Z (φ (κ k))).T + (h + τ)) (A.map β k (c₀.toSpaceTime (p, ⟨h, hh₀⟩)))
        ((Z (φ (κ k))).T + h)) hk
      (fun q p _ hp => by simp only [image_eq_zero_of_notMem_tsupport hp, zero_mul])
    exact (continuous_mul_of_tsupport_subset hUαo hw hF hwU).integrable_of_hasCompactSupport
      hwc.mul_right
  refine ⟨hrowq, ?_⟩
  refine tendsto_integral_mul_of_tendstoUniformlyOn_tsupport
    (hw.integrable_of_hasCompactSupport hwc)
    ((hw.mul hLc).integrable_of_hasCompactSupport hwc.mul_right) hrowq ?_
  -- uniform convergence on `supp w`
  intro ε hε
  set Cv : ℝ := ∫ p, |v p| ∂μ₀ with hCv
  have hC : 0 ≤ Cv := integral_nonneg fun _ => abs_nonneg _
  have hε' : 0 < ε / (Cv + 1) := div_pos hε (by linarith)
  let Kc : Set (R.flow.SpaceTime × R.flow.SpaceTime) :=
    (fun z : c₁.Carrier × c₀.Carrier =>
      (c₁.toSpaceTime (z.1, ⟨h + τ, hh₁⟩), c₀.toSpaceTime (z.2, ⟨h, hh₀⟩))) ''
      (tsupport w ×ˢ tsupport v)
  have hKc : IsCompact Kc :=
    (hwc.isCompact.prod hvc.isCompact).image ((hxc.comp continuous_fst).prodMk
      (hyc.comp continuous_snd))
  have hKs : ∀ z ∈ Kc, z.1 ∈ A.dom α ∧ z.2 ∈ A.dom β ∧ (z.2.time : ℝ) < z.1.time := by
    rintro _ ⟨⟨q, p⟩, ⟨hq, hp⟩, rfl⟩
    refine ⟨hwU q hq, hvU p hp, ?_⟩
    change h < h + τ
    linarith
  filter_upwards [A.kernel_pairs α β Kc hKc hKs _ hε', hrowp] with k hk hkp q hq
  have hpt : ∀ p ∈ tsupport v,
      |(Z (φ (κ k))).K (A.map α k (c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩)))
          ((Z (φ (κ k))).T + (h + τ)) (A.map β k (c₀.toSpaceTime (p, ⟨h, hh₀⟩)))
          ((Z (φ (κ k))).T + h) -
        R.flow.regularPartHeatKernel (c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩))
          (c₀.toSpaceTime (p, ⟨h, hh₀⟩))| ≤ ε / (Cv + 1) :=
    fun p hp => (hk _ ⟨(q, p), ⟨hq, hp⟩, rfl⟩).le
  have hΨq : Continuous fun p => R.flow.regularPartHeatKernel
      (c₁.toSpaceTime (q, ⟨h + τ, hh₁⟩)) (c₀.toSpaceTime (p, ⟨h, hh₀⟩)) :=
    hΨ.comp (Continuous.prodMk_right q)
  have hb := abs_integral_mul_sub_integral_mul_le (hv.integrable_of_hasCompactSupport hvc)
    ((hv.mul hΨq).integrable_of_hasCompactSupport hvc.mul_right)
    (hkp q (hwU q hq)) hpt
  refine hb.trans_lt ?_
  rw [← hCv, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-! ## The leaf -/

/-- **`Thm1560RowPointwiseOfDoubleWeakStatement`.** For `h` near `s₀`, let
`O' = O ∩ {q | c₁(q, h + τ) ∈ W_α} ∩ {q | c₁(q, s₁) ∈ W_α}` (open, containing `p₁`). For every
test function `w` supported in `O'`, the doubly tested row differences converge both to `0`
(hypothesis) and to `∫ w (F(h, ·) - F(s₀, ·))` (`thm1560RowChartPair_doubleTested` at `h` and
`s₀`), so the continuous function `F(h, ·) - F(s₀, ·)` has vanishing integral against all test
functions supported in `O'`, hence vanishes on `O'` (fundamental lemma and open positivity of
the Riemannian volume). In particular `F(h, p₁) = F(s₀, p₁)`, and
`tendsto_rowChartPairIntegral` at `h` and at `s₀` gives `Fₖ(h, p₁) - Fₖ(s₀, p₁) → 0`. -/
theorem thm1560RowPointwiseOfDoubleWeak : Thm1560RowPointwiseOfDoubleWeakStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU hdw
  obtain ⟨O, hO, hpO, hev⟩ := hdw
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hs₁0 : s₁ < 0 := (A.dom_subset α hx₁).1.2
  have hs₀0 : s₀ < 0 := by linarith
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : BorelSpace c₁.Carrier := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₀.dim))
    c₀.Carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₁.dim))
    c₁.Carrier
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have : (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure _
  set μ₀ := riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)
  set μ₁ := riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  have he : s₀ + (s₁ - s₀) = s₁ := by ring
  have hτ : 0 < s₁ - s₀ := by linarith
  -- the open set of admissible times, and the joint continuity of the limit integrand
  let T : Set ℝ := {h | h + (s₁ - s₀) ∈ c₁.openTimes ∧ h + (s₁ - s₀) < 0} ∩
    {h | h ∈ c₀.openTimes ∧ h < 0}
  have hTo : IsOpen T :=
    ((isOpen_openTimes_inter_Iio hRo hRl c₁ 0 h0).preimage
      (continuous_id.add continuous_const)).inter (isOpen_openTimes_inter_Iio hRo hRl c₀ 0 h0)
  have hs₀T : s₀ ∈ T := ⟨⟨by rw [he]; exact hO₁, by rw [he]; exact hs₁0⟩, hO₀, hs₀0⟩
  have hj := contMDiffOn_regularPartHeatKernel_chartProd hRo hRl c₁ c₀ h0
  have hΨ : ∀ h ∈ T, Continuous fun z : c₁.Carrier × c₀.Carrier => c₁.chartValue (fun x =>
      c₀.chartValue (R.flow.regularPartHeatKernel x) h z.2) (h + (s₁ - s₀)) z.1 := by
    intro h hT
    have hι : Continuous fun z : c₁.Carrier × c₀.Carrier =>
        ((h + (s₁ - s₀), z.1), (h, z.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    exact hj.continuousOn.comp_continuous hι fun z =>
      ⟨hT.1.1, hT.2.1, show h < h + (s₁ - s₀) by linarith, hT.1.2⟩
  -- the admissible times form a neighbourhood of `s₀`
  have hA : ∀ᶠ h in 𝓝 s₀, ∀ hh : h + (s₁ - s₀) ∈ c₁.times,
      c₁.toSpaceTime (p₁, ⟨h + (s₁ - s₀), hh⟩) ∈ A.dom α := by
    have hA₁ := regularChart_eventually_forall_toSpaceTime_mem c₁ h₁ (A.dom_open α)
      isCompact_singleton (fun p hp => by rw [mem_singleton_iff.1 hp]; exact hx₁)
    have htend : Tendsto (fun h : ℝ => h + (s₁ - s₀)) (𝓝 s₀) (𝓝 s₁) := by
      have : Tendsto (fun h : ℝ => h + (s₁ - s₀)) (𝓝 s₀) (𝓝 (s₀ + (s₁ - s₀))) :=
        tendsto_id.add tendsto_const_nhds
      rwa [he] at this
    exact (htend.eventually hA₁).mono fun h hh hh₁ => hh hh₁ p₁ rfl
  have hBv := regularChart_eventually_forall_toSpaceTime_mem c₀ h₀ (A.dom_open β)
    hvc.isCompact fun p hp => hvU hp
  have hT : ∀ᶠ h in 𝓝 s₀, h ∈ T := hTo.mem_nhds hs₀T
  have h0t : ∀ᶠ h in 𝓝 s₀, h ∈ c₀.times :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 h₀) fun _ h => h
  have h1t : ∀ᶠ h in 𝓝 s₀, h + (s₁ - s₀) ∈ c₁.times := by
    filter_upwards [hT] with h hh
    exact hh.1.1.1
  have hs1t : s₀ + (s₁ - s₀) ∈ c₁.times := h1t.self_of_nhds
  have hs0t : s₀ ∈ c₀.times := interior_subset h₀
  have hAs : c₁.toSpaceTime (p₁, ⟨s₀ + (s₁ - s₀), hs1t⟩) ∈ A.dom α := hA.self_of_nhds hs1t
  have hBs : ∀ p ∈ tsupport v, c₀.toSpaceTime (p, ⟨s₀, hs0t⟩) ∈ A.dom β :=
    hBv.self_of_nhds hs0t
  have hc1 : ∀ (t : ℝ) (ht : t ∈ c₁.times), Continuous fun q : c₁.Carrier =>
      c₁.toSpaceTime (q, ⟨t, ht⟩) := fun t ht =>
    c₁.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  filter_upwards [hev, hA, hBv, hT, h0t, h1t] with h hwh hAh hBh hTh hh0 hh1
  -- the difference of the limit quantities
  set D : c₁.Carrier → ℝ := fun q => thm1560LimitChartPair c₁ c₀ v μ₀ h (s₁ - s₀) q -
    thm1560LimitChartPair c₁ c₀ v μ₀ s₀ (s₁ - s₀) q with hDdef
  have hLh := continuous_thm1560LimitChartPair c₁ c₀ hv.continuous hvc μ₀ (hΨ h hTh)
  have hLs := continuous_thm1560LimitChartPair c₁ c₀ hv.continuous hvc μ₀ (hΨ s₀ hs₀T)
  have hD : Continuous D := hLh.sub hLs
  set O' : Set c₁.Carrier := O ∩ {q | c₁.toSpaceTime (q, ⟨h + (s₁ - s₀), hh1⟩) ∈ A.dom α} ∩
    {q | c₁.toSpaceTime (q, ⟨s₀ + (s₁ - s₀), hs1t⟩) ∈ A.dom α}
  have hO' : IsOpen O' :=
    (hO.inter ((A.dom_open α).preimage (hc1 _ hh1))).inter
      ((A.dom_open α).preimage (hc1 _ hs1t))
  have hpO' : p₁ ∈ O' := ⟨⟨hpO, hAh hh1⟩, hAs⟩
  -- `D` has vanishing integral against every test function supported in `O'`
  have hint : ∀ w : c₁.Carrier → ℝ, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w →
      HasCompactSupport w → tsupport w ⊆ O' → ∫ q, w q • D q ∂μ₁ = 0 := by
    intro w hws hwc hwO
    have hwc' : Continuous w := hws.continuous
    obtain ⟨hIh, hTh'⟩ := thm1560RowChartPair_doubleTested hlt hκ A α β c₁ c₀ hτ hh0 hh1
      hv.continuous hvc (hBh hh0) μ₀ μ₁ hwc' hwc (fun q hq => (hwO hq).1.2) (hΨ h hTh)
    obtain ⟨hIs, hTs⟩ := thm1560RowChartPair_doubleTested hlt hκ A α β c₁ c₀ hτ hs0t hs1t
      hv.continuous hvc hBs μ₀ μ₁ hwc' hwc (fun q hq => (hwO hq).2) (hΨ s₀ hs₀T)
    have hdiff := hwh w hws hwc fun q hq => (hwO hq).1.1
    have heq : (fun k => ∫ q, w q * (thm1560RowChartPair (Z (φ (κ k))) (A.map α k)
          (A.map β k) c₁ c₀ v μ₀ h (s₁ - s₀) q -
        thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀ v μ₀ s₀ (s₁ - s₀) q)
          ∂μ₁) =ᶠ[atTop] fun k =>
        (∫ q, w q * thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀ v μ₀ h
          (s₁ - s₀) q ∂μ₁) -
        ∫ q, w q * thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀ v μ₀ s₀
          (s₁ - s₀) q ∂μ₁ := by
      filter_upwards [hIh, hIs] with k hk1 hk2
      rw [← integral_sub hk1 hk2]
      congr 1
      ext q
      ring
    have hzero := tendsto_nhds_unique (hTh'.sub hTs) (hdiff.congr' heq)
    have i1 : Integrable (fun q => w q * thm1560LimitChartPair c₁ c₀ v μ₀ h (s₁ - s₀) q) μ₁ :=
      (hwc'.mul hLh).integrable_of_hasCompactSupport hwc.mul_right
    have i2 : Integrable (fun q => w q * thm1560LimitChartPair c₁ c₀ v μ₀ s₀ (s₁ - s₀) q)
        μ₁ := (hwc'.mul hLs).integrable_of_hasCompactSupport hwc.mul_right
    rw [← integral_sub i1 i2] at hzero
    refine Eq.trans ?_ hzero
    congr 1
    ext q
    simp only [hDdef, smul_eq_mul]
    ring
  have hae := IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 c₁.dim) hO'
    ((hD.locallyIntegrable (μ := μ₁)).locallyIntegrableOn O') hint
  have hDp : D p₁ = 0 := by
    by_contra hne
    have hsub : IsOpen (O' ∩ {q | D q ≠ 0}) := hO'.inter (isOpen_ne_fun hD continuous_const)
    refine hsub.measure_ne_zero μ₁ ⟨p₁, hpO', hne⟩ ?_
    rw [ae_iff] at hae
    refine measure_mono_null (fun q hq => ?_) hae
    exact fun hq' => hq.2 (hq' hq.1)
  -- the pointwise rows converge at `h` and at `s₀`
  have hgh : Integrable (fun p => v p * c₁.chartValue (fun x =>
      c₀.chartValue (R.flow.regularPartHeatKernel x) h p) (h + (s₁ - s₀)) p₁) μ₀ :=
    (hv.continuous.mul ((hΨ h hTh).comp
      (Continuous.prodMk_right p₁))).integrable_of_hasCompactSupport hvc.mul_right
  have hgs : Integrable (fun p => v p * c₁.chartValue (fun x =>
      c₀.chartValue (R.flow.regularPartHeatKernel x) s₀ p) (s₀ + (s₁ - s₀)) p₁) μ₀ :=
    (hv.continuous.mul ((hΨ s₀ hs₀T).comp
      (Continuous.prodMk_right p₁))).integrable_of_hasCompactSupport hvc.mul_right
  have hlh := tendsto_rowChartPairIntegral hlt hκ A α β c₁ c₀ hτ hh0 hh1 p₁ (hAh hh1)
    hv.continuous hvc (hBh hh0) μ₀ hgh
  have hls := tendsto_rowChartPairIntegral hlt hκ A α β c₁ c₀ hτ hs0t hs1t p₁ hAs
    hv.continuous hvc hBs μ₀ hgs
  have hfin : Tendsto (fun k =>
      thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀ v μ₀ h (s₁ - s₀) p₁ -
        thm1560RowChartPair (Z (φ (κ k))) (A.map α k) (A.map β k) c₁ c₀ v μ₀ s₀ (s₁ - s₀) p₁)
      atTop (𝓝 (D p₁)) := hlh.sub hls
  rwa [hDp] at hfin

end RicciFlow.Bamler.Structure
