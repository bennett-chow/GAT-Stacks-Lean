/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560KernelWeakLeftChartProof
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionTime
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness

/-! # Theorem 15.60, the translation law in one pair of charts, from the rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5476–5498.

The frozen child `Thm1560KernelTranslationChartStatement E`
(`Thm1560KernelWeakLeftChartProof`) asks, with `τ = s₁ - s₀` and
`F(h) = ∫ v(p) K(c₁(p₁, h + τ); c₀(p, h)) dg_{s₀}(p)`, for `F'(s₀) = 0`.
It is reduced to one child about the rows, `Thm1560RowTranslationAsymptoticStatement E`:
for `h` near `s₀`, the row quantities
`Fₖ(h) = ∫ v(p) Kₖ(ψ^α_k c₁(p₁, h + τ), Tₖ + h + τ; ψ^β_k c₀(p, h), Tₖ + h) dg_{s₀}(p)`
satisfy `Fₖ(h) - Fₖ(s₀) → 0`.

Proved here, with no new hypothesis:

* `tendsto_integral_mul_of_tendstoUniformlyOn_tsupport`: uniform convergence on `supp v` gives
  convergence of `∫ v Gₖ`;
* `regularChart_eventually_forall_toSpaceTime_mem`: the tube lemma for a chart and an open set;
* `tendsto_rowChartPairIntegral`: `Fₖ(h) → F(h)` at every admissible `h` (the two-point kernel
  convergence `kernel_pairs` on the compact set `{(c₁(p₁, h + τ), c₀(p, h)) : p ∈ supp v}`;
  integrability of the row integrands from `eventually_slice_smooth` and the row kernel's
  smoothness);
* `thm1560KernelTranslationChart_of_rowAsymptotic`: the frozen statement, since `F` is then
  constant near `s₀`.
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

/-- **Integrals against a test function under uniform convergence on its support.** -/
theorem tendsto_integral_mul_of_tendstoUniformlyOn_tsupport {N : Type*} [TopologicalSpace N]
    [MeasurableSpace N] {μ : Measure N} {v g : N → ℝ} {G : ℕ → N → ℝ}
    (hv : Integrable v μ) (hg : Integrable (fun p => v p * g p) μ)
    (hG : ∀ᶠ k in atTop, Integrable (fun p => v p * G k p) μ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ p ∈ tsupport v, |G k p - g p| < ε) :
    Tendsto (fun k => ∫ p, v p * G k p ∂μ) atTop (𝓝 (∫ p, v p * g p ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C : ℝ := ∫ p, |v p| ∂μ with hCdef
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  filter_upwards [hG, hu _ hδ] with k hk hku
  rw [Real.dist_eq, ← integral_sub hk hg]
  have hb : ∀ p, ‖v p * G k p - v p * g p‖ ≤ ε / (C + 1) * |v p| := by
    intro p
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_comm]
    by_cases hp : p ∈ tsupport v
    · exact mul_le_mul_of_nonneg_right (hku p hp).le (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hp]
      simp
  have hle : |∫ p, (v p * G k p - v p * g p) ∂μ| ≤ ∫ p, ε / (C + 1) * |v p| ∂μ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hv.abs.const_mul _) (Eventually.of_forall hb)
  rw [integral_const_mul, ← hCdef] at hle
  refine hle.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-- **Tube lemma for a regular chart.** If the compact `K` lies in the open `W` at the interior
chart time `s`, then it does so at all chart times near `s`. -/
theorem regularChart_eventually_forall_toSpaceTime_mem {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) {W : Set F.SpaceTime}
    (hW : IsOpen W) {K : Set c.Carrier} (hK : IsCompact K)
    (hKW : ∀ p ∈ K, c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ W) :
    ∀ᶠ h in 𝓝 s, ∀ hh : h ∈ c.times, ∀ p ∈ K, c.toSpaceTime (p, ⟨h, hh⟩) ∈ W := by
  have hcont : Continuous fun z : c.times × c.Carrier => c.toSpaceTime (z.2, z.1) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp continuous_swap
  have h1 : ∀ᶠ t in 𝓝 (⟨s, interior_subset hs⟩ : c.times), ∀ p ∈ K,
      c.toSpaceTime (p, t) ∈ W :=
    hK.eventually_forall_of_forall_eventually fun p hp =>
      (hW.preimage hcont).mem_nhds (hKW p hp)
  have h2 := (eventually_nhds_subtype_iff c.times _
    (fun h => ∀ hh : h ∈ c.times, ∀ p ∈ K, c.toSpaceTime (p, ⟨h, hh⟩) ∈ W)).1
    (h1.mono fun _ ht _ => ht)
  rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hs)] at h2

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Row approximation of the chart-pair integral** (Bamler II, Theorem 9.21, two-point
kernel convergence in local-chart form). At an admissible `h` (`h ∈ I'₀`, `h + τ ∈ I'₁`,
`c₁(p₁, h + τ) ∈ W_α`, `c₀(supp v, h) ⊆ W_β`, `τ > 0`),
`∫ v(p) Kₖ(ψ^α_k c₁(p₁, h + τ); ψ^β_k c₀(p, h)) dμ → ∫ v(p) K(c₁(p₁, h + τ); c₀(p, h)) dμ`. -/
theorem tendsto_rowChartPairIntegral [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (hκ : StrictMono κ)
    (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α β : A.ι)
    (c₁ c₀ : R.flow.RegularChart) {h τ : ℝ} (hτ : 0 < τ) (hh₀ : h ∈ c₀.times)
    (hh₁ : h + τ ∈ c₁.times) (p₁ : c₁.Carrier)
    (hx : c₁.toSpaceTime (p₁, ⟨h + τ, hh₁⟩) ∈ A.dom α) {v : c₀.Carrier → ℝ}
    (hv : Continuous v) (hvc : HasCompactSupport v)
    (hvU : ∀ p ∈ tsupport v, c₀.toSpaceTime (p, ⟨h, hh₀⟩) ∈ A.dom β) (μ : Measure c₀.Carrier)
    [IsFiniteMeasureOnCompacts μ]
    (hg : Integrable (fun p => v p * c₁.chartValue (fun x =>
      c₀.chartValue (R.flow.regularPartHeatKernel x) h p) (h + τ) p₁) μ) :
    Tendsto (fun k => ∫ p, v p * c₁.chartValue (fun x => c₀.chartValue (fun y =>
        (Z (φ (κ k))).K (A.map α k x) ((Z (φ (κ k))).T + (x.time : ℝ)) (A.map β k y)
          ((Z (φ (κ k))).T + (y.time : ℝ))) h p) (h + τ) p₁ ∂μ) atTop
      (𝓝 (∫ p, v p * c₁.chartValue (fun x =>
        c₀.chartValue (R.flow.regularPartHeatKernel x) h p) (h + τ) p₁ ∂μ)) := by
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  simp only [c₁.chartValue_of_mem _ hh₁, c₀.chartValue_of_mem _ hh₀,
    RegularChart.toSpaceTime_time] at hg ⊢
  set x := c₁.toSpaceTime (p₁, ⟨h + τ, hh₁⟩) with hxdef
  have hyc : Continuous fun p : c₀.Carrier => c₀.toSpaceTime (p, ⟨h, hh₀⟩) :=
    c₀.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have hxa : h + τ < 0 := by
    obtain ⟨hsw, -⟩ := A.dom_subset α hx
    exact hsw.2
  refine tendsto_integral_mul_of_tendstoUniformlyOn_tsupport
    (hv.integrable_of_hasCompactSupport hvc) hg ?_ ?_
  · filter_upwards [A.eventually_slice_smooth β, lrgt_eventually_shiftStart_lt hlt hκ]
      with k hsm hk
    set Zk := Z (φ (κ k)) with hZk
    rw [LimitRow.shiftStart_eq] at hk
    let O : Set c₀.Carrier := {p | c₀.toSpaceTime (p, ⟨h, hh₀⟩) ∈ A.dom β}
    have hO : IsOpen O := (A.dom_open β).preimage hyc
    have hcont : ContinuousOn (fun p => Zk.K (A.map α k x) (Zk.T + (h + τ))
        (A.map β k (c₀.toSpaceTime (p, ⟨h, hh₀⟩))) (Zk.T + h)) O := by
      intro p hp
      have hah : a < h := by
        obtain ⟨hsw, -⟩ := A.dom_subset β hp
        exact hsw.1
      have hK := Zk.heatKernel.smooth.continuous_earlier (s := Zk.T + h) (t := Zk.T + (h + τ))
        (by linarith) (by linarith) (by linarith) (A.map α k x)
      exact hK.continuousAt.comp_continuousWithinAt ((hsm c₀ h hh₀).continuousOn p hp)
    exact (continuous_mul_of_tsupport_subset hO hv hcont hvU).integrable_of_hasCompactSupport
      hvc.mul_right
  · intro ε hε
    let Kc : Set (R.flow.SpaceTime × R.flow.SpaceTime) :=
      (fun p => (x, c₀.toSpaceTime (p, ⟨h, hh₀⟩))) '' tsupport v
    have hKc : IsCompact Kc := hvc.isCompact.image (continuous_const.prodMk hyc)
    have hKs : ∀ z ∈ Kc, z.1 ∈ A.dom α ∧ z.2 ∈ A.dom β ∧ (z.2.time : ℝ) < z.1.time := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨hx, hvU p hp, ?_⟩
      change h < h + τ
      linarith
    filter_upwards [A.kernel_pairs α β Kc hKc hKs ε hε] with k hk p hp
    exact hk _ ⟨p, hp, rfl⟩

variable (E) in
/-- **Child (the rows are asymptotically invariant under the joint time translation, in one
pair of charts).** Source: proof of Theorem 15.60, TeX lines 5476–5498 (`eq_uhpp_uh_K` and the
display bounding `∂_h u''ⁱ_h + ∂_t u''ⁱ_h` by the Ricci energy). Same binders as
`Thm1560KernelTranslationChartStatement`. With `τ = s₁ - s₀` and
`Fₖ(h) = ∫ v(p) Kₖ(ψ^α_k c₁(p₁, h + τ), Tₖ + h + τ; ψ^β_k c₀(p, h), Tₖ + h) dg_{s₀}(p)`,
for all `h` near `s₀`, `Fₖ(h) - Fₖ(s₀) → 0` as `k → ∞`.

*Why true:* `Fₖ(h)` is, up to an error tending to `0` with `k` (the volume forms
`(ψ^β_k)^* dgₖ(Tₖ + h) → dg^∞_h = dg^∞_{s₀}` on `supp v` by `slice_metric` and `Ric = 0`), the
value at `ψ^α_k c₁(p₁, h + τ)` of the row heat flow `u''ᵏ_h` started at time `Tₖ + h` from the
transplant of `v` by `ψ^β_k` (`eq_uhpp_uh_K`, TeX lines 5476–5479). The row function
`wₖ = ∂_h u''ᵏ_h + ∂_t u''ᵏ_h` vanishes at `t = h` and satisfies `□ wₖ = 2 Ric · ∇² u''ᵏ_h`;
Cauchy–Schwarz and the weighted Hessian bound give
`∫ |wₖ| dνₖ ≤ (2 ∫∫ |Ric|² dνₖ)^{1/2} (∫ |∇ v|² dνₖ)^{1/2}`, which tends to `0` by
hypothesis (B), `Thm1560RicciEnergyVanishes` (TeX lines 5487–5496). By local smooth convergence
of the heat flows (`joint_metric`, `time_vector`, and the conjugate-kernel floor
`density_lower`) the limit `∂_h u''^∞_h + ∂_t u''^∞_h` vanishes on `ℛ*`, so
`h ↦ u''^∞_h(c₁(p₁, h + τ)) = F(h)` is constant near `s₀`; since `Fₖ(h) → F(h)` at every such
`h` (`tendsto_rowChartPairIntegral`), `Fₖ(h) - Fₖ(s₀) → F(h) - F(s₀) = 0`. -/
def Thm1560RowTranslationAsymptoticStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → ∀ α β : A.ι,
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
        (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ p₁ : c₁.Carrier,
        c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ A.dom α →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          tsupport v ⊆ {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈ A.dom β} →
          ∀ᶠ h in 𝓝 s₀, Tendsto (fun k =>
            (∫ p, v p * c₁.chartValue (fun x => c₀.chartValue (fun y =>
              (Z (φ (κ k))).K (A.map α k x) ((Z (φ (κ k))).T + (x.time : ℝ)) (A.map β k y)
                ((Z (φ (κ k))).T + (y.time : ℝ))) h p) (h + (s₁ - s₀)) p₁
              ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) -
            ∫ p, v p * c₁.chartValue (fun x => c₀.chartValue (fun y =>
              (Z (φ (κ k))).K (A.map α k x) ((Z (φ (κ k))).T + (x.time : ℝ)) (A.map β k y)
                ((Z (φ (κ k))).T + (y.time : ℝ))) s₀ p) (s₀ + (s₁ - s₀)) p₁
              ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) atTop (𝓝 0)

/-- **`Thm1560KernelTranslationChartStatement` from the rows.** At every `h` near `s₀` the row
quantities converge to `F(h)` (`tendsto_rowChartPairIntegral`), so by the child
`F(h) - F(s₀) = 0`; `F` is constant near `s₀` and `F'(s₀) = 0`. -/
theorem thm1560KernelTranslationChart_of_rowAsymptotic
    (hrow : Thm1560RowTranslationAsymptoticStatement.{u} E) :
    Thm1560KernelTranslationChartStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU
  have hev := hrow Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀
    h₁ h₀ h01 p₁ hx₁ v hv hvc hvU
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hs₁0 : s₁ < 0 := (A.dom_subset α hx₁).1.2
  have hs₀0 : s₀ < 0 := by linarith
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₀.dim))
    c₀.Carrier
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  have he : s₀ + (s₁ - s₀) = s₁ := by ring
  have hτ : 0 < s₁ - s₀ := by linarith
  -- the open time set of the diagonal, and the joint smoothness of the limit integrand
  let T : Set ℝ := {h | h + (s₁ - s₀) ∈ c₁.openTimes ∧ h + (s₁ - s₀) < 0} ∩
    {h | h ∈ c₀.openTimes ∧ h < 0}
  have hTo : IsOpen T :=
    ((isOpen_openTimes_inter_Iio hRo hRl c₁ 0 h0).preimage
      (continuous_id.add continuous_const)).inter (isOpen_openTimes_inter_Iio hRo hRl c₀ 0 h0)
  have hs₀T : s₀ ∈ T := ⟨⟨by rw [he]; exact hO₁, by rw [he]; exact hs₁0⟩, hO₀, hs₀0⟩
  have hj := contMDiffOn_regularPartHeatKernel_chartProd hRo hRl c₁ c₀ h0
  let Ψ : ℝ × c₀.Carrier → ℝ := fun q => c₁.chartValue (fun x =>
    c₀.chartValue (R.flow.regularPartHeatKernel x) q.1 q.2) (q.1 + (s₁ - s₀)) p₁
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ Ψ (T ×ˢ univ) := by
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : ℝ × c₀.Carrier => ((q.1 + (s₁ - s₀), p₁), q)) :=
      ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_const).prodMk contMDiff_id
    exact hj.comp hι.contMDiffOn fun q hq => ⟨hq.1.1.1, hq.1.2.1, by linarith, hq.1.1.2⟩
  let μ := riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)
  -- the row quantities converge at every admissible time
  have hconv : ∀ h, h ∈ T → ∀ (hh₀ : h ∈ c₀.times) (hh₁ : h + (s₁ - s₀) ∈ c₁.times),
      c₁.toSpaceTime (p₁, ⟨h + (s₁ - s₀), hh₁⟩) ∈ A.dom α →
      (∀ p ∈ tsupport v, c₀.toSpaceTime (p, ⟨h, hh₀⟩) ∈ A.dom β) →
      Tendsto (fun k => ∫ p, v p * c₁.chartValue (fun x => c₀.chartValue (fun y =>
          (Z (φ (κ k))).K (A.map α k x) ((Z (φ (κ k))).T + (x.time : ℝ)) (A.map β k y)
            ((Z (φ (κ k))).T + (y.time : ℝ))) h p) (h + (s₁ - s₀)) p₁ ∂μ) atTop
        (𝓝 (∫ p, v p * Ψ (h, p) ∂μ)) := by
    intro h hT hh₀ hh₁ hxa hyb
    have hcΨ : Continuous fun p => Ψ (h, p) :=
      hΨ.continuousOn.comp_continuous (Continuous.prodMk_right h) fun p => ⟨hT, mem_univ p⟩
    exact tendsto_rowChartPairIntegral hlt hκ A α β c₁ c₀ hτ hh₀ hh₁ p₁ hxa hv.continuous hvc
      hyb μ ((hv.continuous.mul hcΨ).integrable_of_hasCompactSupport hvc.mul_right)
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
  have hlim₀ := hconv s₀ hs₀T (interior_subset h₀) (h1t.self_of_nhds)
    (hA.self_of_nhds _) (hBv.self_of_nhds _)
  have hloc : (fun h => ∫ p, v p * Ψ (h, p) ∂μ) =ᶠ[𝓝 s₀]
      fun _ => ∫ p, v p * Ψ (s₀, p) ∂μ := by
    filter_upwards [hev, hA, hBv, hT, h0t, h1t] with h hrh hAh hBh hTh hh0 hh1
    have hlim := hconv h hTh hh0 hh1 (hAh hh1) (hBh hh0)
    have hsub := hlim.sub hlim₀
    exact sub_eq_zero.1 (tendsto_nhds_unique hsub hrh)
  change deriv (fun h => ∫ p, v p * Ψ (h, p) ∂μ) s₀ = 0
  rw [hloc.deriv_eq]
  exact deriv_const _ _

end RicciFlow.Bamler.Structure
