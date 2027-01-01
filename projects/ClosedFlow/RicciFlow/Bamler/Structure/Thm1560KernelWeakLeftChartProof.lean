/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityLocalCharts
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof
import RicciFlow.Analysis.Integration.CompactSupportManifoldDerivatives

/-! # Theorem 15.60, the weak left identity in one pair of charts, from the translation law

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5482–5506.

The frozen child `Thm1560KernelWeakLeftChartStatement E` (`Thm1560KernelIdentityLocalCharts`)
is reduced to one child, `Thm1560KernelTranslationChartStatement E`: the paper's conclusion
`∂_h u''^∞_h + ∂_t u''^∞_h = 0` (TeX lines 5497–5498), read at `x₁` through the reproduction
formula (`eq_uhpp_uh_K`, TeX lines 5476–5479). In chart form, with `τ = s₁ - s₀`,

  `d/dh|_{h = s₀} ∫ v(p) K(c₁(p₁, h + τ); c₀(p, h)) dg_{s₀}(p) = 0`.

Proved here, with no new hypothesis:

* `deriv_diag_eq_add`: the chain rule along the diagonal `r ↦ (r + τ, r)` in `ℝ²`;
* `thm1560KernelWeakLeftChart_of_translation`: differentiation under the integral
  (`hasDerivAt_integral_mul_compact_support`, joint smoothness of `K`,
  `contMDiffOn_regularPartHeatKernel_chartProd`) splits the derivative into
  `∫ v ∂_{𝔱,x₁} K + ∫ v ∂_{𝔱,x₀} K`; the second term is `-∫ Δv K` by the conjugate heat
  equation with `R = 0` on `ℛ* ⊆ ℛ_{(a,0)}` and Green's identity
  (`integral_mul_deriv_chartValue_kernel_right`, the display, last two lines).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Chain rule along a diagonal line** in `ℝ²`: if `f` is differentiable at `(a, b)` and
`b + τ = a`, then `d/dr f(r + τ, r)` at `b` is the sum of the two partial derivatives. -/
theorem deriv_diag_eq_add {f : ℝ × ℝ → ℝ} {a b τ : ℝ} (hf : DifferentiableAt ℝ f (a, b))
    (hτ : b + τ = a) :
    deriv (fun r => f (r + τ, r)) b =
      deriv (fun σ => f (σ, b)) a + deriv (fun σ => f (a, σ)) b := by
  subst hτ
  have hL := hf.hasFDerivAt
  have g1 := hL.comp_hasDerivAt_of_eq b
    (((hasDerivAt_id' b).add_const τ).prodMk (hasDerivAt_id' b)) rfl
  have g2 := hL.comp_hasDerivAt_of_eq (b + τ)
    ((hasDerivAt_id' (b + τ)).prodMk (hasDerivAt_const (b + τ) b)) rfl
  have g3 := hL.comp_hasDerivAt_of_eq b
    ((hasDerivAt_const b (b + τ)).prodMk (hasDerivAt_id' b)) rfl
  have h1 : HasDerivAt (fun r => f (r + τ, r)) (fderiv ℝ f (b + τ, b) ((1 : ℝ), (1 : ℝ))) b :=
    g1
  have h2 : HasDerivAt (fun σ => f (σ, b)) (fderiv ℝ f (b + τ, b) ((1 : ℝ), (0 : ℝ)))
      (b + τ) := g2
  have h3 : HasDerivAt (fun σ => f (b + τ, σ)) (fderiv ℝ f (b + τ, b) ((0 : ℝ), (1 : ℝ))) b :=
    g3
  rw [h1.deriv, h2.deriv, h3.deriv, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (the translation law `∂_h u''^∞_h + ∂_t u''^∞_h = 0`, read at `x₁` in one pair of
charts).** Source: proof of Theorem 15.60, TeX lines 5482–5498, with the reproduction formula
`eq_uhpp_uh_K` (TeX lines 5476–5479) and Bamler II, Theorem 9.21 in local-chart form. Same
binders as `Thm1560KernelWeakLeftChartStatement`. With `τ = s₁ - s₀`,
`d/dh|_{h = s₀} ∫ v(p) K(c₁(p₁, h + τ); c₀(p, h)) dg_{s₀}(p) = 0`.

*Why true:* a regular chart's time direction is `∂_𝔱` (condition (4) of a regular chart: heat
flows pull back to drift-free heat solutions), so `p ↦ v(p)` on the slice `c₀(·, h)` is the
transport of `v` along `∂_𝔱`, i.e. `u''^∞_h(·, h)` (from `∂_t u''ⁱ_h + ∂_h u''ⁱ_h = 0` at
`t = h`, TeX line 5474, and `ψ_k^* ∂_t → ∂_𝔱`, `time_vector`). The transplant is built with the
maps `ψ^β_k` on `supp v ⊆ W_β` and read at `x₁ ∈ W_α` with `ψ^α_k` (`kernel_pairs α β`,
`density_joint`, `density_lower`). By `eq_uhpp_uh_K`, `u''^∞_h(x) = ∫ v(p) K(x; c₀(p, h))
dg_h(p)`. On `ℛ_{(a,0)}` we have `Ric = 0` (`Thm1560RicciFlatOn`), so `∂_h g = -2 Ric = 0` and
`dg_h = dg_{s₀}` near `supp v` for `h` near `s₀`; hence the integral in the statement is
`u''^∞_h(c₁(p₁, h + τ))`. Its `h`-derivative is `(∂_h u''^∞_h + ∂_𝔱 u''^∞_h)(x₁)`, which
vanishes by the Ricci-energy estimate of TeX lines 5487–5496 (hypothesis (B),
`Thm1560RicciEnergyVanishes`, Cauchy–Schwarz and the weighted Hessian bound) at the time
`s₁ > s₀`. -/
def Thm1560KernelTranslationChartStatement : Prop :=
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
          deriv (fun h => ∫ p, v p * c₁.chartValue (fun x =>
              c₀.chartValue (R.flow.regularPartHeatKernel x) h p) (h + (s₁ - s₀)) p₁
            ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) s₀ = 0

/-- **`Thm1560KernelWeakLeftChartStatement` from the translation law** (Theorem 15.60, proof,
TeX lines 5498–5506). Differentiating `∫ v(p) K(c₁(p₁, h + τ); c₀(p, h)) dg_{s₀}` under the
integral at `h = s₀` gives `∫ v (∂_{𝔱,x₁} K + ∂_{𝔱,x₀} K) dg_{s₀}`, which is `0` by the child;
and `∫ v ∂_{𝔱,x₀} K dg_{s₀} = -∫ Δv K dg_{s₀}` by the conjugate heat equation with `R = 0`. -/
theorem thm1560KernelWeakLeftChart_of_translation
    (hTr : Thm1560KernelTranslationChartStatement.{u} E) :
    Thm1560KernelWeakLeftChartStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU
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
  let x₁ := c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)
  have hs₀x : s₀ < x₁.time := h01
  -- the open time set of the diagonal
  let T : Set ℝ := {h | h + (s₁ - s₀) ∈ c₁.openTimes ∧ h + (s₁ - s₀) < 0} ∩
    {h | h ∈ c₀.openTimes ∧ h < 0}
  have hTo : IsOpen T :=
    ((isOpen_openTimes_inter_Iio hRo hRl c₁ 0 h0).preimage
      (continuous_id.add continuous_const)).inter (isOpen_openTimes_inter_Iio hRo hRl c₀ 0 h0)
  have hs₀T : s₀ ∈ T := ⟨⟨by rw [he]; exact hO₁, by rw [he]; exact hs₁0⟩, hO₀, hs₀0⟩
  have hj := contMDiffOn_regularPartHeatKernel_chartProd hRo hRl c₁ c₀ h0
  -- the kernel along the diagonal
  let Ψ : ℝ × c₀.Carrier → ℝ := fun q => c₁.chartValue (fun x =>
    c₀.chartValue (R.flow.regularPartHeatKernel x) q.1 q.2) (q.1 + (s₁ - s₀)) p₁
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ Ψ (T ×ˢ univ) := by
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : ℝ × c₀.Carrier => ((q.1 + (s₁ - s₀), p₁), q)) :=
      ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_const).prodMk contMDiff_id
    exact hj.comp hι.contMDiffOn fun q hq => ⟨hq.1.1.1, hq.1.2.1, by linarith, hq.1.1.2⟩
  let μ := riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)
  have hd := RicciFlow.Analysis.Integration.hasDerivAt_integral_mul_compact_support hTo μ Ψ hΨ
    v hv.continuous hvc hs₀T
  have hzero : ∫ y, v y * deriv (fun r => Ψ (r, y)) s₀ ∂μ = 0 := by
    rw [← hd.deriv]
    exact hTr Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁
      h₀ h01 p₁ hx₁ v hv hvc hvU
  -- the two partial derivatives
  let D1 : c₀.Carrier → ℝ := fun p => deriv (fun σ => c₁.chartValue (fun x =>
    R.flow.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁
  let D0 : c₀.Carrier → ℝ := fun p =>
    deriv (fun σ => c₀.chartValue (R.flow.regularPartHeatKernel x₁) σ p) s₀
  have hsplit : ∀ y, deriv (fun r => Ψ (r, y)) s₀ = D1 y + D0 y := by
    intro y
    let f2 : ℝ × ℝ → ℝ := fun z => c₁.chartValue (fun x =>
      c₀.chartValue (R.flow.regularPartHeatKernel x) z.2 y) z.1 p₁
    let O2 : Set (ℝ × ℝ) := ({z | z.1 ∈ c₁.openTimes ∧ z.1 < 0} ∩
      {z | z.2 ∈ c₀.openTimes ∧ z.2 < 0}) ∩ {z | z.2 < z.1}
    have hO2 : IsOpen O2 :=
      (((isOpen_openTimes_inter_Iio hRo hRl c₁ 0 h0).preimage continuous_fst).inter
        ((isOpen_openTimes_inter_Iio hRo hRl c₀ 0 h0).preimage continuous_snd)).inter
        (isOpen_lt continuous_snd continuous_fst)
    have hm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f2 O2 := by
      have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
          (fun z : ℝ × ℝ => ((z.1, p₁), (z.2, y))) :=
        (contMDiff_fst.prodMk contMDiff_const).prodMk (contMDiff_snd.prodMk contMDiff_const)
      exact hj.comp hι.contMDiffOn fun z hz => ⟨hz.1.1.1, hz.1.2.1, hz.2, hz.1.1.2⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    have hmem : ((s₁, s₀) : ℝ × ℝ) ∈ O2 := ⟨⟨⟨hO₁, hs₁0⟩, hO₀, hs₀0⟩, h01⟩
    have hf2 : DifferentiableAt ℝ f2 (s₁, s₀) :=
      (hm.contDiffOn.contDiffAt (hO2.mem_nhds hmem)).differentiableAt (by simp)
    change deriv (fun r => f2 (r + (s₁ - s₀), r)) s₀ = D1 y + D0 y
    rw [deriv_diag_eq_add hf2 he]
    simp only [f2, D1, D0, c₀.chartValue_of_mem _ (interior_subset h₀),
      c₁.chartValue_of_mem _ (interior_subset h₁), x₁]
  -- `R = 0` on the support of `v`
  have hR : ∀ p ∈ tsupport v, metricScalarAt (c₀.metric s₀) p = 0 := by
    intro p hp
    have hst := A.dom_subset β (hvU hp)
    have hreg := limitRowStar_subset_regularPart hRt hS hI hIn hcompat hst
    obtain ⟨hsw, -⟩ := hst
    exact metricScalarAt_eq_zero_of_metricRicciAt_eq_zero _
      (hflat c₀ s₀ (interior_subset h₀) p ⟨hreg, hsw.1, hsw.2⟩)
  have hD1 : Continuous D1 :=
    continuous_deriv_chartValue_kernel_left hRo hRl c₁ c₀ h₁ h₀ h0 hs₁0 h01 p₁
  have hi1 : Integrable (fun p => v p * D1 p) μ :=
    (hv.continuous.mul hD1).integrable_of_hasCompactSupport hvc.mul_right
  have hiΨ : Integrable (fun p => v p * deriv (fun r => Ψ (r, p)) s₀) μ :=
    RicciFlow.Analysis.Integration.integrable_mul_deriv_compact_support hTo μ Ψ hΨ v
      hv.continuous hvc hs₀T
  have hright := integral_mul_deriv_chartValue_kernel_right hRo hRl x₁ c₀ h₀ hs₀x hv hvc hR
  have hD0eq : (fun p => v p * D0 p) =
      fun p => v p * deriv (fun r => Ψ (r, p)) s₀ - v p * D1 p := by
    funext p
    rw [hsplit p]
    ring
  have hint0 : ∫ p, v p * D0 p ∂μ = -∫ p, v p * D1 p ∂μ := by
    rw [hD0eq, integral_sub hiΨ hi1, hzero, zero_sub]
  change ∫ p, v p * D1 p ∂μ = _
  have hfin : ∫ p, v p * D1 p ∂μ = ∫ p, sliceLaplacian c₀.metric s₀ v p *
      c₀.chartValue (R.flow.regularPartHeatKernel x₁) s₀ p ∂μ := by
    have h := hright
    change ∫ p, v p * D0 p ∂μ = _ at h
    rw [hint0, neg_inj] at h
    exact h
  rw [hfin]
  simp only [c₀.chartValue_of_mem _ (interior_subset h₀), x₁, μ]

end RicciFlow.Bamler.Structure
