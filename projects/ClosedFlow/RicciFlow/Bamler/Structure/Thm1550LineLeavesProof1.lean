/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofA
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofG

/-! # Theorem 15.50 (v) line leaves: both lag-measurability leaves over one metric-flow lemma

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430. The two lag-measurability leaves

* `Thm1550LineTruncSliceMeasurableStatement` (`Thm1550LineChildrenProofA.lean`, weight `η_r`),
* `Thm1550LineDeltaSliceMeasurableStatement` (`Thm1550LineChildrenProofF.lean`, weight `1`),

are proved here over one named child about a general metric flow,
`Elc1550LagMeasurableStatement`: for a weight `w` with `|w| ≤ 1`, Borel on slices, continuous
in every regular chart before `𝔱(z)` (`Elc1550ChartContinuousBefore`), and a kernel bound
`K(z; ·) ≤ Kmax` on the slab `[𝔱(z) - τ, 𝔱(z) - τ/2]`, the truncated slice integral is a.e.
strongly measurable in the lag on `(τ/2, τ]`. None of the limit-row data enters that child.

* `elc1550L1_chartContinuous_one`, `elc1550L1_chartContinuous_cutWeight`: both weights are
  chart-continuous (the cutoff by Lemma 15.27 (b3), `IsSmoothWithGradientTimeBounds`).
* `elc1550L1_truncSlice_eq_zero_of_nonpos`: for `δ ≤ 0` the level cutoff vanishes on
  `K ≥ 0`, so the truncated slice integral is `0`.
* The kernel bound is the closed `thm1560SlabKernelBound thm1560LimitGaussianUpper_closed`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **A weight is continuous in every regular chart before time `T`**: for every regular chart
`φ`, the chart representation `(s, p) ↦ w(φ(p, s))` is continuous on
`{s ∈ openTimes φ | s < T} × M'`. -/
def Elc1550ChartContinuousBefore {I : Set ℝ} (F : MetricFlow.{u} I) (T : ℝ)
    (w : F.SpaceTime → ℝ) : Prop :=
  ∀ φ : F.RegularChart, ContinuousOn (fun q : ℝ × φ.Carrier => φ.chartValue w q.1 q.2)
    ({s | s ∈ φ.openTimes ∧ s < T} ×ˢ univ)

/-- **Child (lag measurability over a general metric flow).** Let `F` be a metric flow over an
order-connected, nontrivial time set without a least time, `z ∈ 𝒳`, `τ > 0`, `δ > 0`, and `w` a
weight with `|w| ≤ 1` that is continuous in the regular charts before `𝔱(z)`. If `K(z; ·) ≤ Kmax`
on the regular part of the slab `[𝔱(z) - τ, 𝔱(z) - τ/2]`, then
`σ ↦ elc1550TruncSlice F n w δ z σ` is a.e. strongly measurable on `(τ/2, τ]`. (The weight is
also assumed Borel on each slice; both weights of the leaves are.)

*Why true.* `ℛ` is second countable (`secondCountableTopology_regularPart_of_ordConnected`), and
every regular point `y` with `𝔱(y) < 𝔱(z)` lies in the open image of a regular chart `φ` over
`{s ∈ openTimes φ | s < 𝔱(z)}` (open in `ℝ`, `isOpen_openTimes_inter_Iio`). Take a countable
subcover and disjointify it into Borel pieces `A_j ⊆ φ_j(M'_j × J_j)`. On each slice, the
integral over `ℛ_s` is the sum over `j` of the integrals over `(A_j)_s` (bounded integrand,
`elc1550A_truncSlice_abs_le`, probability measure). Through `φ_{j,s}` (a measurable embedding
of the slice) and `comap_kernel_eq_withDensity_regularPartHeatKernel`, the `j`-th integral is
`∫_{M'_j} 1_{A_j} G(s, K) w K ρ_j(s, ·) dg_j`, with `dg'_{j,s} = ρ_j(s, ·) dg_j` for a fixed
reference metric (`riemannianVolumeMeasure_eq_withDensity`), `ρ_j` jointly continuous, `K`
jointly continuous (`contMDiffOn_regularPartHeatKernel`) and `w` chart-continuous. The integrand
is jointly measurable on `ℝ × M'_j`, so the `j`-th integral is measurable in `s` (Fubini–Tonelli,
`StronglyMeasurable.integral_prod_right`); the series converges pointwise, so its sum is
measurable. -/
def Elc1550LagMeasurableStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → I.Nontrivial →
    (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (n : ℕ) (w : F.SpaceTime → ℝ), (∀ y, |w y| ≤ 1) →
    (∀ s : I, Measurable (fun y : F.Slice s => w ⟨s, y⟩)) →
    ∀ z : F.SpaceTime, Elc1550ChartContinuousBefore F z.time w →
    ∀ δ : ℝ, 0 < δ → ∀ τ Kmax : ℝ, 0 < τ →
      (∀ y : F.SpaceTime, y ∈ F.regularPart → (z.time : ℝ) - τ ≤ y.time →
        (y.time : ℝ) ≤ (z.time : ℝ) - τ / 2 → F.regularPartHeatKernel z y ≤ Kmax) →
      AEStronglyMeasurable (fun σ => elc1550TruncSlice F n w δ z σ)
        (volume.restrict (Ioc (τ / 2) τ))

/-! ## The weights are chart-continuous -/

/-- The constant weight `1` is chart-continuous. -/
theorem elc1550L1_chartContinuous_one {I : Set ℝ} (F : MetricFlow.{u} I) (T : ℝ) :
    Elc1550ChartContinuousBefore F T (fun _ => 1) := by
  intro φ
  refine (continuousOn_const (c := (1 : ℝ))).congr fun q hq => ?_
  exact φ.chartValue_of_mem (fun _ => (1 : ℝ)) (φ.openTimes_subset hq.1.1) q.2

/-- **The cutoff weight is chart-continuous** (Lemma 15.27 (b3): `η_r` is smooth on `ℛ`). -/
theorem elc1550L1_chartContinuous_cutWeight {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (f : F.regularPart → ℝ) {Cx Ct : ℝ}
    (hf : IsSmoothWithGradientTimeBounds (thm1560Spacetime F hI hIn hcompat) f Cx Ct) (T : ℝ) :
    Elc1550ChartContinuousBefore F T (elc1550CutWeight F f) := by
  classical
  intro φ
  rintro ⟨s, p⟩ ⟨⟨hs, hsT⟩, -⟩
  obtain ⟨w, W, hW, hwW, hweq⟩ := (hf φ.toRegularPartChart ⟨φ, rfl⟩ (p, ⟨s, hs⟩)).1
  have hW' : W ∈ 𝓝 (p, s) := hW
  have hsw : Continuous (Prod.swap : ℝ × φ.Carrier → φ.Carrier × ℝ) := continuous_swap
  have hwc : ContinuousAt (fun q : ℝ × φ.Carrier => w (q.2, q.1)) (s, p) :=
    (hwW.continuousOn.continuousAt hW').comp (f := Prod.swap) hsw.continuousAt
  have hev : ∀ᶠ q in 𝓝 (s, p), (q.2, q.1) ∈ W :=
    hsw.continuousAt.preimage_mem_nhds (f := Prod.swap) hW'
  have heq : ∀ q : ℝ × φ.Carrier, q ∈ {s | s ∈ φ.openTimes ∧ s < T} ×ˢ (univ : Set φ.Carrier) →
      (q.2, q.1) ∈ W → φ.chartValue (elc1550CutWeight F f) q.1 q.2 = w (q.2, q.1) := by
    rintro ⟨s', p'⟩ ⟨⟨hs', -⟩, -⟩ hq
    have h1 := hweq (p', ⟨s', hs'⟩) hq
    rw [φ.chartValue_of_mem _ hs'.1]
    have hreg : φ.toSpaceTime (p', ⟨s', hs'.1⟩) ∈ F.regularPart := ⟨φ, hs'.2, _, rfl⟩
    simp only [elc1550CutWeight, dite_eq_left hreg]
    rw [h1]
    exact congrArg f (Subtype.ext rfl)
  refine (hwc.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with q hq hqW
    exact heq q hq hqW
  · exact heq (s, p) ⟨⟨hs, hsT⟩, trivial⟩ (mem_of_mem_nhds hW')

/-! ## Nonpositive levels -/

/-- The heat kernel is nonnegative everywhere (it is `0` off its domain). -/
theorem elc1550L1_kernel_nonneg {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x y : F.SpaceTime) : 0 ≤ F.regularPartHeatKernel x y := by
  by_cases h : y ∈ F.regularPart ∧ (y.time : ℝ) < x.time
  · exact regularPartHeatKernel_nonneg hI hIl h.1 h.2
  · rw [regularPartHeatKernel_of_not_mem h]

/-- **For `δ ≤ 0` the truncated slice integral vanishes**: the level cutoff `ψ_δ` is `0` on
`[0, ∞)`. -/
theorem elc1550L1_truncSlice_eq_zero_of_nonpos {I : Set ℝ} (F : MetricFlow.{u} I)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (n : ℕ) (w : F.SpaceTime → ℝ)
    {δ : ℝ} (hδ : δ ≤ 0) (z : F.SpaceTime) (σ : ℝ) : elc1550TruncSlice F n w δ z σ = 0 := by
  unfold elc1550TruncSlice
  split_ifs with h
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have hK := elc1550L1_kernel_nonneg hI hIl z ⟨⟨_, h.2⟩, y⟩
    have hc : 0 ≤ (4 * Real.pi * σ) ^ ((n : ℝ) / 2) :=
      Real.rpow_nonneg (by have := h.1; positivity) _
    have hψ : elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) *
        F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) = 0 := by
      unfold elc1550LevelCut
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos (by linarith [mul_nonneg hc hK]) hδ)
    simp only [Pi.zero_apply]
    rw [hψ, mul_zero, zero_mul]
  · rfl

/-! ## The two leaves -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550LineTruncSliceMeasurableStatement` over the metric-flow lag-measurability
child.** -/
theorem thm1550LineTruncSliceMeasurable_of_lag (hL : Elc1550LagMeasurableStatement.{u})
    (k : ℕ) : Thm1550LineTruncSliceMeasurableStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa z hz δ hδ r hr
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  obtain ⟨Kmax, hKmax⟩ := thm1560SlabKernelBound thm1560LimitGaussianUpper_closed Y Z hlim φ R C
    hZ ⟨⟨t, z⟩, hz⟩ ((t : ℝ) - τ) ((t : ℝ) - τ / 2) (by change (t : ℝ) - τ / 2 < t; linarith)
  have hw : ∀ x, |elc1550CutWeight R.flow (η r) x| ≤ 1 := by
    intro x
    unfold elc1550CutWeight
    split_ifs with hx
    · have h01 := (hcd.2.2 r hr).1 ⟨x, hx⟩
      rw [abs_le]
      exact ⟨by linarith [h01.1], h01.2⟩
    · simp
  exact hL R.flow hI' hIn' hIl _ _ hw
    (elc1550G_measurable_cutWeight hI' hIl hIn' hcompat' (η r) (hcd.2.2 r hr).2.2.2.1) ⟨t, z⟩
    (elc1550L1_chartContinuous_cutWeight hI' hIn' hcompat' (η r) (hcd.2.2 r hr).2.2.2.1 _)
    δ hδ τ Kmax hτ fun x hx h1 h2 => hKmax ⟨x, hx⟩ h1 h2

/-- **`Thm1550LineDeltaSliceMeasurableStatement` over the metric-flow lag-measurability
child.** -/
theorem thm1550LineDeltaSliceMeasurable_of_lag (hL : Elc1550LagMeasurableStatement.{u})
    (k : ℕ) : Thm1550LineDeltaSliceMeasurableStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 τ hτ hτa z hz δ
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIn' : R.times.Nontrivial := by
    rw [hI0]
    exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  rcases le_or_gt δ 0 with hδ | hδ
  · have h0 : (fun σ => elc1550TruncSlice R.flow (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, z⟩ σ) =
        fun _ => 0 :=
      funext fun σ => elc1550L1_truncSlice_eq_zero_of_nonpos R.flow hIo hIl _ _ hδ _ σ
    rw [h0]
    exact aestronglyMeasurable_const
  obtain ⟨Kmax, hKmax⟩ := thm1560SlabKernelBound thm1560LimitGaussianUpper_closed Y Z hlim φ R C
    hZ ⟨⟨t, z⟩, hz⟩ ((t : ℝ) - τ) ((t : ℝ) - τ / 2) (by change (t : ℝ) - τ / 2 < t; linarith)
  exact hL R.flow hIo hIn' hIl _ _ (fun _ => by simp) (fun _ => measurable_const) ⟨t, z⟩
    (elc1550L1_chartContinuous_one R.flow _) δ hδ τ Kmax hτ
    fun x hx h1 h2 => hKmax ⟨x, hx⟩ h1 h2

end RicciFlow.Bamler.Structure
