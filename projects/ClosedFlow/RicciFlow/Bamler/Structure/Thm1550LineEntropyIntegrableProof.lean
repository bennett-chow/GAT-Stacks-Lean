/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofC
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560SlabKernelProof

/-! # Theorem 15.50 (v): integrability of the entropy density, over a moment and measurability

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430 (the bound `∫∫ |f e^{-f}| ≤ C` of (eq_general_fs_bounds)). This file proves
`Thm1550LineEntropyIntegrableStatement` (`Thm1550LineChildrenProofC.lean`) over three named
children:

* `Thm1550LineDeltaMeasurableStatement` (`Thm1550LineChildrenProofC.lean`, shared with the
  `δ → 0` line child): `K(z; ·)` is a.e. measurable for `ν_{z;s}` and `ℛ_s` is null-measurable;
* `Thm1550LineEntropyMomentStatement` (new, here): the upper moment
  `∫_{ℛ_{t-σ}} h⁺ dν_{z;t-σ} ≤ B` uniformly for `σ ∈ [τ/2, τ]`;
* `Thm1550LineAbsEntSliceMeasurableStatement` (new, here): `σ ↦ ∫_{ℛ_{t-σ}} |h| dν` is a.e.
  strongly measurable on `(τ/2, τ]`.

The floor `h ≥ -c` on `ℛ_{t-σ}`, `σ ∈ [τ/2, τ]`, is proved here (`elc1550EI_floor`) from the
closed slab kernel bound `thm1560SlabKernelBound` (Gaussian upper bound, `Lem_limit_HK_bound`(a))
and the positivity of `K` on `ℛ`. Then `|h| ≤ h⁺ + c`, so `h` is integrable on each regular
slice with `∫ |h| dν ≤ max B 0 + c` (`ν` is a probability measure), and the bounded measurable
function `σ ↦ ∫ |h| dν` is integrable on `(τ/2, τ]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal Interval
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Measure theory -/

/-- On a probability measure, a function with floor `-c` on `S` and finite upper moment
`∫_S f⁺ ≤ B` is integrable on `S` with `∫_S |f| ≤ max B 0 + c`. -/
theorem elc1550EI_integrable_of_floor {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Set α) (f : α → ℝ) (hf : AEStronglyMeasurable f (μ.restrict S))
    {c B : ℝ} (hc : 0 ≤ c) (hfl : ∀ x ∈ S, -c ≤ f x) (hS : NullMeasurableSet S μ)
    (hB : ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B) :
    Integrable f (μ.restrict S) ∧ ∫ x in S, |f x| ∂μ ≤ max B 0 + c := by
  have hgm : AEStronglyMeasurable (fun x => max (f x) 0) (μ.restrict S) :=
    (hf.aemeasurable.max aemeasurable_const).aestronglyMeasurable
  have hg0 : 0 ≤ᵐ[μ.restrict S] fun x => max (f x) 0 :=
    Eventually.of_forall fun x => le_max_right _ _
  have hofr : (fun x => ENNReal.ofReal (max (f x) 0)) = fun x => ENNReal.ofReal (f x) := by
    funext x
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  have hB' : ∫⁻ x in S, ENNReal.ofReal (max (f x) 0) ∂μ ≤ ENNReal.ofReal (max B 0) := by
    rw [hofr]
    exact hB.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hg : Integrable (fun x => max (f x) 0) (μ.restrict S) := by
    refine ⟨hgm, (hasFiniteIntegral_iff_ofReal hg0).2 ?_⟩
    exact hB'.trans_lt ENNReal.ofReal_lt_top
  have hbd : ∀ᵐ x ∂μ.restrict S, |f x| ≤ max (f x) 0 + c := by
    filter_upwards [ae_restrict_mem₀ hS] with x hx
    have := hfl x hx
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      linarith
    · rw [abs_of_nonpos h, max_eq_right h]
      linarith
  have hgc : Integrable (fun x => max (f x) 0 + c) (μ.restrict S) := hg.add (integrable_const c)
  refine ⟨Integrable.mono' hgc hf (hbd.mono fun x hx => by rwa [Real.norm_eq_abs]), ?_⟩
  calc ∫ x in S, |f x| ∂μ ≤ ∫ x in S, (max (f x) 0 + c) ∂μ :=
        integral_mono_ae (Integrable.mono' hgc hf
          (hbd.mono fun x hx => by rwa [Real.norm_eq_abs])).abs hgc hbd
    _ = (∫ x in S, max (f x) 0 ∂μ) + μ.real S * c := by
        rw [integral_add hg (integrable_const c), integral_const, smul_eq_mul,
          measureReal_restrict_apply_univ]
    _ ≤ max B 0 + 1 * c := by
        gcongr
        · rw [integral_eq_lintegral_of_nonneg_ae hg0 hgm]
          exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) hB'
        · exact measureReal_le_one
    _ = max B 0 + c := by ring

/-! ## The floor -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **The floor `h ≥ -c`** (Bamler III, `Lem_limit_HK_bound`(a) on the slab): for a regular
point `z` of an `𝔽`-limit of limit rows and `τ > 0`, there is `c ≥ 0` with
`-log K(z; x) - (n/2) log(4πσ) ≥ -c` for `σ ∈ [τ/2, τ]` and `x ∈ ℛ_{𝔱(z)-σ}`. -/
theorem elc1550EI_floor [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit Z φ R C) (t : R.times) (τ : ℝ) (hτ : 0 < τ)
    (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ σ ∈ Icc (τ / 2) τ, ∀ h : 0 < σ ∧ (t : ℝ) - σ ∈ R.times,
      ∀ x ∈ regularSlice R.flow ⟨_, h.2⟩,
        -c ≤ -Real.log (R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * σ) := by
  obtain ⟨Kmax, hK⟩ := thm1560SlabKernelBound (thm1560LimitGaussianUpper_closed (E := E))
    Y Z hlim φ R C hZ ⟨⟨t, z⟩, hz⟩ ((t : ℝ) - τ) ((t : ℝ) - τ / 2)
    (by change (t : ℝ) - τ / 2 < t; linarith)
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  refine ⟨max (Real.log Kmax + (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)) 0,
    le_max_right _ _, fun σ hσ h x hx => ?_⟩
  have hKpos : 0 < R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩ :=
    regularPartHeatKernel_pos_of_isHConcentrated hIo hIl hH hx
      (by change (t : ℝ) - σ < t; linarith [h.1])
  have hKle := hK ⟨⟨⟨_, h.2⟩, x⟩, hx⟩ (by change (t : ℝ) - τ ≤ (t : ℝ) - σ; linarith [hσ.2])
    (by change (t : ℝ) - σ ≤ (t : ℝ) - τ / 2; linarith [hσ.1])
  have h1 := Real.log_le_log hKpos hKle
  have h2 : Real.log (4 * Real.pi * σ) ≤ Real.log (4 * Real.pi * τ) :=
    Real.log_le_log (by have := h.1; positivity) (by gcongr; exact hσ.2)
  have h3 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  have h5 := le_max_left
    (Real.log Kmax + (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)) 0
  linarith

/-! ## The children -/

variable (E) in
/-- **Child (upper moment of the entropy density; source: (eq_general_fs_bounds)).** With the
hypotheses of `Thm1550LineEntropyIntegrableStatement`: there is `B` with
`∫_{ℛ_{t-σ}} h⁺ dν_{z;t-σ} ≤ B` for every `σ ∈ [τ/2, τ]`, where
`h = -log K(z; ·) - (n/2) log(4πσ)`.

*Why true.* On `ℛ_s`, `dν_{z;s} = K(z; ·) dg_s` (Bamler II, Theorem 9.12(f)) and
`K = (4πσ)^{-n/2} e^{-h}`, so `h⁺ ≤ 2 e^{h/2}` gives
`∫ h⁺ dν ≤ 2 (4πσ)^{-n/4} ∫_{ℛ_s} K^{1/2} dg_s`. The Gaussian upper bound
(`Thm1560LimitGaussianUpperStatement`, closed) gives
`K^{1/2} ≤ C σ^{-n/4} e^{-d²/(20σ)}` with `d = d_{W₁}(ν_{z;s}, δ_x)`, uniformly for
`σ ∈ [τ/2, τ]`; covering `{d ≤ r} ∩ ℛ_s` by `P*`-cells of unit size with the closed cell volume
bound (`Thm1560PStarCellSliceVolumeStatement`) gives polynomial volume growth in `r`, so the
Gaussian integral is bounded uniformly in `σ` (the source's `∫∫ |f e^{-f}| ≤ C`). -/
def Thm1550LineEntropyMomentStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
        ∃ B : ℝ, ∀ σ ∈ Icc (τ / 2) τ, ∀ h : 0 < σ ∧ (t : ℝ) - σ ∈ R.times,
          lintegral ((R.flow.kernel ⟨_, h.2⟩ t (sub_le_self _ h.1.le) z).restrict
              (regularSlice R.flow ⟨_, h.2⟩))
            (fun x => ENNReal.ofReal
              (-Real.log (R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩) -
                (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * σ))) ≤
            ENNReal.ofReal B

variable (E) in
/-- **Child (measurability in the lag of `∫ |h| dν`).** With the hypotheses of
`Thm1550LineEntropyIntegrableStatement`: `σ ↦ ∫_{ℛ_{t-σ}} |h| dν_{z;t-σ}`
(`elc1550AbsEntSlice`) is a.e. strongly measurable on `(τ/2, τ]`.

*Why true.* As for `Thm1550LineDeltaMeasurableStatement`: `ℛ` is open in spacetime and
`(s, x) ↦ K(z; (s, x))` is continuous on it (`RegularPartHeatKernelContinuity.lean`); in a
countable cover of `ℛ ∩ {a < 𝔱 < t}` by regular product charts with a partition of unity, the
integrand `|h| K` is a jointly measurable nonnegative function of `(s, chart point)`, and
`∫ |h| dν_{z;s} = ∫_{ℛ_s} |h| K dg_s` is measurable in `s` by Tonelli. -/
def Thm1550LineAbsEntSliceMeasurableStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
        AEStronglyMeasurable
          (fun σ => elc1550AbsEntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ)
          (volume.restrict (Ioc (τ / 2) τ))

/-! ## The proof -/

/-- **`Thm1550LineEntropyIntegrableStatement` over the measurability, moment and
lag-measurability children.** -/
theorem thm1550LineEntropyIntegrable_of_children {k : ℕ}
    (hMeas : Thm1550LineDeltaMeasurableStatement.{u} E k)
    (hMom : Thm1550LineEntropyMomentStatement.{u} E k)
    (hLag : Thm1550LineAbsEntSliceMeasurableStatement.{u} E k) :
    Thm1550LineEntropyIntegrableStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 τ hτ hτa z hz
  obtain ⟨-, hm2⟩ := hMeas Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv
    hgram hhess htime htie hker t hat ht0 τ hτ hτa z hz
  obtain ⟨B, hB⟩ := hMom Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv
    hgram hhess htime htie hker t hat ht0 τ hτ hτa z hz
  have hσm := hLag Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv
    hgram hhess htime htie hker t hat ht0 τ hτ hτa z hz
  obtain ⟨c, hc0, hc⟩ := elc1550EI_floor E Y Z hlim φ R C hZ t τ hτ z hz
  have hslice : ∀ σ ∈ Icc (τ / 2) τ, ∀ h : 0 < σ ∧ (t : ℝ) - σ ∈ R.times,
      Integrable (fun x => -Real.log (R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * σ))
        ((R.flow.kernel ⟨_, h.2⟩ t (sub_le_self _ h.1.le) z).restrict
          (regularSlice R.flow ⟨_, h.2⟩)) ∧
      integral ((R.flow.kernel ⟨_, h.2⟩ t (sub_le_self _ h.1.le) z).restrict
          (regularSlice R.flow ⟨_, h.2⟩))
        (fun x => |-Real.log (R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩) -
            (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * σ)|) ≤ max B 0 + c := by
    intro σ hσ h
    have hs := hm2 ⟨_, h.2⟩ (sub_le_self _ h.1.le) (by change a < (t : ℝ) - σ; linarith [hσ.2])
      (by change (t : ℝ) - σ < t; linarith [h.1])
    have hf := ((hs.1.log.neg.sub_const ((Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * σ))).mono_measure
      (Measure.restrict_le_self (s := regularSlice R.flow ⟨_, h.2⟩))).aestronglyMeasurable
    exact elc1550EI_integrable_of_floor _ _ _ hf hc0 (hc σ hσ h) hs.2 (hB σ hσ h)
  have hI0 : R.times = Iic 0 := hZ.2.1
  refine ⟨fun σ hσ h => (hslice σ hσ h).1, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine Integrable.of_bound hσm (max B 0 + c)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_))
  have h : 0 < σ ∧ (((⟨t, z⟩ : R.flow.SpaceTime)).time : ℝ) - σ ∈ R.times := by
    refine ⟨by linarith [hσ.1], ?_⟩
    exact (Set.ext_iff.1 hI0 _).2 (mem_Iic.2 (by change (t : ℝ) - σ ≤ 0; linarith [hσ.1]))
  rw [elc1550AbsEntSlice, dite_eq_left h, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact (hslice σ ⟨hσ.1.le, hσ.2⟩ h).2

end RicciFlow.Bamler.Structure
