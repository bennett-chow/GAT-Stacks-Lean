/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofB
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive

/-! # Theorem 15.50 (v): the `δ → 0` line child, over measurability and entropy integrability

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430 ("letting `δ → 0` and using (eq_general_fs_bounds)"). This file proves
`Thm1550LineTruncDeltaLimitStatement` (`Thm1550EntropyLineConstancyChildren.lean`) over two
named children:

* `Thm1550LineDeltaMeasurableStatement`: `σ ↦ elc1550TruncSlice 1 δ z σ` is a.e. strongly
  measurable on `(τ/2, τ]` for every `δ`; on each slice `K(z; ·)` is a.e. measurable and the
  regular slice is null-measurable;
* `Thm1550LineEntropyIntegrableStatement`: `h = -log K - (n/2) log(4πσ)` is integrable on each
  regular slice for `ν_{z;t-σ}`, and `σ ↦ ∫_{ℛ_{t-σ}} |h| dν` is interval integrable on
  `[τ/2, τ]` (the source's `∫∫ |f e^{-f}| ≤ C`).

The proof: since `K > 0` on `ℛ` (`regularPartHeatKernel_pos_of_isHConcentrated`),
`ψ_δ((4πσ)^{n/2} K) = 1` once `2δ ≤ (4πσ)^{n/2} K`; dominated convergence in `y` (bound `|h|`)
and then in `σ` (bound `∫ |h| dν`) gives `∫_{τ/2}^{τ} ∫ h dν dσ`, which is
`thm1550IntNash z τ + nτ/4` since `𝒩_z(σ) = ∫ h dν - n/2` and `∫_{τ/2}^{τ} n/2 = nτ/4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal Interval
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The untruncated slice integrals -/

/-- `∫_{ℛ_{𝔱(z)-σ}} h dν_{z;𝔱(z)-σ}` with `h = -log K(z; ·) - (n/2) log(4πσ)`, that is
`limitPointedNash F n z σ + n/2` (junk `0` off the domain). -/
def elc1550EntSlice {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (z : F.SpaceTime) (σ : ℝ) :
    ℝ :=
  open scoped Classical in
  if h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I then
    ∫ y in regularSlice F ⟨_, h.2⟩,
        (-Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * σ))
      ∂F.kernel ⟨_, h.2⟩ z.time (show (z.time : ℝ) - σ ≤ z.time from sub_le_self _ h.1.le)
        z.point
  else 0

/-- `∫_{ℛ_{𝔱(z)-σ}} |h| dν_{z;𝔱(z)-σ}` (junk `0` off the domain). -/
def elc1550AbsEntSlice {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (z : F.SpaceTime) (σ : ℝ) :
    ℝ :=
  open scoped Classical in
  if h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I then
    ∫ y in regularSlice F ⟨_, h.2⟩,
        |-Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)|
      ∂F.kernel ⟨_, h.2⟩ z.time (show (z.time : ℝ) - σ ≤ z.time from sub_le_self _ h.1.le)
        z.point
  else 0

theorem elc1550C_abs_mul_le (X ψ w : ℝ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hw : |w| ≤ 1) :
    |X * ψ * w| ≤ |X| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hψ0]
  calc |X| * ψ * |w| ≤ |X| * 1 * 1 := by gcongr
    _ = |X| := by ring

/-- `|elc1550TruncSlice 1 δ z σ| ≤ elc1550AbsEntSlice z σ`. -/
theorem elc1550C_truncSlice_abs_le {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (δ : ℝ)
    (z : F.SpaceTime) (σ : ℝ)
    (hint : ∀ h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I,
      Integrable (fun y => -Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * σ))
        ((F.kernel ⟨_, h.2⟩ z.time (sub_le_self _ h.1.le) z.point).restrict
          (regularSlice F ⟨_, h.2⟩))) :
    |elc1550TruncSlice F n (fun _ => 1) δ z σ| ≤ elc1550AbsEntSlice F n z σ := by
  unfold elc1550TruncSlice elc1550AbsEntSlice
  by_cases h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I
  · simp only [dite_eq_left h]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint h).abs (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact elc1550C_abs_mul_le _ _ _ (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _) (by simp)
  · simp only [dite_eq_right h, abs_zero, le_refl]

/-- `|elc1550EntSlice z σ| ≤ elc1550AbsEntSlice z σ`. -/
theorem elc1550C_entSlice_abs_le {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (z : F.SpaceTime) (σ : ℝ) :
    |elc1550EntSlice F n z σ| ≤ elc1550AbsEntSlice F n z σ := by
  unfold elc1550EntSlice elc1550AbsEntSlice
  by_cases h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I
  · simp only [dite_eq_left h]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y => -Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * σ))
  · simp only [dite_eq_right h, abs_zero, le_refl]

/-- **At a fixed lag, the `δ`-truncated slice integral tends to `∫ h dν` as `δ → 0⁺`.** -/
theorem elc1550C_truncSlice_tendsto {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (z : F.SpaceTime) (σ : ℝ)
    (hpos : ∀ y : F.SpaceTime, y ∈ F.regularPart → (y.time : ℝ) < z.time →
      0 < F.regularPartHeatKernel z y)
    (hmK : ∀ h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I,
      AEMeasurable (fun y => F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩)
        (F.kernel ⟨_, h.2⟩ z.time (sub_le_self _ h.1.le) z.point))
    (hS : ∀ h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I, NullMeasurableSet (regularSlice F ⟨_, h.2⟩)
        (F.kernel ⟨_, h.2⟩ z.time (sub_le_self _ h.1.le) z.point))
    (hint : ∀ h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I,
      Integrable (fun y => -Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * σ))
        ((F.kernel ⟨_, h.2⟩ z.time (sub_le_self _ h.1.le) z.point).restrict
          (regularSlice F ⟨_, h.2⟩))) :
    Tendsto (fun δ => elc1550TruncSlice F n (fun _ => 1) δ z σ) (𝓝[>] 0)
      (𝓝 (elc1550EntSlice F n z σ)) := by
  unfold elc1550TruncSlice elc1550EntSlice
  by_cases h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I
  swap
  · simp only [dite_eq_right h]
    exact tendsto_const_nhds
  simp only [dite_eq_left h]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => |-Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)|) ?_ ?_ (hint h).abs ?_
  · refine Eventually.of_forall fun δ => ?_
    have hKm := hmK h
    have hm := ((hKm.log.neg.sub_const ((n : ℝ) / 2 * Real.log (4 * Real.pi * σ))).mul
      (Real.smoothTransition.continuous.measurable.comp_aemeasurable
        (((hKm.const_mul ((4 * Real.pi * σ) ^ ((n : ℝ) / 2))).sub_const δ).div_const δ))).mul
      (aemeasurable_const (b := (1 : ℝ)))
    exact (hm.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  · refine Eventually.of_forall fun δ => Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    exact elc1550C_abs_mul_le _ _ _ (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _) (by simp)
  · filter_upwards [ae_restrict_mem₀ (hS h)] with y hy
    have hK := hpos _ hy (by change (z.time : ℝ) - σ < z.time; linarith [h.1])
    have hc : 0 < (4 * Real.pi * σ) ^ ((n : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by have := h.1; positivity) _
    have ha := mul_pos hc hK
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos ha)] with δ hδ
    have h1 : elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) *
        F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
    simp only [h1, mul_one]

/-! ## The children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (measurability, weight `1`).** With the hypotheses of
`Thm1550LineTruncDeltaLimitStatement`: for every `δ`, `σ ↦ elc1550TruncSlice 1 δ z σ` is a.e.
strongly measurable on `(τ/2, τ]`; and for every time `s ∈ (a, 𝔱(z))`, `y ↦ K(z; (s, y))` is
a.e. measurable for `ν_{z;s}` and the regular slice `ℛ_s` is null-measurable.

*Why true.* As for `Thm1550LineTruncSliceMeasurableStatement` and
`Thm1550LineSliceIntegrandMeasurableStatement` (weight `1` is smooth): `ℛ_s` is open in the slice
(the regular chart slice maps at the interior time `s` are open embeddings,
`isOpenEmbedding_slice_of_leftAccumulation`), hence Borel; `K(z; ·)` is continuous on it
and `0` off it; the slice integral is measurable in `s` by Tonelli over a countable chart
cover with a partition of unity. -/
def Thm1550LineDeltaMeasurableStatement (k : ℕ) : Prop :=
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
        (∀ δ : ℝ, AEStronglyMeasurable (fun σ => elc1550TruncSlice R.flow
          (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, z⟩ σ) (volume.restrict (Ioc (τ / 2) τ))) ∧
        ∀ (s : R.times) (hs : s ≤ t), a < (s : ℝ) → (s : ℝ) < t →
          AEMeasurable (fun x => R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨s, x⟩)
              (R.flow.kernel s t hs z) ∧
            NullMeasurableSet (regularSlice R.flow s) (R.flow.kernel s t hs z)

variable (E) in
/-- **Child (integrability of the entropy density; source: (eq_general_fs_bounds)).** With the
hypotheses of `Thm1550LineTruncDeltaLimitStatement`: for `σ ∈ [τ/2, τ]`,
`h = -log K(z; ·) - (n/2) log(4πσ)` is integrable on `ℛ_{t-σ}` for `ν_{z;t-σ}`, and
`σ ↦ ∫_{ℛ_{t-σ}} |h| dν` is interval integrable on `[τ/2, τ]`.

*Why true.* Bamler III Lemmas 15.9 / 15.16 on the limit: `h ≥ -C` from the Gaussian upper bound
(`thm1560SlabKernelBound`), and `∫ |h| dν = ∫ |h| (4πσ)^{-n/2} e^{-h} dg ≤ C` uniformly for
`σ ∈ [τ/2, τ]` (the source's `∫∫ |f e^{-f}| ≤ C`, from the Gaussian upper bound and the
`P*`-cell volume bounds `Thm1560PStarCellSliceVolumeStatement`, closed). Measurability in `σ`
as for `Thm1550LineDeltaMeasurableStatement`. -/
def Thm1550LineEntropyIntegrableStatement (k : ℕ) : Prop :=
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
        (∀ σ ∈ Icc (τ / 2) τ, ∀ h : 0 < σ ∧ (t : ℝ) - σ ∈ R.times,
          Integrable (fun x => -Real.log (R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩) -
              (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * σ))
            ((R.flow.kernel ⟨_, h.2⟩ t (sub_le_self _ h.1.le) z).restrict
              (regularSlice R.flow ⟨_, h.2⟩))) ∧
        IntervalIntegrable (fun σ => elc1550AbsEntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ)
          volume (τ / 2) τ

/-! ## The proof -/

/-- **`Thm1550LineTruncDeltaLimitStatement` over the measurability and entropy-integrability
children.** -/
theorem thm1550LineTruncDeltaLimit_of_children {k : ℕ}
    (hMeas : Thm1550LineDeltaMeasurableStatement.{u} E k)
    (hEnt : Thm1550LineEntropyIntegrableStatement.{u} E k) :
    Thm1550LineTruncDeltaLimitStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 τ hτ hτa z hz
  obtain ⟨hm1, hm2⟩ := hMeas Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv
    hgram hhess htime htie hker t hat ht0 τ hτ hτa z hz
  obtain ⟨hi1, hi2⟩ := hEnt Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv
    hgram hhess htime htie hker t hat ht0 τ hτ hτa z hz
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  have hpos : ∀ x : R.flow.SpaceTime, x ∈ R.flow.regularPart →
      (x.time : ℝ) < ((⟨t, z⟩ : R.flow.SpaceTime).time : ℝ) →
      0 < R.flow.regularPartHeatKernel ⟨t, z⟩ x :=
    fun x hx hxt => regularPartHeatKernel_pos_of_isHConcentrated hIo hIl hH hx hxt
  have hIoc : Ι (τ / 2) τ = Ioc (τ / 2) τ := uIoc_of_le (by linarith)
  -- the slice-wise limit
  have hlimσ : ∀ σ ∈ Ioc (τ / 2) τ, Tendsto (fun δ => elc1550TruncSlice R.flow
      (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, z⟩ σ) (𝓝[>] 0)
      (𝓝 (elc1550EntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ)) := by
    intro σ hσ
    refine elc1550C_truncSlice_tendsto R.flow _ _ σ hpos (fun h => ?_) (fun h => ?_)
      (fun h => hi1 σ ⟨hσ.1.le, hσ.2⟩ h)
    · exact (hm2 ⟨_, h.2⟩ (sub_le_self _ h.1.le) (by change a < (t : ℝ) - σ; linarith [hσ.2])
        (by change (t : ℝ) - σ < t; linarith [h.1])).1
    · exact (hm2 ⟨_, h.2⟩ (sub_le_self _ h.1.le) (by change a < (t : ℝ) - σ; linarith [hσ.2])
        (by change (t : ℝ) - σ < t; linarith [h.1])).2
  have hbd : ∀ δ : ℝ, ∀ σ ∈ Ioc (τ / 2) τ, |elc1550TruncSlice R.flow (Module.finrank ℝ E)
      (fun _ => 1) δ ⟨t, z⟩ σ| ≤ elc1550AbsEntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ :=
    fun δ σ hσ => elc1550C_truncSlice_abs_le R.flow _ δ _ σ (fun h => hi1 σ ⟨hσ.1.le, hσ.2⟩ h)
  -- the limit `σ ↦ ∫ h dν` is interval integrable
  have hGm : AEStronglyMeasurable (fun σ => elc1550EntSlice R.flow (Module.finrank ℝ E)
      ⟨t, z⟩ σ) (volume.restrict (Ioc (τ / 2) τ)) :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) hm1
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hlimσ))
  have hGi : IntervalIntegrable (fun σ => elc1550EntSlice R.flow (Module.finrank ℝ E)
      ⟨t, z⟩ σ) volume (τ / 2) τ := by
    have hi2' := hi2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hi2' ⊢
    refine Integrable.mono' hi2' hGm (Eventually.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs]
    exact elc1550C_entSlice_abs_le R.flow _ _ σ
  -- dominated convergence in `σ`
  have hT : Tendsto (fun δ => elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ
      ⟨t, z⟩ τ) (𝓝[>] 0)
      (𝓝 (∫ σ in τ / 2..τ, elc1550EntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ)) := by
    unfold elc1550TruncInt
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun σ => elc1550AbsEntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ) ?_ ?_ hi2 ?_
    · rw [hIoc]
      exact Eventually.of_forall fun δ => hm1 δ
    · refine Eventually.of_forall fun δ => Eventually.of_forall fun σ hσ => ?_
      rw [hIoc] at hσ
      rw [Real.norm_eq_abs]
      exact hbd δ σ hσ
    · refine Eventually.of_forall fun σ hσ => ?_
      rw [hIoc] at hσ
      exact hlimσ σ hσ
  -- identify the limit
  have hN : thm1550IntNash R.flow (Module.finrank ℝ E) ⟨t, z⟩ τ =
      ∫ σ in τ / 2..τ, (elc1550EntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ -
        (Module.finrank ℝ E : ℝ) / 2) := by
    unfold thm1550IntNash
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le (by linarith)] at hσ
    have h : 0 < σ ∧ (((⟨t, z⟩ : R.flow.SpaceTime)).time : ℝ) - σ ∈ R.times := by
      refine ⟨by linarith [hσ.1], ?_⟩
      exact (Set.ext_iff.1 hI0 _).2 (mem_Iic.2 (by change (t : ℝ) - σ ≤ 0; linarith [hσ.1]))
    simp only [limitPointedNash, elc1550EntSlice, dite_eq_left h]
  rw [hN, intervalIntegral.integral_sub hGi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  have he : (∫ σ in τ / 2..τ, elc1550EntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ) -
      (τ - τ / 2) * ((Module.finrank ℝ E : ℝ) / 2) + (Module.finrank ℝ E : ℝ) * τ / 4 =
      ∫ σ in τ / 2..τ, elc1550EntSlice R.flow (Module.finrank ℝ E) ⟨t, z⟩ σ := by ring
  rw [he]
  exact hT

end RicciFlow.Bamler.Structure
