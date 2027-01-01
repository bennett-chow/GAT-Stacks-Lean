/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofA

/-! # Theorem 15.50 (v): the `r → 0` line child, over measurability

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430 ("the right-hand side goes to zero as `r → 0`"). This file proves
`Thm1550LineTruncCutoffLimitStatement` (`Thm1550EntropyLineConstancyChildren.lean`) over the
`σ`-measurability child `Thm1550LineTruncSliceMeasurableStatement`
(`Thm1550LineChildrenProofA.lean`) and one more named child,
`Thm1550LineSliceIntegrandMeasurableStatement` (measurability on a slice of the heat kernel
`K(z; ·)` and of the cutoff weights).

* `elc1550B_truncSlice_tendsto`: at a fixed lag `σ` with `𝔱(z) - σ < 0`, dominated
  convergence on the slice: the integrand is bounded (`elc1550A_integrand_abs_le`) and, for
  `y ∈ ℛ`, `η_r(y) = 1` once `2r ≤ Rad(y)` (`Rad > 0` on `ℛ_{<0}`); off `ℛ`, `K = 0` and the
  level cutoff vanishes, so both integrands are `0`.
* `thm1550LineTruncCutoffLimit_of_measurable`: dominated convergence in `σ` on `[τ/2, τ]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal Interval
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The slice-wise limit -/

/-- **At a fixed lag, the `η_r`-truncated slice integral tends to the untruncated one.** -/
theorem elc1550B_truncSlice_tendsto {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (η : ℝ → F.regularPart → ℝ) (Rad : F.SpaceTime → ℝ≥0∞)
    (hRad : ∀ x : F.regularPart, ((x : F.SpaceTime).time : ℝ) < 0 → 0 < Rad x)
    (hη1 : ∀ r : ℝ, 0 < r → ∀ x : F.regularPart, ((x : F.SpaceTime).time : ℝ) < 0 →
      ENNReal.ofReal (2 * r) ≤ Rad x → η r x = 1)
    (hw : ∀ r : ℝ, 0 < r → ∀ y, |elc1550CutWeight F (η r) y| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (z : F.SpaceTime) {τ Kmax : ℝ} (hτ : 0 < τ)
    (hK : ∀ y : F.SpaceTime, y ∈ F.regularPart → (z.time : ℝ) - τ ≤ y.time →
      (y.time : ℝ) ≤ (z.time : ℝ) - τ / 2 → F.regularPartHeatKernel z y ≤ Kmax)
    {σ : ℝ} (hσ : σ ∈ Icc (τ / 2) τ) (hneg : (z.time : ℝ) - σ < 0)
    (hmK : ∀ h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I,
      AEMeasurable (fun y => F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩)
        (F.kernel ⟨_, h.2⟩ z.time (sub_le_self _ h.1.le) z.point))
    (hmW : ∀ h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I, ∀ r : ℝ, 0 < r →
      AEMeasurable (fun y => elc1550CutWeight F (η r) ⟨⟨_, h.2⟩, y⟩)
        (F.kernel ⟨_, h.2⟩ z.time (sub_le_self _ h.1.le) z.point)) :
    Tendsto (fun r => elc1550TruncSlice F n (elc1550CutWeight F (η r)) δ z σ) (𝓝[>] 0)
      (𝓝 (elc1550TruncSlice F n (fun _ => 1) δ z σ)) := by
  unfold elc1550TruncSlice
  by_cases h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I
  swap
  · simp only [dite_eq_right h]
    exact tendsto_const_nhds
  simp only [dite_eq_left h]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => elc1550ABound n δ τ Kmax)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hKm := hmK h
    have hWm := hmW h r hr
    have hm := ((hKm.log.neg.sub_const ((n : ℝ) / 2 * Real.log (4 * Real.pi * σ))).mul
      (Real.smoothTransition.continuous.measurable.comp_aemeasurable
        (((hKm.const_mul ((4 * Real.pi * σ) ^ ((n : ℝ) / 2))).sub_const δ).div_const δ))).mul
      hWm
    exact (hm.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    refine elc1550A_integrand_abs_le hδ hτ hσ (hw r hr _) fun hpos => ?_
    have hmem : (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ F.regularPart ∧
        ((⟨⟨_, h.2⟩, y⟩ : F.SpaceTime).time : ℝ) < z.time := by
      by_contra hn
      rw [regularPartHeatKernel_of_not_mem hn] at hpos
      exact lt_irrefl _ hpos
    exact hK _ hmem.1 (by change (z.time : ℝ) - τ ≤ (z.time : ℝ) - σ; linarith [hσ.2])
      (by change (z.time : ℝ) - σ ≤ (z.time : ℝ) - τ / 2; linarith [hσ.1])
  · refine Eventually.of_forall fun y => ?_
    by_cases hy : (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ F.regularPart
    · have hR := hRad ⟨_, hy⟩ hneg
      obtain ⟨ε, -, hε0, hεR⟩ := ENNReal.lt_iff_exists_real_btwn.1 hR
      have hε : 0 < ε := ENNReal.ofReal_pos.1 hε0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with r hr
      have h1 : η r ⟨_, hy⟩ = 1 := hη1 r hr.1 ⟨_, hy⟩ hneg
        ((ENNReal.ofReal_le_ofReal (by linarith [hr.2])).trans hεR.le)
      simp only [elc1550CutWeight, dite_eq_left hy, h1]
    · have hK0 : F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩ = 0 :=
        regularPartHeatKernel_of_not_mem fun hh => hy hh.1
      have hz0 : elc1550LevelCut δ
          ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) = 0 := by
        rw [hK0, mul_zero, elc1550LevelCut]
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      simp only [hz0, mul_zero, zero_mul]
      exact tendsto_const_nhds

/-! ## The children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (measurability on a slice).** With the hypotheses of
`Thm1550LineTruncCutoffLimitStatement`, for a time `s ∈ (a, 𝔱(z))`: `y ↦ K(z; (s, y))` and
`y ↦ η_r(s, y)` (extended by `0` off `ℛ`) are a.e. measurable for `ν_{z;s}`.

*Why true.* `s` is an interior time of `Iic 0`, so the slice maps of the regular charts at `s`
are open embeddings (`isOpenEmbedding_slice_of_leftAccumulation`) and `ℛ_s` is open in the
slice. On a chart image `K(z; ·)` is the continuous kernel density
(`regularPartHeatKernel_toSpaceTime_eq`, `continuous_kernelDensity`) and `η_r` is smooth
(`Thm1560IsLimitCutoff` (b3)); so both are continuous on the open set `ℛ_s` and `0` on its
closed complement (`regularPartHeatKernel_of_not_mem`, `elc1550CutWeight`), hence Borel
measurable (the slices are Borel spaces). -/
def Thm1550LineSliceIntegrandMeasurableStatement (k : ℕ) : Prop :=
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
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∀ (s : R.times) (hs : s ≤ t), a < (s : ℝ) → (s : ℝ) < t →
        AEMeasurable (fun x => R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨s, x⟩)
            (R.flow.kernel s t hs z) ∧
          ∀ r : ℝ, 0 < r → AEMeasurable (fun x => elc1550CutWeight R.flow (η r) ⟨s, x⟩)
            (R.flow.kernel s t hs z)

/-! ## The proof -/

/-- **`Thm1550LineTruncCutoffLimitStatement` over the two measurability children.** -/
theorem thm1550LineTruncCutoffLimit_of_measurable {k : ℕ}
    (hMeas : Thm1550LineTruncSliceMeasurableStatement.{u} E k)
    (hMy : Thm1550LineSliceIntegrandMeasurableStatement.{u} E k) :
    Thm1550LineTruncCutoffLimitStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa z hz δ hδ
  obtain ⟨Kmax, hKmax⟩ := thm1560SlabKernelBound thm1560LimitGaussianUpper_closed Y Z hlim φ R C
    hZ ⟨⟨t, z⟩, hz⟩ ((t : ℝ) - τ) ((t : ℝ) - τ / 2) (by change (t : ℝ) - τ / 2 < t; linarith)
  have hw : ∀ r : ℝ, 0 < r → ∀ x, |elc1550CutWeight R.flow (η r) x| ≤ 1 := by
    intro r hr x
    unfold elc1550CutWeight
    split_ifs with hx
    · have h01 := (hcd.2.2 r hr).1 ⟨x, hx⟩
      rw [abs_le]
      exact ⟨by linarith [h01.1], h01.2⟩
    · simp
  have hK : ∀ x : R.flow.SpaceTime, x ∈ R.flow.regularPart →
      (((⟨t, z⟩ : R.flow.SpaceTime)).time : ℝ) - τ ≤ x.time →
      (x.time : ℝ) ≤ (((⟨t, z⟩ : R.flow.SpaceTime)).time : ℝ) - τ / 2 →
      R.flow.regularPartHeatKernel ⟨t, z⟩ x ≤ Kmax :=
    fun x hx h1 h2 => hKmax ⟨x, hx⟩ h1 h2
  have hIoc : Ι (τ / 2) τ = Ioc (τ / 2) τ := uIoc_of_le (by linarith)
  unfold elc1550TruncInt
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => elc1550ABound (Module.finrank ℝ E) δ τ Kmax) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hIoc]
    exact hMeas Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa z hz δ hδ r hr
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine Eventually.of_forall fun σ hσ => ?_
    rw [hIoc] at hσ
    rw [Real.norm_eq_abs]
    exact elc1550A_truncSlice_abs_le R.flow _ _ (hw r hr) hδ _ hτ hK ⟨hσ.1.le, hσ.2⟩
  · refine Eventually.of_forall fun σ hσ => ?_
    rw [hIoc] at hσ
    have hMy' := hMy Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 z hz
    refine elc1550B_truncSlice_tendsto R.flow _ η Rad hcd.1
      (fun r hr => (hcd.2.2 r hr).2.2.1) hw hδ _ hτ hK ⟨hσ.1.le, hσ.2⟩
      (by change (t : ℝ) - σ < 0; linarith [hσ.1]) (fun h => ?_) (fun h r hr => ?_)
    · exact (hMy' ⟨_, h.2⟩ (sub_le_self _ h.1.le) (by change a < (t : ℝ) - σ; linarith [hσ.2])
        (by change (t : ℝ) - σ < t; linarith [h.1])).1
    · exact (hMy' ⟨_, h.2⟩ (sub_le_self _ h.1.le) (by change a < (t : ℝ) - σ; linarith [hσ.2])
        (by change (t : ℝ) - σ < t; linarith [h.1])).2 r hr

end RicciFlow.Bamler.Structure
