/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLineConstancyChildren
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffNoLem1527

/-! # Theorem 15.50 (v) without Lemma 15.27's open children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof of (v), TeX lines 5398–5430.

`thm1550EntropyLineConstancy_of_children` (`Thm1550EntropyLineConstancyChildren.lean`) builds
`Lem1527Statement n 2` from the binders `hvol` (`Lem159bSmallSliceVolumeStatement`) and `hcut`
(`Lem1527CutoffSmoothingStatement`) only to feed the premise of
`Thm1560LimitCutoffStatement E n 2`, which that statement's proof never uses. This file
(add-only) gives the same conclusion over `Thm1560LimitCutoffStatement' E n 2`
(`Thm1560LimitCutoffNoLem1527.lean`), the cutoff statement without that premise, and the five
line children, with no `hvol` and no `hcut`; the proof is the original one with the
`Lem1527Statement` step removed. `thm1550EntropyLineConstancy_of_chartTransfer'` then feeds
`thm1560LimitCutoff'_of_chartTransfer`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.50 (v), constancy of the integrated entropy along `y∞_l`-lines, over
Lemma 15.27 on the limit without the `Lem1527Statement` premise** and the five line children.
The proof of `thm1550EntropyLineConstancy_of_children` with the `Lem1527Statement` step
removed. -/
theorem thm1550EntropyLineConstancy_of_children' {n Δ k : ℕ}
    (hLim : Thm1560LimitCutoffStatement'.{u} E n 2)
    (hInt : Thm1550LineTruncIntegrableStatement.{u} E k)
    (hDel : Thm1550LineTruncDeltaLimitStatement.{u} E k)
    (hRlim : Thm1550LineTruncCutoffLimitStatement.{u} E k)
    (hDer : Thm1550LineKernelDerivStatement.{u} E k)
    (hSlope : Thm1550LineTruncSlopeStatement.{u} E k) :
    Thm1550EntropyLineConstancyStatement.{u} E n Δ k := by
  intro _ hn _ _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker t hat ht0 l α β hαβ γ hreg hLip hlin τ hτ hτa
  have : NeZero n := ⟨by rw [← hn]; exact NeZero.ne _⟩
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hI' : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIn' : R.times.Nontrivial := by
    rw [hI0]; exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  have hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
    MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hH)
  obtain ⟨C₀, Rad, η, -, hcd⟩ :=
    hLim hn (canonicalSplittingRegularity_two_proved n) Y Z hlim φ R C hZ hI' hIn' hcompat'
  have hαm : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hβm : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have hder := hDer Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker t hat ht0 l α β hαβ γ hreg hLip hlin
  -- the `δ`-truncations agree
  have hδeq : ∀ δ : ℝ, 0 < δ →
      elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, γ α⟩ τ =
        elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, γ β⟩ τ := by
    intro δ hδ
    have hA := hRlim Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa (γ α)
      (hreg α hαm) δ hδ
    have hB := hRlim Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa (γ β)
      (hreg β hβm) δ hδ
    obtain ⟨x₀, hx₀, A, Tm, hbase, L, hL0, hsl⟩ := hSlope Y Z y hlim hy φ R C hZ a M hlt hS hI
      hIn hcompat D ξ hξ yinf hconv hgram hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd
      t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa δ hδ
    obtain ⟨rbar, Cv, hrbar, hCv, hvb⟩ := hcd.2.1 x₀ hx₀ A Tm (1 / 2) (by norm_num) hbase
    have hsub : Icc ((t : ℝ) - τ) ((t : ℝ) - τ / 2) ⊆ R.times := by
      intro u hu; rw [hI0]; exact mem_Iic.2 (by linarith [hu.2])
    have hbound : ∀ r ∈ Ioo (0 : ℝ) (rbar / 2),
        ‖elc1550TruncInt R.flow (Module.finrank ℝ E) (elc1550CutWeight R.flow (η r)) δ
              ⟨t, γ α⟩ τ -
            elc1550TruncInt R.flow (Module.finrank ℝ E) (elc1550CutWeight R.flow (η r)) δ
              ⟨t, γ β⟩ τ‖ ≤
          2 * L * Cv * (2 * r) ^ (1 / 2 : ℝ) := by
      intro r hr
      set q : ℝ≥0 := r.toNNReal
      have hq : (q : ℝ) = r := Real.coe_toNNReal r hr.1.le
      have hq0 : 0 < q := Real.toNNReal_pos.2 hr.1
      have h2q : ((2 * q : ℝ≥0) : ℝ) = 2 * r := by push_cast; rw [hq]
      have hsl' := hsl q hq0
      rw [hq] at hsl'
      have hv := (hvb (2 * q) (mul_pos two_pos hq0) (by rw [h2q]; linarith [hr.2])).1
      have hmain := elc1550_abs_sub_intervalIntegral_le (by linarith)
        (hInt Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
          htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa (γ α)
          (hreg α hαm) δ hδ r hr.1)
        (hInt Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
          htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa (γ β)
          (hreg β hβm) δ hδ r hr.1)
        (div_nonneg hL0 hr.1.le)
        (mul_nonneg hCv (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
        hsub hsl' hv
      rw [Real.norm_eq_abs]
      refine hmain.trans (le_of_eq ?_)
      have he : ((2 : ℕ) : ℝ) - 1 / 2 = 1 + 1 / 2 := by norm_num
      have hr0 : r ≠ 0 := hr.1.ne'
      rw [h2q, he, Real.rpow_add (by linarith [hr.1]), Real.rpow_one]
      field_simp
    have hzero : Tendsto (fun r : ℝ =>
        elc1550TruncInt R.flow (Module.finrank ℝ E) (elc1550CutWeight R.flow (η r)) δ
            ⟨t, γ α⟩ τ -
          elc1550TruncInt R.flow (Module.finrank ℝ E) (elc1550CutWeight R.flow (η r)) δ
            ⟨t, γ β⟩ τ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => 2 * L * Cv * (2 * r) ^ (1 / 2 : ℝ)) :=
        continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
          (continuous_const.mul continuous_id))
      have h0 := hc.tendsto 0
      rw [mul_zero, Real.zero_rpow (by norm_num), mul_zero] at h0
      refine squeeze_zero_norm' ?_ (h0.mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hrbar)] with r hr
      exact hbound r hr
    have := tendsto_nhds_unique (hA.sub hB) hzero
    linarith
  have hA0 := hDel Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker t hat ht0 τ hτ hτa (γ α) (hreg α hαm)
  have hB0 := hDel Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker t hat ht0 τ hτ hτa (γ β) (hreg β hβm)
  have hB1 : Tendsto (fun δ => elc1550TruncInt R.flow (Module.finrank ℝ E) (fun _ => 1) δ
      ⟨t, γ α⟩ τ) (𝓝[>] 0)
      (𝓝 (thm1550IntNash R.flow (Module.finrank ℝ E) ⟨t, γ β⟩ τ +
        (Module.finrank ℝ E : ℝ) * τ / 4)) := by
    refine hB0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hδeq δ hδ).symm
  have := tendsto_nhds_unique hA0 hB1
  linarith

/-- **Theorem 15.50 (v) over the row-ball chart transfer and the five line children**: the
cutoff child is `thm1560LimitCutoff'_of_chartTransfer`. -/
theorem thm1550EntropyLineConstancy_of_chartTransfer' {n Δ k : ℕ}
    (htr : Thm1560RowBallChartTransferStatement.{u} E)
    (hInt : Thm1550LineTruncIntegrableStatement.{u} E k)
    (hDel : Thm1550LineTruncDeltaLimitStatement.{u} E k)
    (hRlim : Thm1550LineTruncCutoffLimitStatement.{u} E k)
    (hDer : Thm1550LineKernelDerivStatement.{u} E k)
    (hSlope : Thm1550LineTruncSlopeStatement.{u} E k) :
    Thm1550EntropyLineConstancyStatement.{u} E n Δ k :=
  thm1550EntropyLineConstancy_of_children' (thm1560LimitCutoff'_of_chartTransfer htr) hInt hDel
    hRlim hDer hSlope

end RicciFlow.Bamler.Structure
