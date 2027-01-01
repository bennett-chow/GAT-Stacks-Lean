/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineEntropyLeavesProof2
import RicciFlow.Bamler.Structure.Thm1550LineEntropyTailGeneric
import RicciFlow.Bamler.Structure.Thm1560VolumeBoundsClosed
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof

/-! # Theorem 15.50 (v): the superlevel tail of the entropy density

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430 ((eq_general_fs_bounds)), with `Lem_limit_HK_bound`(b). This file proves
`Thm1550LineEntropyTailStatement` (`Thm1550LineEntropyLeavesProof2.lean`), and so
`Thm1550LineEntropyMomentStatement` and `Thm1550LineEntropyIntegrableStatement`.

Fix `σ ∈ [τ/2, τ]`, `u = t - σ`, `ν = ν_{z;u}`, `l > 0`, `ρ = (l + 1) max 1 τ` and the base time
`b = t - ρ² < u`. Split `{h > l} ∩ ℛ_u`:
* **near**: points `x` with `d_{W₁}(ν_{z;b}, ν_{x;b}) < ρ`. These lie in `P*(z; ρ, ρ², ρ²)`, whose
  slice volume is `≤ V ρⁿ` with `V` independent of the scale (the proof of `Lem_limit_HK_bound`(b),
  `thm1560RowPStarVolumeLimit`), and there `K < e^{-l} (4πσ)^{-n/2}`, so
  `ν(near) ≤ e^{-l} (2πτ)^{-n/2} V ρⁿ` (`elc1550ET_kernel_le_mul_sliceVolume`);
* **far**: `ν(far) ≤ H_n σ / ρ²` (`elc1550ET_far_le`).
Since `e^{-l} (l + 1)^{n+2} ≤ e (n + 2)!`, both are `O((l + 1)^{-2})`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence MeasureTheory.ProbabilityMeasure
open RicciFlow.Bamler.Volume
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- `e^{-l} (l + 1)^N ≤ e (N + 2)! / (l + 1)²` for `l ≥ 0`. -/
theorem elc1550ET_exp_poly (N : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    Real.exp (-l) * (l + 1) ^ N ≤ Real.exp 1 * ((N + 2).factorial : ℝ) / (l + 1) ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (l + 1) (by linarith) (N + 2)
  have hf : (0 : ℝ) < ((N + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity)]
  have he : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-l) * (l + 1) ^ N * (l + 1) ^ 2 = Real.exp (-l) * (l + 1) ^ (N + 2) := by ring
    _ ≤ Real.exp (-l) * (Real.exp l * Real.exp 1 * ((N + 2).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp 1 * ((N + 2).factorial : ℝ) := by rw [← mul_assoc, ← mul_assoc, he, one_mul]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 15.9(b) at every scale with a scale-free constant**: the proof of
`thm1560LimitPStarVolume_of_children` with `thm1560RowPStarVolumeLimit` and
`limitRowRegularStar`, for every center `q` and radius `r > 0`. -/
theorem elc1550ET_pstar_volume [NeZero (Module.finrank ℝ E)] (Y : ℝ)
    (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (q : R.flow.SpaceTime) (r : ℝ≥0) (hr : 0 < r)
    (hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times) (t : ℝ) :
    (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
        (((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
          R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) ≤
      ENNReal.ofReal (transportSliceVolumeConstant (Module.finrank ℝ E) ((2 : ℝ≥0) : ℝ)
        ((2 : ℝ≥0) : ℝ) ((2 : ℝ≥0) : ℝ) 1 * (r : ℝ) ^ (Module.finrank ℝ E)) := by
  obtain ⟨a, ha, -⟩ := exists_limitRowPointConverges hZ q
  refine thm1560RowPStarVolumeLimit (limitRowRegularStar E) Y Z hlim φ R C hZ hI hIn hcompat
    q a ha r hr hb t _ ?_
  have h1 := (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hZ.1.tendsto_atTop
  have h2 : ∀ᶠ k in atTop, (q.time : ℝ) - 1 < (a k).time :=
    ha.tendsto_time.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h2, h1.eventually (eventually_lt_atBot
    ((q.time : ℝ) - 1 - 3 * (r : ℝ) ^ 2))] with k hk hk'
  intro ht hbk
  have hk'' : (Z (φ k)).shiftStart < (q.time : ℝ) - 1 - 3 * (r : ℝ) ^ 2 := hk'
  refine LimitRow.sliceVolume_slabFlow_parabolicNeighborhood_le (Z (φ k)) 2 2 2 r hr one_pos
    ⟨(a k).time, (a k).point.val⟩ ?_ hbk ⟨t, ht⟩
  change (Z (φ k)).shiftStart ≤ ((a k).time : ℝ) - (((2 : ℝ≥0) : ℝ) + 1) * (r : ℝ) ^ 2
  norm_num
  linarith

/-- **`Thm1550LineEntropyTailStatement`** (Bamler III, (eq_general_fs_bounds)). -/
theorem thm1550LineEntropyTail {k : ℕ} : Thm1550LineEntropyTailStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 τ hτ hτa z hz
  classical
  set N := Module.finrank ℝ E with hN
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hInt : R.times.Nontrivial := by
    rw [hI0]
    exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have hcp := thm1560_compat hZ
  have hH : R.flow.IsHConcentrated (bamlerHn N) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  set V : ℝ := transportSliceVolumeConstant N ((2 : ℝ≥0) : ℝ) ((2 : ℝ≥0) : ℝ)
    ((2 : ℝ≥0) : ℝ) 1 with hV
  have hV0 : 0 ≤ V :=
    (zero_lt_one.trans (one_lt_transportSliceVolumeConstant N _ _ _ one_pos)).le
  set bb : ℝ := max 1 τ with hbb
  have hbb1 : 1 ≤ bb := le_max_left _ _
  have hbbτ : τ ≤ bb := le_max_right _ _
  set B0 : ℝ := Real.exp (-((N : ℝ) / 2 * Real.log (2 * Real.pi * τ))) with hB0
  have hW0 : 0 ≤ B0 * V * bb ^ N :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hV0) (by positivity)
  set Ct : ℝ := (bamlerHn N : ℝ) * τ +
    B0 * V * bb ^ N * (Real.exp 1 * ((N + 2).factorial : ℝ)) with hCt
  have hCt0 : 0 ≤ Ct :=
    add_nonneg (mul_nonneg (NNReal.coe_nonneg _) hτ.le) (mul_nonneg hW0 (by positivity))
  refine ⟨Ct, hCt0, fun σ hσ h l hl => ?_⟩
  have hσ0 : 0 < σ := h.1
  set uu : ℝ := (t : ℝ) - σ with huu
  have hu : uu ∈ R.times := h.2
  have hut : uu < (t : ℝ) := by linarith
  set ρ : ℝ≥0 := ⟨(l + 1) * bb, by positivity⟩ with hρdef
  have hρr : (ρ : ℝ) = (l + 1) * bb := rfl
  have hρ : 0 < ρ := by
    change (0 : ℝ) < (l + 1) * bb
    positivity
  have hρl : l + 1 ≤ (ρ : ℝ) := by
    rw [hρr]
    nlinarith
  have hρσ : σ < (ρ : ℝ) ^ 2 := by
    rw [hρr]
    have h1 : bb < (l + 1) * bb := by nlinarith
    have h2 : σ ≤ bb := hσ.2.trans hbbτ
    nlinarith
  have hb : ((⟨t, z⟩ : R.flow.SpaceTime).time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ R.times := by
    have h0 : (0 : ℝ) ≤ ((ρ ^ 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hmem : (t : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ Iic (0 : ℝ) := mem_Iic.2 (by linarith)
    exact (Set.ext_iff.mp hI0 _).2 hmem
  set bI : R.times := ⟨_, hb⟩ with hbI
  have hbu : bI < (⟨uu, hu⟩ : R.times) := by
    change (t : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) < uu
    rw [NNReal.coe_pow]
    linarith
  have hst : (⟨uu, hu⟩ : R.times) ≤ t := by
    change uu ≤ (t : ℝ)
    linarith
  set Kc : ℝ := Real.exp (-l - (N : ℝ) / 2 * Real.log (4 * Real.pi * σ)) with hKc
  set μ := R.flow.kernelProbability bI t (hbu.le.trans hst) z with hμ
  set Vs : Set R.flow.SpaceTime := {w | ∃ hw : bI < w.time,
    wassersteinOnePrimal μ (R.flow.kernelProbability bI w.time hw.le w.point) < (ρ : ℝ≥0∞)}
    with hVs
  have hVo : IsOpen Vs := elc1550ET_isOpen_wassersteinLt R.flow bI μ ρ
  set 𝓢 := thm1560Spacetime R.flow hIo hInt hcp with h𝓢
  set S : Set R.flow.regularPart := {w | ((w : R.flow.SpaceTime).time : ℝ) = uu ∧
    R.flow.regularPartHeatKernel ⟨t, z⟩ (w : R.flow.SpaceTime) < Kc ∧
    (w : R.flow.SpaceTime) ∈ Vs} with hSdef
  have hSo : IsOpen (((↑) : 𝓢.slice uu → R.flow.regularPart) ⁻¹' S) := by
    have hKcont : Continuous fun w : 𝓢.slice uu => R.flow.regularPartHeatKernel ⟨t, z⟩
        ((w.val : R.flow.regularPart) : R.flow.SpaceTime) := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = uu := w.2
      refine ContinuousAt.comp (g := fun x : R.flow.SpaceTime =>
        R.flow.regularPartHeatKernel ⟨t, z⟩ x)
        (thm1560_continuousAt_kernel_regular hIo hIl _ w.val (by rw [hwt]; exact hut)) ?_
      exact (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    have heq : ((↑) : 𝓢.slice uu → R.flow.regularPart) ⁻¹' S =
        {w | R.flow.regularPartHeatKernel ⟨t, z⟩
          ((w.val : R.flow.regularPart) : R.flow.SpaceTime) < Kc} ∩
          (fun w : 𝓢.slice uu => ((w.val : R.flow.regularPart) : R.flow.SpaceTime)) ⁻¹' Vs := by
      ext w
      have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = uu := w.2
      simp only [hSdef, mem_preimage, mem_ofPred_eq, mem_inter_iff, hwt, true_and]
    rw [heq]
    exact (isOpen_lt hKcont continuous_const).inter
      (hVo.preimage (continuous_subtype_val.comp continuous_subtype_val))
  have hnear := elc1550ET_kernel_le_mul_sliceVolume hIo hIl hInt hcp
    (⟨t, z⟩ : R.flow.SpaceTime) hu hut S hSo (Kmax := Kc) (fun w hw => hw.2.1.le)
  have hSP : S ⊆ ((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
      R.flow.parabolicNeighborhood ⟨t, z⟩ ρ (ρ ^ 2) (ρ ^ 2) hb := by
    rintro w ⟨hwt, -, hw, hW⟩
    refine ⟨hw.le, ?_, hW⟩
    change (((w : R.flow.SpaceTime).time : ℝ)) ≤ (t : ℝ) + ((ρ ^ 2 : ℝ≥0) : ℝ)
    rw [hwt]
    have : (0 : ℝ) ≤ ((ρ ^ 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    linarith
  have hvol := (RicciFlow.Geometry.RicciFlowSpacetime.sliceVolume_mono (𝓢 := 𝓢) hSP).trans
    (elc1550ET_pstar_volume Y Z hlim φ R C hZ hIo hInt hcp ⟨t, z⟩ ρ hρ hb uu)
  have hfar := elc1550ET_far_le R.flow hH bI ⟨uu, hu⟩ t hbu.le hst z hρ
  have hcover : {x | l < -Real.log (R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩) -
        (N : ℝ) / 2 * Real.log (4 * Real.pi * σ)} ∩ regularSlice R.flow ⟨_, h.2⟩ ⊆
      {y | ∃ hy : (⟨⟨uu, hu⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
        (⟨_, hy⟩ : R.flow.regularPart) ∈ S} ∪
      {x | ¬ wassersteinOnePrimal (R.flow.kernelProbability bI t (hbu.le.trans hst) z)
        (R.flow.kernelProbability bI ⟨uu, hu⟩ hbu.le x) < (ρ : ℝ≥0∞)} := by
    rintro x ⟨hxl, hxr⟩
    have hKpos : 0 < R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩ :=
      regularPartHeatKernel_pos_of_isHConcentrated hIo hIl hH hxr hut
    have hKlt : R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩ < Kc := by
      refine (Real.log_lt_iff_lt_exp hKpos).1 ?_
      have hxl' : l < -Real.log (R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩) -
          (N : ℝ) / 2 * Real.log (4 * Real.pi * σ) := hxl
      linarith
    by_cases hw : wassersteinOnePrimal μ (R.flow.kernelProbability bI ⟨uu, hu⟩ hbu.le x) <
        (ρ : ℝ≥0∞)
    · exact Or.inl ⟨hxr, rfl, hKlt, hbu, hw⟩
    · exact Or.inr hw
  -- the real inequality
  have hl1 : 0 < l + 1 := by linarith
  have hH0 : (0 : ℝ) ≤ bamlerHn N := NNReal.coe_nonneg _
  have htu : (t : ℝ) - uu = σ := by rw [huu]; ring
  have hfar' : (bamlerHn N : ℝ) * ((t : ℝ) - uu) / (ρ : ℝ) ^ 2 ≤
      (bamlerHn N : ℝ) * τ * (1 / (l + 1) ^ 2) := by
    rw [htu, div_le_iff₀ (by positivity)]
    have hsq : (l + 1) ^ 2 ≤ (ρ : ℝ) ^ 2 := pow_le_pow_left₀ hl1.le hρl 2
    have h1 : 1 ≤ (1 / (l + 1) ^ 2) * (ρ : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact hsq
    calc (bamlerHn N : ℝ) * σ ≤ (bamlerHn N : ℝ) * τ * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hσ.2 hH0
      _ ≤ (bamlerHn N : ℝ) * τ * ((1 / (l + 1) ^ 2) * (ρ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hKcB : Kc ≤ Real.exp (-l) * B0 := by
    rw [hKc, hB0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hlog : Real.log (2 * Real.pi * τ) ≤ Real.log (4 * Real.pi * σ) :=
      Real.log_le_log (by positivity) (by nlinarith [hσ.1, Real.pi_pos])
    have hN0 : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog hN0]
  have hnear' : Kc * (V * (ρ : ℝ) ^ N) ≤
      B0 * V * bb ^ N * (Real.exp 1 * ((N + 2).factorial : ℝ) / (l + 1) ^ 2) := by
    calc Kc * (V * (ρ : ℝ) ^ N) ≤ (Real.exp (-l) * B0) * (V * (ρ : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_right hKcB (mul_nonneg hV0 (by positivity))
      _ = B0 * V * bb ^ N * (Real.exp (-l) * (l + 1) ^ N) := by rw [hρr, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (elc1550ET_exp_poly N hl.le) hW0
  have hpow : (l + 1) ^ (-2 : ℝ) = 1 / (l + 1) ^ 2 := by
    rw [Real.rpow_neg hl1.le, Real.rpow_two, one_div]
  have hreal : Kc * (V * (ρ : ℝ) ^ N) + (bamlerHn N : ℝ) * ((t : ℝ) - uu) / (ρ : ℝ) ^ 2 ≤
      Ct * (l + 1) ^ (-2 : ℝ) := by
    have e1 : B0 * V * bb ^ N * (Real.exp 1 * ((N + 2).factorial : ℝ) / (l + 1) ^ 2) =
        B0 * V * bb ^ N * (Real.exp 1 * ((N + 2).factorial : ℝ)) * (1 / (l + 1) ^ 2) := by ring
    rw [hpow, hCt]
    nlinarith [hnear', hfar', e1]
  calc _ ≤ _ := measure_mono hcover
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal Kc * ENNReal.ofReal (V * (ρ : ℝ) ^ N) +
          ENNReal.ofReal ((bamlerHn N : ℝ) * ((t : ℝ) - uu) / (ρ : ℝ) ^ 2) :=
        add_le_add (hnear.trans (mul_le_mul' le_rfl hvol)) hfar
    _ = ENNReal.ofReal (Kc * (V * (ρ : ℝ) ^ N) +
          (bamlerHn N : ℝ) * ((t : ℝ) - uu) / (ρ : ℝ) ^ 2) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (mul_nonneg hV0 (by positivity)))
            (div_nonneg (mul_nonneg hH0 (by linarith)) (by positivity))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end RicciFlow.Bamler.Structure
