/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineTruncSlopeDerivChildren

/-! # Theorem 15.50 (v): the slice-slope derivative bound, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. This file proves `Thm1550LineTruncSlopeDerivStatement`
(`Thm1550LineChildrenProofE.lean`) over the three children of
`Thm1550LineTruncSlopeDerivChildren.lean`: the kernel window (1), the derivative bound from
Green's identity (2) and the mass-volume comparison (3). The glue is the pointwise bound
`|log m| ψ_δ(m) ≤ |log δ| + |log ((4πτ)^{n/2} Kmax)|` on `{m > δ}` (and `ψ_δ(m) = 0` on
`{m ≤ δ}`), and the inclusion of `{0 < η_r < 1, m > δ}_{t-σ}` in
`{0 < Rad ≤ 2r} ∩ P*(x₀; A, -Tm) ∩ ℛ_{<0}` ((b1), (b2) and child (1)), with
`L = |C₀| (|log δ| + |log ((4πτ)^{n/2} Kmax)|) Kmax`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The level-cut entropy weight is bounded on a window**: for `δ > 0`, `0 ≤ m ≤ Mx`,
`|log m| ψ_δ(m) ≤ |log δ| + |log Mx|`, and the left side is `0` unless `δ < m`. -/
theorem thm1550_abs_log_mul_levelCut_le {δ m Mx : ℝ} (hδ : 0 < δ) (hm : m ≤ Mx) :
    |Real.log m| * elc1550LevelCut δ m ≤ |Real.log δ| + |Real.log Mx| := by
  have hψ0 : 0 ≤ elc1550LevelCut δ m := Real.smoothTransition.nonneg _
  have hψ1 : elc1550LevelCut δ m ≤ 1 := Real.smoothTransition.le_one _
  by_cases hδm : δ < m
  · have hm0 : 0 < m := hδ.trans hδm
    have hlog : |Real.log m| ≤ |Real.log δ| + |Real.log Mx| := by
      rw [abs_le]
      constructor
      · have := Real.log_le_log hδ hδm.le
        linarith [neg_abs_le (Real.log δ), abs_nonneg (Real.log Mx)]
      · have := Real.log_le_log hm0 hm
        linarith [le_abs_self (Real.log Mx), abs_nonneg (Real.log δ)]
    calc |Real.log m| * elc1550LevelCut δ m ≤ |Real.log m| * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact hlog
  · have hz : elc1550LevelCut δ m = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [not_lt.1 hδm]) hδ.le)
    rw [hz, mul_zero]
    positivity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550LineTruncSlopeDerivStatement` over its three children.** -/
theorem thm1550LineTruncSlopeDeriv_of_children {k : ℕ}
    (hW : Thm1550LineSliceKernelWindowStatement.{u} E k)
    (hD : Thm1550LineSliceDerivBoundStatement.{u} E k)
    (hM : Thm1550LineSliceMassVolumeStatement.{u} E k) :
    Thm1550LineTruncSlopeDerivStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ
  obtain ⟨x₀, hx₀, A, Tm, hbase, Kmax, hWin⟩ := hW Y Z y hlim hy φ R C hZ a M hlt hS hI hIn
    hcompat D ξ hξ yinf hconv hgram hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat
    ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa δ hδ
  have hDer := hD Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
    htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ
    hτ hτa δ hδ
  have hMass := hM Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin
    hder τ hτ hτa δ hδ
  set n : ℝ := (Module.finrank ℝ E : ℝ) / 2 with hn
  set K' : ℝ := max Kmax 0 with hK'
  set Mx : ℝ := (4 * Real.pi * τ) ^ n * K' with hMx
  set Cδ : ℝ := |Real.log δ| + |Real.log Mx| with hCδ
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hCδ0 : 0 ≤ Cδ := by positivity
  refine ⟨x₀, hx₀, A, Tm, hbase, |C₀| * Cδ * K', by positivity, fun r hr σ hσ => ?_⟩
  obtain ⟨hcont, hder'⟩ := hDer r hr σ hσ
  refine ⟨hcont, fun s hs => ?_⟩
  obtain ⟨d, hd, hb⟩ := hder' s hs
  refine ⟨d, hd, ?_⟩
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hσ0 : 0 < σ := lt_of_lt_of_le (half_pos hτ) hσ.1
  have hu : (t : ℝ) - σ ∈ R.times := (Set.ext_iff.1 hI0 _).2 (mem_Iic.2 (by linarith))
  have hut : (t : ℝ) - σ ≤ t := by linarith
  have hsI : s ∈ Icc α β := Ioo_subset_Icc_self hs
  have hlo : (t : ℝ) - τ ≤ (t : ℝ) - σ := by linarith [hσ.2]
  have hhi : (t : ℝ) - σ ≤ (t : ℝ) - τ / 2 := by linarith [hσ.1]
  have hgap : (t : ℝ) - ((t : ℝ) - σ) = σ := by ring
  have hKy : ∀ y : R.flow.Slice ⟨_, hu⟩,
      (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ ≤ K' := fun y hy =>
    ((hWin s hsI ⟨_, hy⟩ hlo hhi).1).trans (le_max_left _ _)
  have hcσ : (4 * Real.pi * σ) ^ n ≤ (4 * Real.pi * τ) ^ n :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos, hσ.2]) (by positivity)
  -- the pointwise bound on the slope density
  have hdens : ∀ y : R.flow.Slice ⟨_, hu⟩,
      ENNReal.ofReal (thm1550LineSlopeDensity R.flow (Module.finrank ℝ E) (η (r : ℝ)) δ σ
        ⟨t, γ s⟩ ⟨_, hu⟩ y) ≤
      {y : R.flow.Slice ⟨_, hu⟩ | ∃ hy : (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
          0 < η (r : ℝ) ⟨_, hy⟩ ∧ η (r : ℝ) ⟨_, hy⟩ < 1 ∧
          δ < (4 * Real.pi * σ) ^ n *
            R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩}.indicator
        (fun _ => ENNReal.ofReal Cδ) y := by
    intro y
    unfold thm1550LineSlopeDensity
    split_ifs with hy hη
    · by_cases hm : δ < (4 * Real.pi * σ) ^ n *
          R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩
      · rw [Set.indicator_of_mem]
        swap
        · exact ⟨hy, hη.1, hη.2, hm⟩
        refine ENNReal.ofReal_le_ofReal (thm1550_abs_log_mul_levelCut_le hδ ?_)
        calc (4 * Real.pi * σ) ^ n * R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩
            ≤ (4 * Real.pi * σ) ^ n * K' :=
              mul_le_mul_of_nonneg_left (hKy y hy) (by positivity)
          _ ≤ Mx := mul_le_mul_of_nonneg_right hcσ hK'0
      · have hz : elc1550LevelCut δ ((4 * Real.pi * σ) ^ n *
            R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (by linarith [not_lt.1 hm]) hδ.le)
        rw [hz, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
    · rw [ENNReal.ofReal_zero]; exact zero_le
    · rw [ENNReal.ofReal_zero]; exact zero_le
  -- the transition region lies in the set of Lemma 15.27(a)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨-, hb1, hb2, -⟩ := hcd.2.2 (r : ℝ) hr'
  have h2r : ENNReal.ofReal (2 * (r : ℝ)) = ((2 * r : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  have hsub : {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) = (t : ℝ) - σ ∧
        0 < η (r : ℝ) x ∧ η (r : ℝ) x < 1 ∧
        δ < (4 * Real.pi * σ) ^ n * R.flow.regularPartHeatKernel ⟨t, γ s⟩ x} ⊆
      {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧
        0 < Rad x ∧ Rad x ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) ∧
        (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} := by
    rintro x ⟨hxt, hη0, hη1, hm⟩
    obtain ⟨htx, hrad⟩ := hb1 x hη0
    refine ⟨htx, lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr') hrad, ?_, ?_⟩
    · by_contra hc
      have h1 := hb2 x htx (by rw [h2r]; exact (not_le.1 hc).le)
      linarith
    · refine (hWin s hsI x (by rw [hxt]; exact hlo) (by rw [hxt]; exact hhi)).2 ?_
      rw [hxt, hgap]
      exact hm
  have hmass := (hMass r hr σ hσ hu hut s hsI K' hKy).trans
    (mul_le_mul_right (RicciFlow.Geometry.RicciFlowSpacetime.sliceVolume_mono hsub) _)
  have key := ((lintegral_mono hdens).trans (lintegral_indicator_const_le _ _)).trans
    (mul_le_mul_right hmass _)
  refine (hb hu hut).trans ((mul_le_mul_right key _).trans (le_of_eq ?_))
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |C₀| / r),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |C₀| / r * Cδ)]
  congr 2
  ring

end RicciFlow.Bamler.Structure
