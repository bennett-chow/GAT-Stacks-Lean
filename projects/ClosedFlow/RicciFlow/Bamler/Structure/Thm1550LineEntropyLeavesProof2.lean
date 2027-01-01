/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineEntropyLeavesProof1

/-! # Theorem 15.50 (v): the entropy moment over a superlevel tail bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430 (the bound `∫∫ |f e^{-f}| ≤ C` of (eq_general_fs_bounds)). This file proves
`Thm1550LineEntropyMomentStatement` (`Thm1550LineEntropyIntegrableProof.lean`) over one named
child, `Thm1550LineEntropyTailStatement`: the superlevel sets of
`h = -log K(z; ·) - (n/2) log(4πσ)` on `ℛ_{t-σ}` have `ν_{z;t-σ}`-mass at most
`C (λ + 1)^{-2}`, uniformly for `σ ∈ [τ/2, τ]`.

The reduction is the layer-cake formula (`lintegral_eq_lintegral_meas_lt`) for `h⁺`, and the
integrability of `(λ + 1)^{-2}` on `(0, ∞)` (`integrableOn_add_rpow_Ioi_of_lt`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Layer cake with a quadratic tail**: if `μ {f > λ} ≤ C (λ + 1)^{-2}` for `λ > 0`, then
`∫⁻ f⁺ dμ ≤ ∫_0^∞ C (λ + 1)^{-2} dλ`. -/
theorem elc1550EL_lintegral_le_of_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Measurable f) {Ct : ℝ} (hCt0 : 0 ≤ Ct)
    (hT : ∀ l : ℝ, 0 < l → μ {x | l < f x} ≤ ENNReal.ofReal (Ct * (l + 1) ^ (-2 : ℝ))) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal (∫ l in Ioi (0 : ℝ), Ct * (l + 1) ^ (-2 : ℝ)) := by
  have hint : IntegrableOn (fun l : ℝ => Ct * (l + 1) ^ (-2 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)).const_mul Ct
  have hofr : (fun x => ENNReal.ofReal (f x)) = fun x => ENNReal.ofReal (max (f x) 0) := by
    funext x
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ := by rw [hofr]
    _ = ∫⁻ l in Ioi 0, μ {x | l < max (f x) 0} :=
        lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun _ => le_max_right _ _)
          (hf.max measurable_const).aemeasurable
    _ ≤ ∫⁻ l in Ioi 0, ENNReal.ofReal (Ct * (l + 1) ^ (-2 : ℝ)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
        have hl0 : 0 < l := hl
        have hset : {x | l < max (f x) 0} = {x | l < f x} := by
          ext x
          simp only [mem_ofPred_eq, lt_max_iff]
          exact or_iff_left (not_lt.2 hl0.le)
        rw [hset]
        exact hT l hl0
    _ = ENNReal.ofReal (∫ l in Ioi (0 : ℝ), Ct * (l + 1) ^ (-2 : ℝ)) := by
        refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun l hl => ?_)
        have hl0 : 0 < l := hl
        exact mul_nonneg hCt0 (Real.rpow_nonneg (by linarith) _)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (superlevel tail of the entropy density).** With the hypotheses of
`Thm1550LineEntropyIntegrableStatement`: there is `C ≥ 0` with
`ν_{z;t-σ}({h > λ} ∩ ℛ_{t-σ}) ≤ C (λ + 1)^{-2}` for every `σ ∈ [τ/2, τ]` and `λ > 0`, where
`h = -log K(z; ·) - (n/2) log(4πσ)`.

*Why true* (Bamler III, (eq_general_fs_bounds) and `Lem_limit_HK_bound`). Write
`d(x) = d_{W₁}(ν_{z;t-σ}, δ_x)` and `r = λ + 1`. On `{h > λ}`,
`K(z; x) < (4πσ)^{-n/2} e^{-λ}`. Split at `d ≤ r`:
* `ν({d > r}) ≤ Var(ν_{z;t-σ}) / r² ≤ H_n σ / r²` (Chebyshev; `d(x) ≤ ∫ d(x, y) dν(y)`, and
  `H_n`-concentration of the limit flow);
* `ν({d ≤ r} ∩ {h > λ} ∩ ℛ) ≤ (4πσ)^{-n/2} e^{-λ} |{d ≤ r} ∩ ℛ_{t-σ}|` (`dν = K dg` on `ℛ`,
  as in `Thm1550LineSliceMassVolumeProof.lean`), and `{d ≤ r} ∩ ℛ_{t-σ}` lies in a
  `P*`-neighbourhood of `z` of size `O(r)`, whose slice volume is `O(r^N)` uniformly for
  `σ ∈ [τ/2, τ]` (`P*`-cell volume bound `thm1560PStarCellSliceVolume_closed` and a covering
  by unit cells).
Both terms are `O((λ + 1)^{-2})`. -/
def Thm1550LineEntropyTailStatement (k : ℕ) : Prop :=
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
        ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ σ ∈ Icc (τ / 2) τ, ∀ h : 0 < σ ∧ (t : ℝ) - σ ∈ R.times,
          ∀ l : ℝ, 0 < l →
            R.flow.kernel ⟨_, h.2⟩ t (sub_le_self _ h.1.le) z
                ({x | l < -Real.log (R.flow.regularPartHeatKernel ⟨t, z⟩ ⟨⟨_, h.2⟩, x⟩) -
                    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * σ)} ∩
                  regularSlice R.flow ⟨_, h.2⟩) ≤
              ENNReal.ofReal (Ct * (l + 1) ^ (-2 : ℝ))

/-- **`Thm1550LineEntropyMomentStatement` over the superlevel tail child.** -/
theorem thm1550LineEntropyMoment_of_tail {k : ℕ}
    (hT : Thm1550LineEntropyTailStatement.{u} E k) :
    Thm1550LineEntropyMomentStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 τ hτ hτa z hz
  obtain ⟨Ct, hCt0, hCt⟩ := hT Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf
    hconv hgram hhess htime htie hker t hat ht0 τ hτ hτa z hz
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  refine ⟨∫ l in Ioi (0 : ℝ), Ct * (l + 1) ^ (-2 : ℝ), fun σ hσ h => ?_⟩
  have hsT : (t : ℝ) - σ < t := by linarith [h.1]
  have hKm := elc1550F_measurable_regularPartHeatKernel hIo hIl ⟨t, z⟩ ⟨_, h.2⟩ hsT
  have hSm : MeasurableSet (regularSlice R.flow ⟨_, h.2⟩) :=
    (isOpen_regularSlice hIo hIl _).measurableSet
  exact elc1550EL_lintegral_le_of_tail _ (hKm.log.neg.sub measurable_const) hCt0
    fun l hl => by
      rw [Measure.restrict_apply' hSm]
      exact hCt σ hσ h l hl

/-- **`Thm1550LineEntropyIntegrableStatement` over the superlevel tail child alone.** -/
theorem thm1550LineEntropyIntegrable_of_tail {k : ℕ}
    (hT : Thm1550LineEntropyTailStatement.{u} E k) :
    Thm1550LineEntropyIntegrableStatement.{u} E k :=
  thm1550LineEntropyIntegrable_of_moment (thm1550LineEntropyMoment_of_tail hT)

end RicciFlow.Bamler.Structure
