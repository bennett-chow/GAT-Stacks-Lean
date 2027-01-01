/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210BoundsLimitGlue
import RicciFlow.Bamler.Structure.Box210Bounds
import RicciFlow.Bamler.Structure.Box210Tight

/-! # Passage of the bounds to the limit (`Box210BoundsLimitStatement`), over one volume child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5285–5291, through Bamler II, Theorem 9.21.

`box210BoundsLimit_of_children` proves `Box210BoundsLimitStatement` (`Box210Bounds.lean`) over
`Box210ChartVolumeLowerStatement` (`Box210BoundsLimitPiece.lean`), which follows from
`Box210ChartVolumeStatement` (`box210BoundsLimit_of_chartVolume`).

Proof. Compacts `G_j ⊆ R_s ∩ R*_s` with `ν(G_jᶜ) ≤ 1/(j+1)` (`box210IntrinsicTight`), and their
accumulations `H_j`, exhaust `ν`. On each `H_j` the Fatou direction (`setLIntegral_le_of_rows`)
gives `∫_{H_j} ψ(f) dν ≤ β` whenever the rows have `∫ ψ(f_k) dν_k ≤ β` eventually; by monotone
continuity `∫ ψ(f) dν ≤ β`. With `ψ(x) = max(-B - x, 0)` and `β = 0` (the rows' a.e. floor) this
is the floor `f ≥ -B` a.e.; with `ψ(x) = e^{x/2}` and `β = B` it is the integral bound. `f` is
continuous on `⋃ H_j` (`continuousAt_nashIntegrand_of_smooth`), hence `ν`-a.e. strongly
measurable, which gives the integrability.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- A lintegral bound on every member of a monotone measurable exhaustion of `ν` (up to a null
set) is a bound on the whole lintegral. -/
theorem lintegral_le_of_monotone_exhaustion {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (φ : X → ℝ≥0∞) (H : ℕ → Set X) (hm : ∀ j, MeasurableSet (H j)) (hmono : Monotone H)
    (hnull : ν (⋃ j, H j)ᶜ = 0) {β : ℝ≥0∞} (hb : ∀ j, ∫⁻ y in H j, φ y ∂ν ≤ β) :
    ∫⁻ y, φ y ∂ν ≤ β := by
  have hU : ν.restrict (⋃ j, H j) = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hnull)
  rw [← hU, ← withDensity_apply _ (MeasurableSet.iUnion hm), hmono.measure_iUnion]
  exact iSup_le fun j => by rw [withDensity_apply _ (hm j)]; exact hb j

/-- **`Box210BoundsLimitStatement` over the one-sided chart volume child.** -/
theorem box210BoundsLimit_of_children (hVol : Box210ChartVolumeLowerStatement.{0, 0}) :
    Box210BoundsLimitStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn t' x' hconv τ hτ hbase hnull B hB0 hrow
  set ν := nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hν
  set f := nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hf
  -- the compact exhaustion
  have ht := fun j : ℕ => box210IntrinsicTight L hS hIn (t' none) (x' none) τ hτ hbase hnull
    (1 / ((j : ℝ) + 1)) (by positivity)
  choose Gj hGc hGR hGs hGm using ht
  set H : ℕ → Set (L.flow.Slice ⟨_, hbase⟩) := accumulate Gj with hH
  have hHc : ∀ j, IsCompact (H j) := isCompact_accumulate hGc
  have hHm : ∀ j, MeasurableSet (H j) := fun j => (hHc j).isClosed.measurableSet
  have hHmono : Monotone H := monotone_accumulate
  have hHR : ∀ j, H j ⊆ regularSlice L.flow ⟨_, hbase⟩ := fun j y hy => by
    obtain ⟨i, -, hi⟩ := mem_accumulate.1 hy
    exact hGR i hi
  have hHs : ∀ j, ∀ y ∈ H j, (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' := fun j y hy => by
    obtain ⟨i, -, hi⟩ := mem_accumulate.1 hy
    exact hGs i y hi
  set U := ⋃ j, H j with hUdef
  have hUnull : ν Uᶜ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
    rw [zero_add]
    calc ν Uᶜ ≤ ν (Gj j)ᶜ := measure_mono (compl_subset_compl.2 fun y hy =>
          mem_iUnion.2 ⟨j, subset_accumulate hy⟩)
      _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := hGm j
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hj.le
      _ = ε := ENNReal.ofReal_coe_nnreal
  have hUm : MeasurableSet U := MeasurableSet.iUnion hHm
  have hνU : ν.restrict U = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hUnull)
  -- continuity and measurability of the integrand
  have hfU : ContinuousOn f U := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact (continuousAt_nashIntegrand_of_smooth L hS hIn t' x' τ hτ hbase y (hHR j hj)
      (hHs j y hj)).continuousWithinAt
  have hfm : AEStronglyMeasurable f ν := by
    rw [← hνU]
    exact hfU.aestronglyMeasurable hUm
  have hbound : ∀ (ψ : ℝ → ℝ), Continuous ψ → ∀ β : ℝ≥0∞,
      (∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
          ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
        ∫⁻ y, ENNReal.ofReal (ψ (nashIntegrand
            (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow
            n ⟨t' (some k), x' (some k)⟩ τ hk y))
          ∂nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow
            ⟨t' (some k), x' (some k)⟩ τ hk ≤ β) →
      ∫⁻ y, ENNReal.ofReal (ψ (f y)) ∂ν ≤ β := fun ψ hψ β hr =>
    lintegral_le_of_monotone_exhaustion _ H hHm hHmono hUnull fun j =>
      setLIntegral_le_of_rows hVol L hS hIn t' x' hconv τ hτ hbase ψ hψ β hr (H j) (hHc j)
        (hHR j) (hHs j)
  -- the floor
  have hfloor : ∫⁻ y, ENNReal.ofReal (max (-B - f y) 0) ∂ν ≤ 0 := by
    refine hbound (fun x => max (-B - x) 0)
      ((continuous_const.sub continuous_id).max continuous_const) 0 ?_
    filter_upwards [hrow] with k hk
    intro hk'
    obtain ⟨h1, -, -⟩ := hk hk'
    refine (lintegral_congr_ae (h1.mono fun y hy => ?_)).trans_le (le_of_eq lintegral_zero)
    rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
  have hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (f y / 2)) ∂ν ≤ ENNReal.ofReal B := by
    refine hbound (fun x => Real.exp (x / 2))
      (Real.continuous_exp.comp (continuous_id.div_const 2)) _ ?_
    filter_upwards [hrow] with k hk
    intro hk'
    obtain ⟨-, h2, h3⟩ := hk hk'
    rw [← ofReal_integral_eq_lintegral_ofReal h2
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h3
  have hnn : 0 ≤ᵐ[ν] fun y => Real.exp (f y / 2) := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hgm : AEStronglyMeasurable (fun y => Real.exp (f y / 2)) ν :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).comp_aestronglyMeasurable hfm
  refine ⟨?_, ⟨hgm, (hasFiniteIntegral_iff_ofReal hnn).2
    (hexp.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  · have hm : AEMeasurable (fun y => ENNReal.ofReal (max (-B - f y) 0)) ν :=
      ((continuous_const.sub continuous_id).max continuous_const).comp_aestronglyMeasurable hfm
        |>.aemeasurable.ennreal_ofReal
    have h0 := (lintegral_eq_zero_iff' hm).1 (le_antisymm hfloor bot_le)
    filter_upwards [h0] with y hy
    have h1 : max (-B - f y) 0 ≤ 0 := ENNReal.ofReal_eq_zero.1 hy
    linarith [le_max_left (-B - f y) 0]
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hgm]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hexp

/-- **`Box210BoundsLimitStatement` over the two-sided `Box210ChartVolumeStatement`.** -/
theorem box210BoundsLimit_of_chartVolume (hVol : Box210ChartVolumeStatement.{0, 0}) :
    Box210BoundsLimitStatement :=
  box210BoundsLimit_of_children (box210ChartVolumeLower_of_chartVolume hVol)

end RicciFlow.Bamler.Structure
