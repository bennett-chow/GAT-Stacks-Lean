/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenChartsProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying
import RicciFlow.Bamler.Structure.RowSlicePointKernelBridgeProof

/-! # Good limits are regular in dimension `n`, without a potential floor

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.30, `Thm_smooth_convergence`
(Theorem 9.31(a), l.5430) and `Thm_conv_parab_nbhd` (Theorem 9.58, l.6202).

* `limitRowRadiusFloorLimitRegular`: along an `𝔽`-limit of limit rows, a within-`C` limit `p`
  at a negative time of row points with `r_Rm ≥ ρ > 0` at the times `T + τ k` is a regular point
  of `R`. This is the regularity half of `limitRowRegularScaleLimitSlice'`
  (`LimitRowRegularScaleSliceVarying.lean`), whose proof uses only the curvature-radius half of
  the floor `RegularScaleFloor'`; the argument is repeated here with the radius floor alone.
* `rowSliceGoodLimitRegularGen'` proves the frozen `RowSliceGoodLimitRegularStatementGen'`
  (`RowSliceGenChartsProof.lean`) by reading split static rows as limit rows, with the
  transport lemmas of `RowSlicePointKernelBridgeProof.lean`.

No potential floor, no `ℛ = ℛ*`, no `Cor_RRstar_RR`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Limits of row points with a curvature-radius floor are regular** (Definition 9.30,
Theorem 9.31(a)). Along an `𝔽`-limit of limit rows, row points `x k` of a subsequence `κ` with
`r_Rm ≥ ρ > 0` at the original times `T + τ k`, converging within `C` along the relative times
`τ k` to `p` with `p.time < 0`, give `p ∈ ℛ`. No potential floor is assumed. -/
theorem limitRowRadiusFloorLimitRegular [NeZero (Module.finrank ℝ E)] (Y : ℝ)
    (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit Z φ R C) (ρ : ℝ) (hρ : 0 < ρ) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (τ : ℕ → ℝ) (x : ∀ k, (Z (φ (κ k))).M)
    (hx : ∀ k, ENNReal.ofReal ρ ≤
      curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T + τ k))
    (p : R.flow.SpaceTime) (hp0 : (p.time : ℝ) < 0)
    (hp : LimitRowAlongPointsConverge C κ τ x p) :
    p ∈ R.flow.regularPart := by
  have hR : R.times = Iic 0 := hZ.2.1
  obtain ⟨M', hlt', hS', X, hX0, hXc, hXk⟩ :=
    limitRowAlongWindowFamily' Y Z hlim φ R C hZ κ hκ τ x p hp0 hp
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  have hfloor : ∀ k, ENNReal.ofReal ρ ≤ curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time) := fun k => by
    have h := hx (k + M')
    rw [← (hXk k).1, ← (hXk k).2] at h
    exact h
  have hpos : 0 < liminf (fun k => curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time)) atTop :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hρ)
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor))
  obtain ⟨r, α, hr, hα, hc⟩ := (limitRowWindowChartRealization_of_children limitRowWindowRowChart
    limitRowWindowParabolicNeighborhood) Y Z hlim (φ ∘ κ) R
    (thm1528SubseqCorrespondence Z φ R C κ) hZ' ((p.time : ℝ) - 1) M' hS' X hXc hpos
  have hIn : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hS'.nontrivial_times o ⟨(X o).time, (X o).time.2⟩
  -- Definition 9.30: the window point of `p` lies in `ℛ*`
  have hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M' ((p.time : ℝ) - 1))
      (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) hS'.ordConnected_times hIn
      hS'.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds X hXc (limitRowWindow_htop (X none)) hr hα hc
  -- Theorem 9.31(a), `ℛ* ⊂ ℛ`, in the window flow
  have hregW :
      X none ∈ (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) none).flow.regularPart :=
    (lemma923_chart_uniform_bounded hS' _ _ _ (X none) hsm (limitRowWindow_htop (X none))).1
  -- back to `R`
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) :
        Set R.times) =
        {t : R.times | ((p.time : ℝ) - 1) < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) t := by
    intro t
    have h1 : ((p.time : ℝ) - 1) < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(((p.time : ℝ) - 1) + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (((p.time : ℝ) - 1) + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (((p.time : ℝ) - 1) + t) / 2 < (t : ℝ) by linarith
  have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    (X none)).mp hregW
  rw [← hX0]
  exact h

/-- **Child (good limits are regular, Bamler II Theorem 9.58), dimension `n`, proved.** Read the
rows as limit rows and the correspondence as a limit-row correspondence; the radius floor passes
to the limit rows (`pkb_curvatureRadius_le`), the times `t (φ (κ i)) → -a < 0` give
`p.time = -a < 0`, and `limitRowRadiusFloorLimitRegular` puts `p` in `ℛ`. -/
theorem rowSliceGoodLimitRegularGen' {n k Δ : ℕ} :
    RowSliceGoodLimitRegularStatementGen'.{u} E n k Δ := by
  intro hdim hn _ A X δ y hrows htime _ φ hφ R hR hfc hRb hR0 C hCc hCs hconv t _ a ha hA κ hκ
    ρ hρ x p hx hp
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have htol := hrows.pkb_limitRow_tolerance_tendsto htime
  have ht : Tendsto (fun i => t (φ (κ i))) atTop (𝓝 (-a)) := by
    have h1 := (hA.comp (hφ.comp hκ).tendsto_atTop).neg
    refine h1.congr fun i => ?_
    simp [htime]
  have hpt : (p.time : ℝ) = -a := tendsto_nhds_unique hp.tendsto_time ht
  have hp0 : (p.time : ℝ) < 0 := by rw [hpt]; linarith [ha.1]
  have hp' := (hrows.pkb_rowPointsConvergeWithin_iff htime C κ _ x p).1 hp
  refine limitRowRadiusFloorLimitRegular A hrows.limitRow htol φ R
    (hrows.pkbCorrespondence htime C) hZ ρ hρ κ hκ (fun i => t (φ (κ i))) x ?_ p hp0 hp'
  intro i
  have e : (hrows.limitRow (φ (κ i))).T + t (φ (κ i)) = t (φ (κ i)) := by
    change (X (φ (κ i))).time + t (φ (κ i)) = t (φ (κ i))
    rw [htime, zero_add]
  rw [e]
  exact (hx i).trans (hrows.pkb_curvatureRadius_le _ _ _)

end RicciFlow.Bamler.Structure
