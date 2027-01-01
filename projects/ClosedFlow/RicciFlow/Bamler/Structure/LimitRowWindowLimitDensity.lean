/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocalDensityProof
import RicciFlow.Bamler.MetricFlow.RegularSliceDistanceRestriction

/-! # The limit density child of the local density glue

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a), density line), proof l.6018–6186.

`limitRowWindowLimitDensity` proves `LimitRowWindowLimitDensityStatement E`
(`LimitRowGlueLocalDensityProof.lean`). *Proof.* A regular chart of the window of `R` lifts to a
regular chart of `R` with the same slices and open times
(`RegularChart.liftTimeRestrictionOfLeftAccumulation`); the window's conjugate heat flow is the
restriction of `ν^∞`, so the measure identity is `limitRowStarDensity_density_eq`, and the slices
of `v^∞` are continuous (`continuous_regularPartConjugateDensity_toSpaceTime`, journal Theorem
9.12(d)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`LimitRowWindowLimitDensityStatement E`**: on the window of `R`, `v^∞` is the chart density
of the window's conjugate heat flow before every time. -/
theorem limitRowWindowLimitDensity : LimitRowWindowLimitDensityStatement.{u} E := by
  intro _ Y Z φ R hR M a t₀ c s hs hs₀
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  let ψ : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) c hopen hleft
  have hsψ : s ∈ ψ.openTimes := by
    have h : ψ.openTimes = c.openTimes :=
      RegularChart.liftTimeRestrictionOfLeftAccumulation_openTimes (F := R.flow)
        (hJI := inter_subset_right) c hopen hleft
    rw [h]
    exact hs
  have hsw : s ∈ Ioo a 0 := (c.times_subset hs.1).1.2
  have hJr : ∀ s ∈ R.times ∩ Iio 0, ∃ t ∈ R.times ∩ Iio 0, s < t := by
    intro s hs
    have h0 : s < 0 := hs.2
    exact ⟨s / 2, ⟨hmem _ (show s / 2 ≤ 0 by linarith), show s / 2 < 0 by linarith⟩,
      by linarith⟩
  refine ⟨?_, ?_⟩
  · exact continuous_regularPartConjugateDensity_toSpaceTime (F := R.flow) inter_subset_left
      (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
      (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) hJr ψ hsψ
      ⟨ψ.times_subset hsψ.1, hsw.2⟩
  · exact limitRowStarDensity_density_eq R hR a ψ s hsψ hsw

end RicciFlow.Bamler.Structure
