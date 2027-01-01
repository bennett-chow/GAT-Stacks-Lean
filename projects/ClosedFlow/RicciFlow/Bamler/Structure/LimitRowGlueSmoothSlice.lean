/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocal
import RicciFlow.Bamler.Structure.LimitRowGlueSmoothStage

/-! # Slice smoothness of the local maps of an atlas member

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21), proof l.6018–6186.

`limitRowGlueLocalSliceSmooth` proves `LimitRowGlueLocalSliceSmoothStatement E`. Take `k` so
large that `toCarrier k` is a local diffeomorphism and the stage chart times contain those of
`K.lim` (`ConvergenceChart.eventually_embedding`). Near a point `y₀` of the slice of a regular
chart `c` of `R` at time `s` whose image lies in `W_K`, the window point of `c(y, s)` is
`K.lim(χ y, s)` for the slice transition `χ` from `c` to the lift of `K.lim` to `R`, a smooth
map (local Myers–Steenrod, `RegularChart.exists_sliceTransition_isometry`); so
`ψ^K_k(c(y, s)) = (chart k)_s(toCarrier k (χ y))` (`lrglMap_eq`), and the stage slice read in
the row manifold is smooth (`LimitRow.contMDiff_windowRegularChart_slice`). The compact `L` is
not needed: the conclusion holds on all of `W_K` for such `k`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The window point of a point of `R` is the only window point included as it. -/
theorem limitRowWindowPoint_eq_of_restrict [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ}
    {a : ℝ} {x : R.flow.SpaceTime} (hsw : (x.time : ℝ) ∈ Ioo a 0)
    (w : (limitRowWindow Z φ R M a none).flow.SpaceTime)
    (hw : (R.flow.restrictSpaceTimeEquiv inter_subset_right w).val = x) :
    w = limitRowWindowPoint Z φ R M a x.time.2 hsw x.point := by
  apply (R.flow.restrictSpaceTimeEquiv inter_subset_right).injective
  apply Subtype.ext
  rw [hw]
  rfl

/-- **`LimitRowGlueLocalSliceSmoothStatement E`**: the slices of the local maps of an atlas
member, read through every regular chart of `R`, are eventually smooth on `W_K`. -/
theorem limitRowGlueLocalSliceSmooth : LimitRowGlueLocalSliceSmoothStatement.{u} E := by
  intro _ Y Z _ φ R C hZ a M hlt _ τ _ K L _ hLW
  have hR : R.times = Iic 0 := hZ.2.1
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
  let K' : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) K.lim hopen hleft
  filter_upwards [K.eventually_embedding] with k hk
  intro c s hs y0 hy0
  obtain ⟨hsw, q0, hq0⟩ := hLW hy0
  have hq0s : ((q0.2 : K.lim.times) : ℝ) = s := congrArg (fun w => (w.time : ℝ)) hq0
  have htK : s ∈ K.lim.times := hq0s ▸ q0.2.2
  have hK'0 : K'.toSpaceTime (q0.1, ⟨s, htK⟩) = c.toSpaceTime (y0, ⟨s, hs⟩) := by
    have hq : (q0.1, (⟨s, htK⟩ : K.lim.times)) = q0 := Prod.ext rfl (Subtype.ext hq0s.symm)
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (q0.1, ⟨s, htK⟩))).val = _
    rw [hq, hq0]
    rfl
  obtain ⟨-, χ, U, hU, hy0U, -, hχ, hχd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c K' hs htK hK'0.symm
  have heq : ∀ y ∈ U, lrglMap K k (c.toSpaceTime (y, ⟨s, hs⟩)) =
      ((K.chart k).slice ⟨s, hk.1 htK⟩ (K.toCarrier k (χ y))).val := by
    intro y hy
    have hw : K.lim.toSpaceTime (χ y, ⟨s, htK⟩) =
        limitRowWindowPoint Z φ R M a (c.toSpaceTime (y, ⟨s, hs⟩)).time.2 hsw
          (c.toSpaceTime (y, ⟨s, hs⟩)).point :=
      limitRowWindowPoint_eq_of_restrict (x := c.toSpaceTime (y, ⟨s, hs⟩)) hsw _
        (hχ y hy).symm
    have hx : c.toSpaceTime (y, ⟨s, hs⟩) ∈ lrglChartDom K := ⟨hsw, _, hw⟩
    exact lrglMap_eq K k hx (χ y, ⟨s, htK⟩) hw (hk.1 htK)
  have hg := LimitRow.contMDiff_windowRegularChart_slice (Z (φ (τ k + M))) a (hlt (τ k))
    (K.chart k) ⟨s, hk.1 htK⟩
  have hχ0 : ContMDiffAt (𝓡 c.dim) (𝓡 K'.dim) ∞ χ y0 := (hχd ⟨y0, hy0U⟩).contMDiffAt
  have hF := hg.contMDiffAt.comp y0 (hk.2.2.contMDiff.contMDiffAt.comp y0 hχ0)
  exact (hF.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy0U) heq)
    ).contMDiffWithinAt

end RicciFlow.Bamler.Structure
