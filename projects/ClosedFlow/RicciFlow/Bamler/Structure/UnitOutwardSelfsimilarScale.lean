/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitOutwardScaleTests
import RicciFlow.Bamler.Structure.SelfsimilarGoodScale
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Entropy.NashDoubling

/-! # Actual large simultaneous scales on normalized bad rows

The old deep entropy bound and the small unit splitting/static budgets
produce one radius in an explicit large interval which is simultaneously
strongly two-split, scale-normalized static and almost selfsimilar. The
selfsimilar radius and all three tests are conclusions on the SAME original
solution and supplied kernel. Near-maximal entropy is not assumed.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The actual good-scale fraction depends only on dimension four, the
entropy budget and target tolerance, before any row or lower radius is chosen. -/
def outwardSelfsimilarScaleFraction (Y η : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ selfsimilarBadScaleBound 4 Y η (1 / 2)

/-- The explicit fraction is positive and at most one. -/
theorem outwardSelfsimilarScaleFraction_mem (Y η : ℝ) :
    outwardSelfsimilarScaleFraction Y η ∈ Ioc (0 : ℝ) 1 := by
  exact ⟨pow_pos (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- On actual closed four-dimensional rows, arbitrarily large simultaneous
scales follow quantitatively once `δ (L/θ)² ≤ η`. The entropy is bounded below
at the ORIGINAL deep age `δ⁻¹`; selfsimilarity and the radius are produced.
The original coordinates, kernel, solution and time carrier are retained. -/
theorem exists_outward_two_split_static_selfsimilar_scale
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    {L : ℝ} (hL : 1 ≤ L) (X : ClosedUnitRicciSource.{u} E) {δ : ℝ}
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel X.time δ 1 X.data.basepoint y)
    (hst : X.almostStatic δ)
    (hN : -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel
      (X.time - δ⁻¹) X.time X.data.basepoint)
    (hbudget : δ * (L / outwardSelfsimilarScaleFraction Y η) ^ 2 ≤ η) :
    ∃ s : ℝ, s ∈ Icc L (L / outwardSelfsimilarScaleFraction Y η) ∧
      δ * s ^ 2 ≤ η ∧
      -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel
        (X.time - s ^ 2) X.time X.data.basepoint ∧
      X.kernelStart ≤ splittingStart X.time η s ∧
      Icc (splittingStart X.time η s) X.time ⊆ X.domain.regular ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel X.time η s X.data.basepoint y ∧
      IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time η s X.data.basepoint ∧
      IsAlmostSelfsimilar X.data.S X.kernel X.time η s X.data.basepoint := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let θ := outwardSelfsimilarScaleFraction Y η
  let R := L / θ
  have hθ : θ ∈ Ioc (0 : ℝ) 1 := outwardSelfsimilarScaleFraction_mem Y η
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hR0 : 0 < R := div_pos hL0 hθ.1
  have hLR : L ≤ R := (le_div_iff₀ hθ.1).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hθ.2 hL0.le)
  have hδ : 0 < δ := hst.epsilon_pos
  have hbudget' : δ * R ^ 2 ≤ η := hbudget
  have hRage : R ^ 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    nlinarith only [hbudget', hη.2]
  have hdeep : X.kernelStart ≤ X.time - δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one] using ha
  have hmax : δ⁻¹ ≤ X.time - X.kernelStart := by linarith only [hdeep]
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hf : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hc : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hJ.trans X.domain.regular_subset
  have hanti := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution X.isKernel hg
    le_rfl hf hc (by omega : 0 < Module.finrank ℝ E) X.data.basepoint
  have hNR : -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel
      (X.time - R ^ 2) X.time X.data.basepoint :=
    hN.trans (hanti ⟨sq_pos_of_pos hR0, hRage.trans hmax⟩ ⟨inv_pos.mpr hδ, hmax⟩ hRage)
  have haR : X.kernelStart ≤ X.time - R ^ 2 := by linarith only [hdeep, hRage]
  obtain ⟨s, hs, hss⟩ := exists_selfsimilar_scale_in_uniform_interval X.data.S
    X.data.isSolution X.isKernel hg le_rfl hf hc haR hη hR0
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) X.data.basepoint hNR
  have hθR : θ * R = L := by dsimp only [R]; field_simp [hθ.1.ne']
  have hsL : L ≤ s := by
    have hh := hs.1
    simp only [hdim] at hh
    change θ * R ≤ s at hh
    rwa [hθR] at hh
  have hs1 : 1 ≤ s := hL.trans hsL
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs1
  have hsq : s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hs0.le hs.2 2
  have hsBudget : δ * s ^ 2 ≤ η :=
    (mul_le_mul_of_nonneg_left hsq hδ.le).trans hbudget'
  have hNs : -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel
      (X.time - s ^ 2) X.time X.data.basepoint :=
    hNR.trans (hanti ⟨sq_pos_of_pos hs0, hsq.trans (hRage.trans hmax)⟩
      ⟨sq_pos_of_pos hR0, hRage.trans hmax⟩ hsq)
  have hstart := (unit_outward_splitting_band_bounds (T := X.time) hδ hη.1 hs1 hsBudget).2.1
  have hadmit : X.kernelStart ≤ splittingStart X.time η s := ha.trans hstart
  have hregular : Icc (splittingStart X.time η s) X.time ⊆ X.domain.regular :=
    (Icc_subset_Icc hadmit le_rfl).trans hJ
  exact ⟨s, ⟨hsL, hs.2⟩, hsBudget, hNs, hadmit, hregular,
    hy.enlarge_unit_radius hδ hη.1 hs1 hsBudget,
    hst.scaleNormalized_enlarge_unit_radius hη.2 hs1 hsBudget, hss⟩

end RicciFlow.Bamler.Structure
