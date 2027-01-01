/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient

/-! # Finite transport between actual rows of an H-concentrated metric flow -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ}

theorem kernelProbability_wassersteinOnePrimal_ne_top (F : MetricFlow.{u} I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (s t v : I) (hst : s ≤ t) (hsv : s ≤ v)
    (x : F.Slice t) (y : F.Slice v) :
    wassersteinOnePrimal (F.kernelProbability s t hst x) (F.kernelProbability s v hsv y) ≠ ⊤ := by
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF s t hst x
  obtain ⟨w, hw⟩ := F.exists_isHCenter hF s v hsv y
  let μ := F.kernelProbability s t hst x
  let ν := F.kernelProbability s v hsv y
  let δz : ProbabilityMeasure (F.Slice s) := (Measure.dirac z).toProbabilityMeasure
  let δw : ProbabilityMeasure (F.Slice s) := (Measure.dirac w).toProbabilityMeasure
  have hμz : wassersteinOnePrimal μ δz ≠ ⊤ := by
    rw [wassersteinOnePrimal_comm]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (F.wassersteinOnePrimal_le_of_isHCenter s t hst hz)
  have hwν : wassersteinOnePrimal δw ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (F.wassersteinOnePrimal_le_of_isHCenter s v hsv hw)
  have hzw : wassersteinOnePrimal δz δw ≠ ⊤ := by
    rw [wassersteinOnePrimal_dirac_dirac_of_borel]
    exact edist_ne_top z w
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hμz, ENNReal.add_ne_top.mpr ⟨hzw, hwν⟩⟩)
    ((wassersteinOnePrimal_triangle μ δz ν).trans
      (add_le_add le_rfl (wassersteinOnePrimal_triangle δz δw ν)))
end Bamler.MetricFlow
