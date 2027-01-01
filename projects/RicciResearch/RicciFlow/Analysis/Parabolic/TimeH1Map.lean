/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication

/-!
# Bounded linear maps on strong time evolutions

Composition acts on both the initial value and the time derivative. The
resulting time-H1 element represents the pointwise image of the same curve.
-/

noncomputable section
open Set MeasureTheory Filter
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace RicciFlow.Analysis.Parabolic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {T : ℝ}

/-- Apply a fixed bounded linear map to a time-H1 evolution. -/
def timeH1Map (L : X →L[ℝ] Y) : timeH1 X T →L[ℝ] timeH1 Y T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y (timeL2 Y T)).symm.toContinuousLinearMap.comp
    ((L.comp (timeH1.trace0 X T)).prod
      ((L.compLpL 2 (timeMeasure T)).comp (timeH1.timeDeriv X T)))

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Initial traces are mapped by the same bounded linear map. -/
theorem timeH1Map_initial (L : X →L[ℝ] Y) (u : timeH1 X T) :
    (timeH1Map L u).initial = L u.initial := rfl

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The weak time derivative commutes with the bounded linear map. -/
theorem timeH1Map_deriv (L : X →L[ℝ] Y) (u : timeH1 X T) :
    (timeH1Map L u).deriv = L.compLpL 2 (timeMeasure T) u.deriv := rfl

/-- The mapped evolution represents the pointwise image on the whole closed interval. -/
theorem timeH1Map_toFun (L : X →L[ℝ] Y) (u : timeH1 X T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (timeH1Map L u).toFun t = L (u.toFun t) := by
  obtain ⟨v, hvi, hv, hvd⟩ := exists_timeH1_comp_clm L u
  have heq : v = timeH1Map L u := by
    apply timeH1.ext
    · exact hvi
    · apply Lp.ext
      exact hvd.trans (L.coeFn_compLpL u.deriv).symm
  rw [← heq]
  exact hv t ht

/-- The spatial time-L² representative commutes with the same map. -/
theorem timeH1Map_toTimeL2 (L : X →L[ℝ] Y) (u : timeH1 X T) :
    timeH1.toTimeL2 Y T (timeH1Map L u) =
      L.compLpL 2 (timeMeasure T) (timeH1.toTimeL2 X T u) := by
  apply Lp.ext
  filter_upwards [coeFn_ofContinuousOn (timeH1Map L u).continuousOn_toFun,
    L.coeFn_compLpL (timeH1.toTimeL2 X T u), coeFn_ofContinuousOn u.continuousOn_toFun,
    ae_restrict_mem measurableSet_Icc] with t hv hL hu ht
  change (timeH1Map L u).toFunL2 t = (timeH1Map L u).toFun t at hv
  change u.toFunL2 t = u.toFun t at hu
  change (timeH1Map L u).toFunL2 t = _
  rw [hv, hL, timeH1.toTimeL2_apply, hu, timeH1Map_toFun L u ht]

end RicciFlow.Analysis.Parabolic
