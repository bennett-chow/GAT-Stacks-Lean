/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

/-! Point evaluation of a time-H¹ curve as a bounded linear map. -/

noncomputable section
open Set DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace RicciFlow.Analysis.Parabolic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T t : ℝ}

/-- Evaluation of the canonical continuous representative at a time in
its closed interval. -/
def timeH1Evaluation (ht : t ∈ Icc 0 T) : timeH1 X T →L[ℝ] X :=
  (show timeH1 X T →ₗ[ℝ] X from
    { toFun := fun u => u.toFun t
      map_add' := fun u v => timeH1.toFun_add u v ht
      map_smul' := fun c u => timeH1.toFun_smul c u ht }).mkContinuous
    (1 + Real.sqrt T) (fun u => u.norm_toFun_le_norm ht)

/-- The evaluation operator uses the original pointwise representative. -/
@[simp] theorem timeH1Evaluation_apply (ht : t ∈ Icc 0 T) (u : timeH1 X T) :
    timeH1Evaluation ht u = u.toFun t := rfl

end RicciFlow.Analysis.Parabolic
