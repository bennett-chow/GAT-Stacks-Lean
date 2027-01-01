/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Compact continuous coefficients applied to locally square-integrable functions -/

public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set

namespace Smoothability

variable {F V W : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous operator coefficient supported on a compact subset of the
local square-integrability domain produces a globally integrable function.
Neither normed target is required to be complete. -/
theorem integrable_clm_apply_of_memLp_two_restrict
    (μ : Measure F) [IsAddHaarMeasure μ] (Ω K : Set F)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (k : F → V →L[ℝ] W) (hk : ContinuousOn k K)
    (hk0 : ∀ x, x ∉ K → k x = 0) (u : F → V)
    (hu : MemLp u 2 (μ.restrict Ω)) :
    Integrable (fun x => k x (u x)) μ := by
  let _ : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have huK : MemLp u 2 (μ.restrict K) :=
    hu.mono_measure (Measure.restrict_mono_set μ hKΩ)
  have hui : Integrable u (μ.restrict K) :=
    MemLp.integrable (by norm_num) huK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hk
  have hkm : AEStronglyMeasurable k (μ.restrict K) :=
    hk.aestronglyMeasurable hK.measurableSet
  have hkb : ∀ᵐ x ∂μ.restrict K, ‖k x‖ ≤ C :=
    ae_restrict_of_forall_mem hK.measurableSet hC
  have hprod : IntegrableOn (fun x => k x (u x)) K μ :=
    (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).integrable_of_bilin_of_bdd_left
      C hkm hkb hui
  apply hprod.integrable_of_forall_notMem_eq_zero
  intro x hx
  simp only [hk0 x hx, zero_apply]

end Smoothability
