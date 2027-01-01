/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Compact continuous coefficients preserve local square integrability -/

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
local square-integrability domain gives a globally square-integrable output
on the unchanged normed spaces, without completeness assumptions. -/
theorem memLp_two_clm_apply_of_memLp_two_restrict
    (μ : Measure F) (Ω K : Set F)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (k : F → V →L[ℝ] W) (hk : ContinuousOn k K)
    (hk0 : ∀ x, x ∉ K → k x = 0) (u : F → V)
    (hu : MemLp u 2 (μ.restrict Ω)) :
    MemLp (fun x => k x (u x)) 2 μ := by
  have huK : MemLp u 2 (μ.restrict K) :=
    hu.mono_measure (Measure.restrict_mono_set μ hKΩ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hk
  have hkm : AEStronglyMeasurable k (μ.restrict K) :=
    hk.aestronglyMeasurable hK.measurableSet
  have hkb : ∀ᵐ x ∂μ.restrict K, ‖k x‖ ≤ C :=
    ae_restrict_of_forall_mem hK.measurableSet hC
  have hkLp : MemLp k ⊤ (μ.restrict K) := memLp_top_of_bound hkm C hkb
  have hprod : MemLp (fun x => k x (u x)) 2 (μ.restrict K) :=
    (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).memLp_of_bilin 2 hkLp huK
  have hind : K.indicator (fun x => k x (u x)) = (fun x => k x (u x)) := by
    funext x
    by_cases hx : x ∈ K
    · exact Set.indicator_of_mem hx _
    · simp only [Set.indicator_of_notMem hx, hk0 x hx, zero_apply]
  have hglobal := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hprod
  simpa only [hind] using hglobal

end Smoothability
