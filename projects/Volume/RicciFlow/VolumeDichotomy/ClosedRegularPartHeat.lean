/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineRegularGeometry

/-! # Bounded heat uniqueness on the four-dimensional regular part

Bamler III, arXiv v2, Theorem 15.28(d), `Thm_SS_dimension_bound_limit_d`.
The initial data in the representation formula are extended by zero across
the earlier singular locus. No values on a singular point enter its hypotheses.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} (F : MetricFlow.{u} (Iio h))

/-- A genuine spacetime chart, a neighborhood in time, and a smooth local heat solution. -/
def HasFourRegularHeatChart (s : Iio h) (u : F.SpaceTime → ℝ) (w : F.SpaceTime) : Prop :=
    ∃ φ : F.RegularChart, φ.dim = 4 ∧ w ∈ range φ.toSpaceTime ∧
      ∃ (c d : ℝ) (hcd : c ≤ d) (hJ : Icc c d ⊆ φ.times) (v : ℝ → φ.Carrier → ℝ),
        (s : ℝ) < c ∧ (w.time : ℝ) ∈ Ioo c d ∧
        (∀ t (ht : t ∈ Icc c d) x, v t x = u (φ.toSpaceTime (x,⟨t,hJ ht⟩))) ∧
        IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) v

/-- The function has continuous trace from the future on the regular part,
and is smooth and caloric in a regular chart around each later regular point.
The values of the total representative outside this region are immaterial. -/
structure ClassicalHeatOnFourRegularPart (s : Iio h) (u : F.SpaceTime → ℝ) : Prop where
  continuous : ContinuousOn u {w | s ≤ w.time ∧ F.HasLocalDimension w 4}
  local_heat : ∀ w : F.SpaceTime, s < w.time → F.HasLocalDimension w 4 →
    HasFourRegularHeatChart F s u w

/-- Restriction to regular poles of the native evolution of the regular initial trace. -/
def ClosedRegularPartHeatReproduction : Prop :=
  ∀ (s : Iio h) (u : F.SpaceTime → ℝ), ClassicalHeatOnFourRegularPart F s u →
    (∃ C : ℝ, ∀ w : F.SpaceTime, s ≤ w.time → F.HasLocalDimension w 4 → |u w| ≤ C) →
    ∀ t (hst : s < t) (y : F.Slice t), F.HasLocalDimension ⟨t,y⟩ 4 →
      u ⟨t,y⟩ = ∫ w in {x | F.HasLocalDimension ⟨s,x⟩ 4}, u ⟨s,w⟩ ∂F.kernel s t hst.le y

/-- At each strict-past time, four-dimensional regular points form an open slice set. -/
theorem isOpen_four_regular_slice (s : Iio h) :
    IsOpen {y : F.Slice s | F.HasLocalDimension ⟨s, y⟩ 4} := by
  have hleft : IsLeftAccumulationTime (Iio h) s :=
    isLeftAccumulationTime_of_ordConnected ordConnected_Iio s
      ⟨⟨(s : ℝ)-1,by change (s : ℝ)-1 < h; linarith [show (s : ℝ) < h from s.2]⟩,
        by change (s : ℝ)-1 < s; linarith⟩
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨φ,hd,ht,hy⟩
  have hU := φ.isOpen_range_toSpaceTime.preimage (F.continuous_sliceInclusion s hleft)
  exact Filter.mem_of_superset (hU.mem_nhds hy) (fun z hz => ⟨φ,hd,ht,hz⟩)

/-- Two bounded classical evolutions with the same regular initial trace
agree at every regular later pole, even if they use different values on the singular set. -/
theorem ClosedRegularPartHeatReproduction.unique {F : MetricFlow.{u} (Iio h)}
    (H : ClosedRegularPartHeatReproduction F) (s : Iio h) (u v : F.SpaceTime → ℝ)
    (hu : ClassicalHeatOnFourRegularPart F s u) (hv : ClassicalHeatOnFourRegularPart F s v)
    (hbu : ∃ C : ℝ, ∀ w : F.SpaceTime, s ≤ w.time → F.HasLocalDimension w 4 → |u w| ≤ C)
    (hbv : ∃ C : ℝ, ∀ w : F.SpaceTime, s ≤ w.time → F.HasLocalDimension w 4 → |v w| ≤ C)
    (heq : ∀ x : F.Slice s, F.HasLocalDimension ⟨s,x⟩ 4 → u ⟨s,x⟩ = v ⟨s,x⟩)
    (t : Iio h) (hst : s < t) (y : F.Slice t) (hy : F.HasLocalDimension ⟨t,y⟩ 4) :
    u ⟨t,y⟩ = v ⟨t,y⟩ := by
  rw [H s u hu hbu t hst y hy, H s v hv hbv t hst y hy]
  apply setIntegral_congr_fun
  · exact (isOpen_four_regular_slice F s).measurableSet
  · exact fun x hx => heq x hx

end RicciFlow.VolumeDichotomy
