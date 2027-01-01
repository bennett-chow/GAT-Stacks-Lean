/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedTangent

/-! # Physical transition rows under two pointed rescalings

The first past restricts to the support of the first kernel. The second
rescaling uses a possibly different pole there. Composing the two canonical
slice maps returns the actual original backward kernel based at the physical
image of the second pole, at the two physical times.
-/
noncomputable section
open Set MeasureTheory
open scoped Topology NNReal ENNReal
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (p : F.Slice t) (l : ℝ≥0) [NeZero l]
local notation "R" => F.rescaledPointedPair t p l

/-- Time in the physical source of a slice of a rescaled pointed past. -/
abbrev pointedPhysicalTime (v : (R).times) : I :=
  ⟨parabolicPreTime v, (parabolicPreTime v).2.1⟩

private abbrev pointedScaleEquiv (v : (R).times) :
    (F.pointedPastPair t p).flow.Slice (parabolicPreTime v) ≃ᵐ (R).flow.Slice v :=
  (F.pointedPastPair t p).flow.parabolicRescaleEquiv l (-((l : ℝ) ^ 2 * t)) v

private abbrev pointedSupportInclusion (v : (R).times) :
    (F.pointedPastPair t p).flow.Slice (parabolicPreTime v) →
      F.Slice (F.pointedPhysicalTime t p l v) := Subtype.val

private theorem measurable_pointedSupportInclusion (v : (R).times) :
    Measurable (F.pointedSupportInclusion t p l v) :=
  (F.isometry_pointedPastPair_slice t p (parabolicPreTime v)).continuous.measurable

/-- Undo the distance rescaling and include the pointed support in the
physical source slice. -/
def pointedPhysicalPoint (v : (R).times) (x : (R).flow.Slice v) :
    F.Slice (F.pointedPhysicalTime t p l v) :=
  x.val.val

theorem measurable_pointedPhysicalPoint (v : (R).times) :
    Measurable (F.pointedPhysicalPoint t p l v) :=
  (F.measurable_pointedSupportInclusion t p l v).comp (F.pointedScaleEquiv t p l v).symm.measurable

theorem edist_pointedPhysicalPoint (v : (R).times) (x y : (R).flow.Slice v) :
    edist x y = (l : ℝ≥0∞) * edist (F.pointedPhysicalPoint t p l v x)
      (F.pointedPhysicalPoint t p l v y) := rfl

theorem pointedPhysicalTime_le {v w : (R).times} (h : v ≤ w) :
    F.pointedPhysicalTime t p l v ≤ F.pointedPhysicalTime t p l w :=
  parabolicPreTime_le_iff.mpr h

/-- Physical image of a transition row of the rescaled pointed past, at any
of its actual times (including equal times). -/
theorem map_pointedPhysicalPoint_kernel {v w : (R).times} (h : v ≤ w) (x : (R).flow.Slice w) :
    ((R).flow.kernel v w h x).map (F.pointedPhysicalPoint t p l v) =
      F.kernel _ _ (F.pointedPhysicalTime_le t p l h) (F.pointedPhysicalPoint t p l w x) := by
  have hmap := Measure.map_map (μ := (R).flow.kernel v w h x)
    (F.measurable_pointedSupportInclusion t p l v) (F.pointedScaleEquiv t p l v).symm.measurable
  have hrow := (F.pointedPastPair t p).flow.map_symm_parabolicRescale_kernel l _ h x
  exact hmap.symm.trans ((congrArg (Measure.map (F.pointedSupportInclusion t p l v)) hrow).trans
    (F.supportFlow_map_kernel _ _ _ _))

/-- The distinguished probability maps to the backward kernel based at the
chosen original pole. -/
theorem map_pointedPhysicalPoint_probability (v : (R).times) :
    ((R).conjugate.probability v : Measure _).map (F.pointedPhysicalPoint t p l v) =
      F.kernel _ t (le_of_lt (parabolicPreTime v).2.2) p := by
  let e := F.pointedScaleEquiv t p l v
  let μ := ((F.pointedPastPair t p).conjugate.probability (parabolicPreTime v)).toMeasure
  have hmap := Measure.map_map (μ := μ.map e)
    (F.measurable_pointedSupportInclusion t p l v) e.symm.measurable
  exact hmap.symm.trans ((congrArg (Measure.map (F.pointedSupportInclusion t p l v))
    (MeasurableEquiv.map_symm_map (μ := μ) e)).trans
      (F.map_pointedPastPair_probability t p (parabolicPreTime v)))

theorem pointedPhysicalTime_lt_pole (v : (R).times) : F.pointedPhysicalTime t p l v < t :=
  (parabolicPreTime v).2.2

variable (s : (F.rescaledPointedPair t p l).times)
  (q : (F.rescaledPointedPair t p l).flow.Slice s) (d : ℝ≥0) [NeZero d]


/-- The nested pointed pair used by the tangent-of-a-limit construction,
with its ambient closed-past domain. -/
abbrev nestedPointedPair := ((F.rescaledPointedPair t p l).pointedPast s q).shiftRescale (s : ℝ) d

/-- Physical inclusion of a doubly rescaled support slice. -/
def nestedPhysicalPoint (v : (F.nestedPointedPair t p l s q d).times) :
    (F.nestedPointedPair t p l s q d).flow.Slice v →
      F.Slice (F.pointedPhysicalTime t p l
        ((F.rescaledPointedPair t p l).flow.pointedPhysicalTime s q d v)) :=
  F.pointedPhysicalPoint t p l _ ∘
    (F.rescaledPointedPair t p l).flow.pointedPhysicalPoint s q d v

/-- Ordinary time in the original source after both changes of variables. -/
theorem nested_physical_time (v : (F.nestedPointedPair t p l s q d).times) :
    (F.pointedPhysicalTime t p l
        ((F.rescaledPointedPair t p l).flow.pointedPhysicalTime s q d v) : ℝ) =
      (t : ℝ) + (s : ℝ) / (l : ℝ)^2 + (v : ℝ) / ((d : ℝ) * (l : ℝ))^2 := by
  change (((v : ℝ) - -((d : ℝ)^2 * (s : ℝ))) / (d : ℝ)^2 -
    -((l : ℝ)^2 * (t : ℝ))) / (l : ℝ)^2 = _
  have hd : (d : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne _)
  have hl : (l : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne _)
  field_simp
  ring

/-- The second pole in original physical coordinates. This expression works
also when neither rescaled pointed past includes its terminal slice. -/
theorem nested_physical_probability (v : (F.nestedPointedPair t p l s q d).times) :
    ((F.nestedPointedPair t p l s q d).conjugate.probability v).toMeasure.map
      (F.nestedPhysicalPoint t p l s q d v) =
      F.kernel _ (F.pointedPhysicalTime t p l s)
        (F.pointedPhysicalTime_le t p l
          ((F.rescaledPointedPair t p l).flow.pointedPhysicalTime_lt_pole s q d v).le)
        (F.pointedPhysicalPoint t p l s q) := by
  let r := (F.rescaledPointedPair t p l).flow.pointedPhysicalTime s q d v
  have hmeas : Measurable (fun x : (F.nestedPointedPair t p l s q d).flow.Slice v =>
      (F.rescaledPointedPair t p l).flow.pointedPhysicalPoint s q d v x) :=
    (F.rescaledPointedPair t p l).flow.measurable_pointedPhysicalPoint s q d v
  have hmap := Measure.map_map
    (μ := ((F.nestedPointedPair t p l s q d).conjugate.probability v).toMeasure)
    (F.measurable_pointedPhysicalPoint t p l r) hmeas
  exact hmap.symm.trans ((congrArg (Measure.map (F.pointedPhysicalPoint t p l r))
    ((F.rescaledPointedPair t p l).flow.map_pointedPhysicalPoint_probability s q d v)).trans
      (F.map_pointedPhysicalPoint_kernel t p l _ q))

/-- Every transition row of the nested sequence, for any pole on an actual
slice, maps to the physical transition row at that pole. -/
theorem nested_physical_kernel {v w : (F.nestedPointedPair t p l s q d).times} (h : v ≤ w)
    (x : (F.nestedPointedPair t p l s q d).flow.Slice w) :
    ((F.nestedPointedPair t p l s q d).flow.kernel v w h x).map
      (F.nestedPhysicalPoint t p l s q d v) =
      F.kernel _ _ (F.pointedPhysicalTime_le t p l
        ((F.rescaledPointedPair t p l).flow.pointedPhysicalTime_le s q d h))
        (F.nestedPhysicalPoint t p l s q d w x) := by
  let r := (F.rescaledPointedPair t p l).flow.pointedPhysicalTime s q d v
  have hmeas : Measurable (fun y : (F.nestedPointedPair t p l s q d).flow.Slice v =>
      (F.rescaledPointedPair t p l).flow.pointedPhysicalPoint s q d v y) :=
    (F.rescaledPointedPair t p l).flow.measurable_pointedPhysicalPoint s q d v
  have hmap := Measure.map_map (μ := (F.nestedPointedPair t p l s q d).flow.kernel v w h x)
    (F.measurable_pointedPhysicalPoint t p l r) hmeas
  exact hmap.symm.trans ((congrArg (Measure.map (F.pointedPhysicalPoint t p l r))
    ((F.rescaledPointedPair t p l).flow.map_pointedPhysicalPoint_kernel s q d h x)).trans
      (F.map_pointedPhysicalPoint_kernel t p l _ _))

/-- The metric on every actual nested slice is exactly the physical metric
scaled by the product of the two length dilations. -/
theorem nested_physical_edist (v : (F.nestedPointedPair t p l s q d).times)
    (x y : (F.nestedPointedPair t p l s q d).flow.Slice v) :
    edist x y = (d : ℝ≥0∞) * (l : ℝ≥0∞) *
      edist (F.nestedPhysicalPoint t p l s q d v x) (F.nestedPhysicalPoint t p l s q d v y) :=
  (mul_assoc (d : ℝ≥0∞) (l : ℝ≥0∞) _).symm

end Bamler.MetricFlow
