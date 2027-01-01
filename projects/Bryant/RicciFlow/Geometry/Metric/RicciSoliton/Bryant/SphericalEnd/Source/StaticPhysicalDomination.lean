/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRoundExclusion
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticSupportDomination
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbePhysical

/-! # Li--Yau comparison on the physical manifold excludes the weak round tangent

The four-dimensional one-point heat Harnack factor is the square of the
ratio of elapsed times (Li--Yau, Acta Math. 156 (1986), 153--201).
The comparison allows a physical isometry to undo a parallel drift. The
constant on the two test slabs is at most 130 squared. The conclusion
applies to the source kernels with their genuine pointed supports.
-/
open Set MeasureTheory Real Bamler MetricFlow
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
  (t : Iio (0 : ℝ)) (p : X)

/-- Coordinate-independent one-point heat Harnack for the fixed pole,
allowing the translations of a static manifold in steady coordinates. -/
def HasPhysicalHeatDepthDomination : Prop :=
  ∀ a b : Iio (t : ℝ), b ≤ a → ∃ T : X ≃ᵢ X,
    (backwardProbabilityIn e t p a).toMeasure.map T ≤
      ENNReal.ofReal (((t - (b : ℝ)) / (t - (a : ℝ))) ^ 2) •
        (backwardProbabilityIn e t p b).toMeasure

variable (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
  (l : ℝ≥0) [NeZero l]
local notation "P" => F.rescaledPointedPair t (e t p) l

private abbrev rawTime (v : (P).times) : Iio (t : ℝ) :=
  ⟨F.pointedPhysicalTime t (e t p) l v, F.pointedPhysicalTime_lt_pole t (e t p) l v⟩

private def toPhysical (v : (P).times) (x : (P).flow.Slice v) : X :=
  (e (F.pointedPhysicalTime t (e t p) l v)).symm (F.pointedPhysicalPoint t (e t p) l v x)

private theorem map_toPhysical (v : (P).times) :
    ((P).conjugate.probability v).toMeasure.map (toPhysical e t p l v) =
      (backwardProbabilityIn e t p (rawTime e t p l v)).toMeasure := by
  let s := F.pointedPhysicalTime t (e t p) l v
  change ((P).conjugate.probability v).toMeasure.map
      ((e s).symm ∘ F.pointedPhysicalPoint t (e t p) l v)
      = (F.kernel s t _ (e t p)).map (e s).symm
  rw [← Measure.map_map (e s).symm.measurable (F.measurable_pointedPhysicalPoint t (e t p) l v),
    F.map_pointedPhysicalPoint_probability]

omit [MeasurableSpace X] [BorelSpace X] in
include hd in
private theorem dist_toPhysical (v : (P).times) (x y : (P).flow.Slice v) :
    dist x y = (l : ℝ) * dist (toPhysical e t p l v x) (toPhysical e t p l v y) := by
  let s := F.pointedPhysicalTime t (e t p) l v
  let k := F.pointedPhysicalPoint t (e t p) l v
  have ht : edist (k x) (k y) = edist (toPhysical e t p l v x) (toPhysical e t p l v y) := by
    simpa [toPhysical, s, k] using hd s ((e s).symm (k x)) ((e s).symm (k y))
  have H : edist x y = (l : ℝ≥0∞) * edist (k x) (k y) := rfl
  rw [ht] at H
  simpa only [← dist_edist, ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal H

omit [MeasurableSpace X] [BorelSpace X] in
private theorem raw_depth (v : (P).times) :
    (t : ℝ) - (rawTime e t p l v : ℝ) = -(v : ℝ) / (l : ℝ) ^ 2 := by
  change (t : ℝ) - ((v : ℝ) - -((l : ℝ)^2 * t)) / (l : ℝ)^2 = _
  have hl : (l : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne l)
  field_simp
  ring

include hd in
theorem HasPhysicalHeatDepthDomination.staticRow
    (h : HasPhysicalHeatDepthDomination e t p) : HasStaticRowDomination F t (e t p) l 16900 := by
  intro a b ha hb
  have hba : b ≤ a := show (b : ℝ) ≤ (a : ℝ) by linarith [ha.1, hb.2]
  let u := rawTime e t p l a
  let v := rawTime e t p l b
  have huv : v ≤ u := F.pointedPhysicalTime_le t (e t p) l hba
  obtain ⟨T,hT⟩ := h u v huv
  have hratio : ((t : ℝ) - v) / ((t : ℝ) - u) = (b : ℝ) / (a : ℝ) := by
    rw [show (t : ℝ) - v = _ from raw_depth e t p l b,
      show (t : ℝ) - u = _ from raw_depth e t p l a]
    have hl : (l : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne l)
    have ha0 : (a : ℝ) ≠ 0 := (ha.2.trans (by norm_num : (-1 : ℝ) < 0)).ne
    field_simp
  have h0 : (a : ℝ) < 0 := ha.2.trans (by norm_num)
  have hb0 : (b : ℝ) < 0 := hb.2.trans (by norm_num)
  have hle : (b : ℝ) / (a : ℝ) ≤ 130 := (div_le_iff_of_neg h0).mpr (by linarith [ha.2,hb.1])
  have hsq := pow_le_pow_left₀ (div_nonneg_of_nonpos hb0.le h0.le) hle 2
  have hC : ENNReal.ofReal ((((t : ℝ) - v) / ((t : ℝ) - u)) ^ 2) ≤ (16900 : ℝ≥0∞) := by
    rw [hratio, ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    norm_num at hsq ⊢
    exact hsq
  let f := toPhysical e t p l a
  let g := toPhysical e t p l b
  have hf : Measurable f := (e _).symm.measurable.comp
    (F.measurable_pointedPhysicalPoint t (e t p) l a)
  have H : ((P).conjugate.probability a).toMeasure.map (T ∘ f) ≤
      (16900 : ℝ≥0∞) • ((P).conjugate.probability b).toMeasure.map g := by
    rw [← Measure.map_map T.continuous.measurable hf, map_toPhysical, map_toPhysical]
    apply hT.trans
    intro S
    exact mul_le_mul_of_nonneg_right hC zero_le
  obtain ⟨m, hm, hdom, _⟩ := exists_support_isometry_of_dominated_physical_rows (T ∘ f) g l
    (pos_of_ne_zero (NeZero.ne l)) (fun x y => by
      rw [Function.comp_apply, Function.comp_apply, T.isometry.dist_eq]
      exact dist_toPhysical e t p hd l a x y)
    (dist_toPhysical e t p hd l b) _ _ ((P).fullSupport a) (16900 : ℝ≥0∞) H
  exact ⟨m, hm, hdom⟩

include hd in
/-- Direct consequence for the original physical-kernel formulation. -/
theorem not_round_tangentAtInfinity_of_physical_heat_domination
    (h : HasPhysicalHeatDepthDomination e t p) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : HasRoundThreeCylinderSlices Q) : ¬ F.IsTangentFlowAtInfinity t (e t p) Q :=
  not_round_tangentAtInfinity_of_staticRowDomination 16900 (fun l _ => h.staticRow e t p hd l) hQ

end
end BryantBlueprint.SphericalEnd
