/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyRescaledPhase
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpacetimeMomentRecovery
import RicciFlow.MeasureTheory.Integral.AffineTimeChange

/-! # Exact energy transport from the actual rescaled pointed support -/
noncomputable section
open Set Filter MeasureTheory Bamler Topology
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates X F) (hI : Iio (0 : ℝ) ⊆ I)
    (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l]
local notation "R" => F.rescaledPointedPair b p l

include hI in
/-- All strictly negative rescaled times exist if the physical source has
its entire strict past. Only its terminal pole time is removed. -/
theorem pointed_times_eq_negative (hb : (b : ℝ) ≤ 0) : (R).times = Iio (0:ℝ) := by
  have hpos : 0 < (l:ℝ)^2 := sq_pos_of_pos (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l)))
  ext s
  change (((s - -((l:ℝ)^2*b))/(l:ℝ)^2) ∈ I ∧ (s - -((l:ℝ)^2*b))/(l:ℝ)^2 < b) ↔ s < 0
  have h : (s - -((l:ℝ)^2*b))/(l:ℝ)^2 < b ↔ s < 0 := by
    rw [div_lt_iff₀ hpos]
    constructor <;> intro hs <;> linarith only [hs]
  exact ⟨fun hs => h.mp hs.2,fun hs => ⟨hI ((h.mpr hs).trans_le hb),h.mpr hs⟩⟩

include e in
/-- Nonnegative test moment using the actual two-time rescaled pointed
kernel. Outside its strictly earlier domain the extension is zero. -/
def pointedPastExtendedMean (r : (R).times) (q : (R).flow.Slice r) (U : X → ℝ) (s : ℝ) : ℝ≥0∞ := by
  classical
  exact if hs : s ∈ (R).times ∧ s < r then ∫⁻ y, ENNReal.ofReal (U (steadyPoint e b p l ⟨s,hs.1⟩ y))
    ∂((R).flow.kernel ⟨s,hs.1⟩ r hs.2.le q) else 0

/-- Change of variables for a Hessian-scale test. Its inverse metric scale
cancels exactly with the time change, retaining the true terminal row. -/
theorem lintegral_pointed_energy_eq (hb : (b : ℝ) ≤ 0) (r : (R).times) (q : (R).flow.Slice r)
    (U W : X → ℝ) (hU : Measurable U) (hW : ∀ x, W x = ((l : ℝ) ^ 2)⁻¹ * U x)
    {α β : ℝ} (hβ : β < r) :
    let T := fun s : ℝ => (b:ℝ) + s/(l:ℝ)^2
    let v := F.pointedPhysicalTime b p l r
    let v' : Iio (0:ℝ) :=
      ⟨v,(show (v:ℝ) < b from F.pointedPhysicalTime_lt_pole b p l r).trans_le hb⟩
    (∫⁻ s in Ioc α β, pointedPastExtendedMean F e b p l r q W s) =
      ∫⁻ s in Ioc (T α) (T β), pastExtendedMean (negativeCoordinates F e hI) v'
        (steadyPoint e b p l r q) U s := by
  let c := (l:ℝ)^2
  have hc : 0 < c := sq_pos_of_pos (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l)))
  let T := fun s : ℝ => (b:ℝ) + s/c
  have hT : StrictMono T := fun s t h => add_lt_add_right (div_lt_div_of_pos_right h hc) _
  let v := F.pointedPhysicalTime b p l r
  let v' : Iio (0:ℝ) := ⟨v,(show (v:ℝ) < b from F.pointedPhysicalTime_lt_pole b p l r).trans_le hb⟩
  let y := steadyPoint e b p l r q
  let A := pastExtendedMean (negativeCoordinates F e hI) v' y U
  have ht (s : (R).times) : (F.pointedPhysicalTime b p l s:ℝ) = T s := by
    change ((s:ℝ) - -(c*b))/c = b + (s:ℝ)/c
    field_simp [hc.ne']
    ring
  have hIoc : T ⁻¹' Ioc (T α) (T β) = Ioc α β := by
    ext s
    exact and_congr hT.lt_iff_lt hT.le_iff_le
  have hr0 : (r:ℝ) ∈ Iio (0:ℝ) := by
    rw [← pointed_times_eq_negative F hI b p l hb]
    exact r.property
  have hrow (s : ℝ) (hs : s ∈ Ioc α β) :
      pointedPastExtendedMean F e b p l r q W s = ENNReal.ofReal c⁻¹ * A (T s) := by
    have hsr := hs.2.trans_lt hβ
    have hsm : s ∈ (R).times := by
      rw [pointed_times_eq_negative F hI b p l hb]
      exact hsr.trans hr0
    let s' : (R).times := ⟨s,hsm⟩
    let u := F.pointedPhysicalTime b p l s'
    have huv : T s < v' := by change T s < v; rw [ht]; exact hT hsr
    let ν := (R).flow.kernel s' r hsr.le q
    let Y := steadyPoint e b p l s'
    have hY : Measurable Y :=
      (e u).symm.continuous.measurable.comp (F.measurable_pointedPhysicalPoint b p l s')
    have hmap := map_steadyPoint_kernel F e hI b p l (s := s') (t := r) hsr hb q
    rw [pointedPastExtendedMean,dite_eq_left ⟨hsm,hsr⟩]
    change (∫⁻ x, ENNReal.ofReal (W (Y x)) ∂ν) = _
    have hw' (z : X) : ENNReal.ofReal (W z) = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (U z) := by
      rw [hW]
      exact ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)
    simp_rw [hw']
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [← lintegral_map hU.ennreal_ofReal hY]
    change ∫⁻ x, ENNReal.ofReal (U x) ∂(ν.map Y) = A (T s)
    rw [hmap]
    change _ = pastExtendedMean (negativeCoordinates F e hI) v' y U (T s)
    rw [pastExtendedMean,dite_eq_left huv]
    have he : (⟨u,MetricFlow.parabolicPreTime_lt_iff.mpr hsr⟩ : Iio (v':ℝ)) =
        ⟨T s,huv⟩ := Subtype.ext (ht s')
    rw [he]
  change (∫⁻ s in Ioc α β, pointedPastExtendedMean F e b p l r q W s) =
    ∫⁻ s in Ioc (T α) (T β), A s
  rw [← lintegral_affine_preimage A (Ioc (T α) (T β)) hc b]
  change _ = ∫⁻ s in T ⁻¹' Ioc (T α) (T β), ENNReal.ofReal c⁻¹ * A (T s)
  rw [hIoc]
  apply setLIntegral_congr_fun measurableSet_Ioc hrow

/-- A reciprocal elapsed-time estimate becomes a bound proportional to the
square of the blowdown length scale on every strict-past rescaled slab. -/
theorem lintegral_pointed_energy_le_of_physical (hb : (b : ℝ) ≤ 0)
    (r : (R).times) (q : (R).flow.Slice r) (U W : X → ℝ) (hU : Measurable U)
    (hW : ∀ x, W x = ((l : ℝ) ^ 2)⁻¹ * U x)
    (hbound : ∀ (t : Iio (0 : ℝ)) (x : X) {a d : ℝ}, a ≤ d → d < t →
      (∫⁻ s in Ioc a d, pastExtendedMean (negativeCoordinates F e hI) t x U s) ≤
        ENNReal.ofReal (2 / ((t : ℝ) - d))) {α β : ℝ} (hab : α ≤ β) (hβ : β < r) :
    (∫⁻ s in Ioc α β, pointedPastExtendedMean F e b p l r q W s) ≤
      ENNReal.ofReal (2*(l:ℝ)^2 / ((r:ℝ)-β)) := by
  let c := (l:ℝ)^2
  have hc : 0 < c := sq_pos_of_pos (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l)))
  let T := fun s : ℝ => (b:ℝ) + s/c
  have hT : StrictMono T := fun s t h => add_lt_add_right (div_lt_div_of_pos_right h hc) _
  let v := F.pointedPhysicalTime b p l r
  let v' : Iio (0:ℝ) := ⟨v,(show (v:ℝ) < b from F.pointedPhysicalTime_lt_pole b p l r).trans_le hb⟩
  have hv : (v':ℝ) = T r := by
    change ((r:ℝ) - -(c*b))/c = (b:ℝ) + (r:ℝ)/c
    field_simp [hc.ne']
    ring
  rw [lintegral_pointed_energy_eq F e hI b p l hb r q U W hU hW hβ]
  apply (hbound v' _ (hT.monotone hab) (show T β < v' from hv ▸ hT hβ)).trans_eq
  congr 1
  change 2/((v':ℝ)-T β) = 2*c/((r:ℝ)-β)
  rw [hv]
  dsimp only [T]
  rw [add_sub_add_left_eq_sub,← sub_div,div_div_eq_mul_div]

/-- An ordinary scalar upper bound on a transition row has the same
physical-to-rescaled time conversion, without a time integral. -/
theorem integral_pointed_test_le_of_physical (hb : (b : ℝ) ≤ 0)
    {s t : (R).times} (hst : s < t) (q : (R).flow.Slice t) (U : X → ℝ) (hU : Measurable U)
    (hbound : ∀ (w : Iio (0 : ℝ)) (v : Iio (w : ℝ)) (x : X),
      (∫ z, U z ∂(backwardProbabilityIn (negativeCoordinates F e hI) w x v : Measure X)) ≤
        2 / ((w : ℝ) - v)) :
    (∫ y, U (steadyPoint e b p l s y) ∂((R).flow.kernel s t hst.le q)) ≤
      2*(l:ℝ)^2/((t:ℝ)-s) := by
  let a := F.pointedPhysicalTime b p l s
  let d := F.pointedPhysicalTime b p l t
  let d' : Iio (0:ℝ) := ⟨d,(show (d:ℝ) < b from F.pointedPhysicalTime_lt_pole b p l t).trans_le hb⟩
  let a' : Iio (d':ℝ) := ⟨a,MetricFlow.parabolicPreTime_lt_iff.mpr hst⟩
  have hm : Measurable (steadyPoint e b p l s) :=
    (e a).symm.continuous.measurable.comp (F.measurable_pointedPhysicalPoint b p l s)
  rw [← integral_map hm.aemeasurable hU.aestronglyMeasurable,
    map_steadyPoint_kernel F e hI b p l hst hb q]
  apply (hbound d' a' _).trans_eq
  have htime : (d':ℝ)-a' = ((t:ℝ)-s)/(l:ℝ)^2 := by
    change ((↑t - -((l:ℝ)^2*b))/(l:ℝ)^2 - (↑s - -((l:ℝ)^2*b))/(l:ℝ)^2) = _
    ring
  rw [htime,div_div_eq_mul_div]

end BryantBlueprint.SphericalEnd
