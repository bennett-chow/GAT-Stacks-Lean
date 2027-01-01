/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ConcaveResolvent

/-! # A symmetric upper difference survives one elliptic step

There are three actual solutions. The central input need not equal
the average of its neighbors. The argument uses the central solution
shifted by a constant and requires no fourth solution.
-/

open Filter Set

namespace MeasureTheory.SolvesExponentialStep

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P S : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {τ μ : Measure X} [SigmaFinite τ]
  [μ.IsOpenPosMeasure] {n : ℕ} {C : RegularMassChart X Y n}
  {u v w a b c : X → ℝ} {h B : ℝ}

/-- The outer solutions have the regular volume law. Compare their
mean with the central solution shifted by half the excess. -/
theorem symmetric_regular (su : SolvesExponentialStep P m μ h a u)
    (sv : SolvesExponentialStep P m μ h b v) (sw : SolvesExponentialStep P m μ h c w)
    (hm : IsLocalFixedMass P m) (hh : 0 < h) (volume : C.HasVolumeClass τ P S m)
    (hu : u ∈ S) (hv : v ∈ S) (ha : Measurable a) (hb : Measurable b)
    (up : ∀ x, a x + b x - 2 * c x ≤ B) :
    ∀ x, u x + v x - 2 * w x ≤ B := by
  have center := sw.add_const hm (B / 2)
  have sign : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have total : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have comp := hm.le_of_exponential
    (volume.subset (volume.combine u hu v hv (1 / 2) (1 / 2) sign sign total))
    center.1 hh ((measurable_const.mul ha).add (measurable_const.mul hb))
    (Eventually.of_forall fun x => by
      change 1 / 2 * a x + 1 / 2 * b x ≤ c x + B / 2
      linarith [up x])
    (su.mixed_barrier sv hm volume hu hv ha hb sign sign total) center.2.le
  intro x
  have bound : 1 / 2 * u x + 1 / 2 * v x ≤ w x + B / 2 := comp x
  linarith

/-- Recover the two outer solutions separately from shorter
equations. Each input and each output error costs at most ε,
and the final excess is obtained by letting ε tend to zero. -/
theorem symmetric_of_short (su : SolvesExponentialStep P m μ h a u)
    (sv : SolvesExponentialStep P m μ h b v) (sw : SolvesExponentialStep P m μ h c w)
    (hm : IsLocalFixedMass P m) (hh : 0 < h) (bd : IsBoundedClass P)
    (volume : C.HasVolumeClass τ P S m) (ha : Measurable a) (hb : Measurable b)
    (ua : HasShortSolutions P m μ h a (fun _ _ z => z ∈ S))
    (vb : HasShortSolutions P m μ h b (fun _ _ z => z ∈ S))
    (up : ∀ x, a x + b x - 2 * c x ≤ B) :
    ∀ x, u x + v x - 2 * w x ≤ B := by
  intro x
  by_contra! gap
  let ε := (u x + v x - 2 * w x - B) / 5
  have he : 0 < ε := div_pos (sub_pos.mpr gap) (by norm_num)
  obtain ⟨a', u', ca, ea, sa, _, _, _, _, _, hu⟩ := ua.recover hm bd hh he
  obtain ⟨b', v', cb, eb, sb, _, _, _, _, _, hv⟩ := vb.recover hm bd hh he
  have perturbed : ∀ y, a' y + b' y - 2 * c y ≤ B + 2 * ε :=
    fun y => by linarith [(abs_le.mp (ea y)).2, (abs_le.mp (eb y)).2, up y]
  have upper := sa.symmetric_regular sb sw hm hh volume hu hv ca.measurable cb.measurable
    perturbed x
  have cu := sa.abs_sub_le su hm hh ca.measurable ha (Eventually.of_forall ea) x
  have cv := sb.abs_sub_le sv hm hh cb.measurable hb (Eventually.of_forall eb) x
  have cost : u x + v x - 2 * w x ≤ B + 4 * ε :=
    by linarith [(abs_le.mp cu).1, (abs_le.mp cv).1]
  unfold ε at cost
  linarith

end MeasureTheory.SolvesExponentialStep
