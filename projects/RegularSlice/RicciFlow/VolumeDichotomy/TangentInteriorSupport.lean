/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PublishedTangentGeometry
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness

/-! Actual old clocks, kernels and full intrinsic supports on an interior
ancient rebase of a fully defined metric-flow pair. The full support is derived
from the ORIGINAL distinguished probability; no terminal product is used. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The actual original time of a full interior-rebased slice. -/
def closedLimitInteriorTime {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h) (s : Iic (0 : ℝ)) : Q.times :=
  ⟨b+s,by rw [hfull]; change b+(s : ℝ) ≤ h; linarith [show (s : ℝ) ≤ 0 from s.property]⟩

@[simp] theorem closedLimitInteriorTime_coe {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h) (s : Iic (0 : ℝ)) :
    (closedLimitInteriorTime Q hfull hb s : ℝ) = b+s := rfl

/-- The interior-rebased kernel is the actual original kernel at b+s,b+t. -/
theorem closedLimitInteriorPast_kernel_original {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h) (s t : Iic (0 : ℝ)) (hst : s ≤ t)
    (x : (closedLimitInteriorPast Q hfull hb).Slice t) :
    (closedLimitInteriorPast Q hfull hb).kernel s t hst x =
      Q.flow.kernel (closedLimitInteriorTime Q hfull hb s)
        (closedLimitInteriorTime Q hfull hb t)
        (show closedLimitInteriorTime Q hfull hb s ≤ closedLimitInteriorTime Q hfull hb t from
          by change b+(s : ℝ) ≤ b+(t : ℝ); linarith [show (s : ℝ) ≤ t from hst]) x := rfl

/-- Every interior-rebased intrinsic support is the full ORIGINAL slice.
Before zero this follows from original full-support kernel laws; at zero it
is the greatest-time convention on the full spatial slice. -/
theorem closedLimitInteriorPast_sliceSupport_eq_univ {h b : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (s : Iic (0 : ℝ)) : (closedLimitInteriorPast Q hfull hb).sliceSupport s = univ := by
  let G := closedLimitInteriorPast Q hfull hb
  by_cases hs : (s : ℝ) < 0
  · have hs' : s < (⟨0,by simp⟩ : Iic (0 : ℝ)) := hs
    rw [G.sliceSupport_eq_kernel_support s ⟨0,by simp⟩ hs' z,
      closedLimitInteriorPast_kernel_original Q hfull hb]
    have hold : closedLimitInteriorTime Q hfull hb s <
        closedLimitInteriorTime Q hfull hb ⟨0,by simp⟩ := by
      change b+(s : ℝ) < b+0
      linarith
    exact (Q.flow.sliceSupport_eq_kernel_support _ _ hold z).symm.trans
      (Q.sliceSupport_eq_univ _)
  · have hs0 : (s : ℝ) = 0 := le_antisymm s.property (not_lt.mp hs)
    exact G.sliceSupport_eq_univ_of_greatest s (fun t => by
      change (t : ℝ) ≤ s
      rw [hs0]
      exact t.property)

end RicciFlow.VolumeDichotomy
