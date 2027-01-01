/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeChartGerms

/-! # Ordinary two-point kernels on coincident original characteristic germs

The two germ equalities are supplied by native characteristic uniqueness.
Both physical clocks are then composed with the same scale parameter.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Equality of the actual earlier and terminal-pole spacetime germs transfers
the ordinary kernel germ between two pairs of original regular charts. The
outer chart supplies the terminal pole, and the inner chart the earlier point. -/
theorem closedRegularChart_two_point_kernel_germ_transfer {I : Set ℝ}
    (F : MetricFlow.{u} I) (A B C D : F.RegularChart)
    (γ : ℝ → A.Carrier) (η : ℝ → B.Carrier)
    (γ' : ℝ → C.Carrier) (η' : ℝ → D.Carrier) {s t r : ℝ}
    (earlier : ∀ᶠ q in 𝓝 (r * s), ∃ (ha : q ∈ A.times) (hc : q ∈ C.times),
      A.toSpaceTime (γ q, ⟨q, ha⟩) = C.toSpaceTime (γ' q, ⟨q, hc⟩))
    (pole : ∀ᶠ q in 𝓝 (r * t), ∃ (hb : q ∈ B.times) (hd : q ∈ D.times),
      B.toSpaceTime (η q, ⟨q, hb⟩) = D.toSpaceTime (η' q, ⟨q, hd⟩)) :
    (fun q => B.chartValue (fun p => A.chartValue (F.regularPartHeatKernel p)
      (q*s) (γ (q*s))) (q*t) (η (q*t))) =ᶠ[𝓝 r]
      (fun q => D.chartValue (fun p => C.chartValue (F.regularPartHeatKernel p)
        (q*s) (γ' (q*s))) (q*t) (η' (q*t))) := by
  have src : Tendsto (fun q : ℝ => q*s) (𝓝 r) (𝓝 (r*s)) :=
    (continuous_id.mul_const s).continuousAt
  have dst : Tendsto (fun q : ℝ => q*t) (𝓝 r) (𝓝 (r*t)) :=
    (continuous_id.mul_const t).continuousAt
  filter_upwards [src.eventually earlier, dst.eventually pole] with q first second
  obtain ⟨ha, hc, sameEarlier⟩ := first
  obtain ⟨hb, hd, samePole⟩ := second
  simp only [RegularChart.chartValue, dite_eq_left ha, dite_eq_left hb,
    dite_eq_left hc, dite_eq_left hd]
  rw [sameEarlier, samePole]

end RicciFlow.VolumeDichotomy
