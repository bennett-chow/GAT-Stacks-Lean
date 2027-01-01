/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFullRowNashLimits
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyFromClosedRadii

/-! # Calibrating a proportional heat age at a regular point of the actual limit -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The pointed entropy on the original clock uses the actual ordinary kernel on the strict
past, with its entire transition measure. -/
theorem original_ambient_nash_eq_open_mean {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) (full : Q.times = Iic h)
    (z : (P.originalOpenPairs none).flow.SpaceTime) (s : (P.originalOpenPairs none).times)
    (st : (s : ℝ) < z.time) :
    ambientPointedNashBefore Q full (P.originalOpenPoint none z) ⟨s,st⟩ =
      (∫ y, -Real.log ((P.originalOpenPairs none).flow.regularPartHeatKernel z ⟨s,y⟩) -
        2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s))
        ∂(P.originalOpenPairs none).flow.kernel s z.time st.le z.point) - 2 := by
  simp_rw [P.original_open_kernel_eq full]
  rfl

/-- At a regular point of the ancient limit, choose one positive fraction of the time
before the singularity so that the original pointed Nash entropy at this age is close
to the Euclidean value. The fraction may be chosen below any prescribed upper bound. -/
theorem original_regular_anchor_proportional_nash
    {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (φ : (P.originalOpenPairs none).flow.RegularChart) (p : φ.Carrier) (t : φ.times)
    (ht : (t : ℝ) ∈ φ.openTimes) {δ ε : ℝ} (pos : 0 < δ) (ep : 0 < ε) :
    let z := φ.toSpaceTime (p,t)
    ∃ θ ∈ Ioo 0 δ, ∃ before : (1 + θ) * (t : ℝ) < t,
      -ε / 2 ≤ ambientPointedNashBefore Q full (P.originalOpenPoint none z)
        ⟨(1 + θ) * (t : ℝ),before⟩ := by
  intro z
  have neg : (t : ℝ) < 0 := (φ.times_subset t.2).1
  have dur : 0 < -(t : ℝ) := neg_pos.mpr neg
  obtain ⟨s,hs,hst,small,mean⟩ := Closing.original_regular_pole_exists_small_age_potential_mean
    P dim full pole conc h17 hthree φ p t ht (mul_pos pos dur) ep
  change s < (t : ℝ) at hst
  let θ := ((t : ℝ) - s) / -(t : ℝ)
  have scaled : (1 + θ) * (t : ℝ) = s := by
    dsimp only [θ]
    field_simp [neg.ne]
    ring
  have ref := P.original_ambient_nash_eq_open_mean full z ⟨s,φ.times_subset hs.1⟩ hst
  refine ⟨θ,⟨div_pos (sub_pos.mpr hst) dur,(div_lt_iff₀ dur).mpr small⟩,scaled ▸ hst,?_⟩
  let r : Iio ((P.originalOpenPoint none z).time : ℝ) := ⟨(1 + θ) * (t : ℝ),scaled ▸ hst⟩
  have eq : ambientPointedNashBefore Q full (P.originalOpenPoint none z) r =
      ambientPointedNashBefore Q full (P.originalOpenPoint none z) ⟨s,hst⟩ :=
    congrArg (ambientPointedNashBefore Q full (P.originalOpenPoint none z)) (Subtype.ext scaled)
  apply le_of_le_of_eq _ (eq.trans ref).symm
  have clock : ((φ.toSpaceTime (p,t)).time : ℝ) = (t : ℝ) := rfl
  simpa only [z,clock,dim,Nat.cast_ofNat,show (4 : ℝ) / 2 = 2 by norm_num] using mean

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
