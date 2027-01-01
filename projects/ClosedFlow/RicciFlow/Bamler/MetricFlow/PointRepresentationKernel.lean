/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient
/-! # Single-flow kernel estimates for representing points as limits
The estimates on one H-concentrated metric flow used in the proof of journal Theorem 6.19:
backward kernels from a later point and an intermediate point are compared through an H-center
of the later point; a terminal ball of positive mass forces half of its mass into a doubled ball
around an H-center (journal (6.27), via Lemma 3.26 and reproduction); a positive kernel mass
selects a terminal point; and Lemma 3.26 bounds the distance from an H-center to any ball of
large enough kernel mass.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Metric
open scoped ENNReal NNReal
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- The equal-time transition probability is the Dirac probability, for any proof of the
order relation. -/
private theorem kernelProbability_refl (F : MetricFlow.{u} I) (t : I) (h : t ≤ t)
    (x : F.Slice t) : F.kernelProbability t t h x = (Measure.dirac x).toProbabilityMeasure := by
  apply Subtype.ext
  change F.kernel t t h x = Measure.dirac x
  rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]

/-- At every earlier time, the backward kernels of a later point `x` and of an intermediate
point `y` are no farther apart in primal transport than the kernel of `x` at the intermediate
time is from the Dirac mass at `y`. -/
theorem wassersteinOnePrimal_kernel_le_dirac (F : MetricFlow.{u} I) (s r T : I) (hsr : s ≤ r)
    (hrT : r ≤ T) (x : F.Slice T) (y : F.Slice r) :
    wassersteinOnePrimal (F.kernelProbability s T (hsr.trans hrT) x)
        (F.kernelProbability s r hsr y) ≤
      wassersteinOnePrimal (F.kernelProbability r T hrT x)
        (Measure.dirac y).toProbabilityMeasure := by
  have hle : ∀ q ∈ I ∩ Iic (r : ℝ), q ≤ (T : ℝ) := fun q hq =>
    hq.2.trans (show (r : ℝ) ≤ T from hrT)
  have h := ConjugateHeatFlow.wassersteinOnePrimal_le
    (F.restrict (show I ∩ Iic (r : ℝ) ⊆ I from inter_subset_left))
    (kernelFlowFrom F T x inter_subset_left hle) (F.conjugateHeatKernel r y)
    ⟨s, s.2, mem_Iic.mpr hsr⟩ ⟨r, r.2, mem_Iic.mpr le_rfl⟩ hsr
  calc wassersteinOnePrimal (F.kernelProbability s T (hsr.trans hrT) x)
        (F.kernelProbability s r hsr y)
      ≤ wassersteinOnePrimal (F.kernelProbability r T hrT x)
          (F.kernelProbability r r le_rfl y) := h
    _ = _ := by rw [kernelProbability_refl]

/-- Comparing through an H-center `z` of `x` at the intermediate time: at every earlier time the
backward kernels of `x` and of an intermediate point `y` are within `√(H (T - r))` plus the
distance from `z` to `y`. -/
theorem wassersteinOnePrimal_kernel_le_of_isHCenter (F : MetricFlow.{u} I) {H : NNReal}
    (s r T : I) (hsr : s ≤ r) (hrT : r ≤ T) {x : F.Slice T} {z : F.Slice r}
    (hz : F.IsHCenter H r T hrT x z) (y : F.Slice r) :
    wassersteinOnePrimal (F.kernelProbability s T (hsr.trans hrT) x)
        (F.kernelProbability s r hsr y) ≤
      ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((T : ℝ) - (r : ℝ)))) + edist z y := by
  refine (F.wassersteinOnePrimal_kernel_le_dirac s r T hsr hrT x y).trans ?_
  calc wassersteinOnePrimal (F.kernelProbability r T hrT x)
        (Measure.dirac y).toProbabilityMeasure
      ≤ wassersteinOnePrimal (F.kernelProbability r T hrT x)
          (Measure.dirac z).toProbabilityMeasure +
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          (Measure.dirac y).toProbabilityMeasure := wassersteinOnePrimal_triangle _ _ _
    _ ≤ _ := by
      rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac_dirac_of_borel]
      gcongr
      exact F.wassersteinOnePrimal_le_of_isHCenter r T hrT hz

/-- Journal (6.27): if `y` is an H-center of `x` with `2 √(H Δ) + √(2 H Δ) ≤ r`, then every
point of the open `r`-ball around `x` sends at least half of its kernel mass into the open
`2r`-ball around `y`; by reproduction, the conjugate heat flow puts at least half of its terminal
mass of the `r`-ball around `x` into the `2r`-ball around `y`. -/
theorem inv_two_mul_measure_ball_le_of_isHCenter (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) (ν : F.ConjugateHeatFlow) (s T : I) (hsT : s ≤ T)
    {x : F.Slice T} {y : F.Slice s} (hy : F.IsHCenter H s T hsT x y) {r : ℝ}
    (hr : 2 * Real.sqrt ((H : ℝ) * ((T : ℝ) - (s : ℝ))) +
      Real.sqrt (2 * ((H : ℝ) * ((T : ℝ) - (s : ℝ)))) ≤ r) :
    2⁻¹ * (ν.probability T : Measure (F.Slice T)) (ball x r) ≤
      (ν.probability s : Measure (F.Slice s)) (ball y (2 * r)) := by
  set q := Real.sqrt ((H : ℝ) * ((T : ℝ) - (s : ℝ))) with hq
  rw [ν.reproduction s T hsT, Measure.bind_apply measurableSet_ball
    (F.kernel s T hsT).aemeasurable, ← lintegral_indicator_const measurableSet_ball]
  refine lintegral_mono fun x' => ?_
  by_cases hx' : x' ∈ ball x r
  · rw [indicator_of_mem hx']
    obtain ⟨y', hy'⟩ := F.exists_isHCenter hF s T hsT x'
    have hd : edist y' y ≤ ENNReal.ofReal q + (ENNReal.ofReal (dist x' x) + ENNReal.ofReal q) := by
      rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
      calc wassersteinOnePrimal (Measure.dirac y').toProbabilityMeasure
            (Measure.dirac y).toProbabilityMeasure
          ≤ wassersteinOnePrimal (Measure.dirac y').toProbabilityMeasure
              (F.kernelProbability s T hsT x') +
            (wassersteinOnePrimal (F.kernelProbability s T hsT x')
              (F.kernelProbability s T hsT x) +
            wassersteinOnePrimal (F.kernelProbability s T hsT x)
              (Measure.dirac y).toProbabilityMeasure) :=
            (wassersteinOnePrimal_triangle _ _ _).trans
              (add_le_add_right (wassersteinOnePrimal_triangle _ _ _) _)
        _ ≤ _ := by
          rw [wassersteinOnePrimal_comm (F.kernelProbability s T hsT x), ← edist_dist]
          gcongr
          · exact F.wassersteinOnePrimal_le_of_isHCenter s T hsT hy'
          · exact F.wassersteinOnePrimal_kernel_le_edist s T hsT x' x
          · exact F.wassersteinOnePrimal_le_of_isHCenter s T hsT hy
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg hq0,
      ← ENNReal.ofReal_add hq0 (add_nonneg dist_nonneg hq0),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hq0 (add_nonneg dist_nonneg hq0))] at hd
    have hxx : dist x' x < r := hx'
    have hsub : closedBall y' (Real.sqrt (2 * ((H : ℝ) * ((T : ℝ) - (s : ℝ))))) ⊆
        ball y (2 * r) := by
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball]
      calc dist w y ≤ dist w y' + dist y' y := dist_triangle _ _ _
        _ < 2 * r := by linarith
    calc (2⁻¹ : ℝ≥0∞) = 1 - (ENNReal.ofReal 2)⁻¹ := by
          rw [ENNReal.ofReal_ofNat, ENNReal.one_sub_inv_two]
      _ ≤ F.kernel s T hsT x' (closedBall y' (Real.sqrt (2 * ((H : ℝ) *
            ((T : ℝ) - (s : ℝ)))))) :=
          F.one_sub_inv_le_kernel_closedBall_of_isHCenter s T hsT hy' two_pos
      _ ≤ _ := measure_mono hsub
  · rw [indicator_of_notMem hx']
    exact bot_le

/-- Selection by reproduction: if the conjugate heat flow gives a measurable set more than `c` of
mass at an earlier time, some terminal point gives it more than `c` of kernel mass. -/
theorem exists_lt_kernel_apply (F : MetricFlow.{u} I) (ν : F.ConjugateHeatFlow) (s T : I)
    (hsT : s ≤ T) {B : Set (F.Slice s)} (hB : MeasurableSet B) {c : ℝ≥0∞}
    (h : c < (ν.probability s : Measure (F.Slice s)) B) : ∃ x, c < F.kernel s T hsT x B := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  rw [ν.reproduction s T hsT, Measure.bind_apply hB (F.kernel s T hsT).aemeasurable] at h
  refine absurd h (not_lt.mpr ?_)
  calc ∫⁻ x, F.kernel s T hsT x B ∂(ν.probability T : Measure (F.Slice T))
      ≤ ∫⁻ _, c ∂(ν.probability T : Measure (F.Slice T)) := lintegral_mono hcon
    _ = c := by simp

/-- Lemma 3.26 against a ball of large kernel mass: if the kernel of `x` gives the open
`ρ`-ball around `y` more than `A⁻¹` of mass, then every H-center of `x` is within
`ρ + √(A H Δ)` of `y`. -/
theorem dist_lt_of_isHCenter_of_inv_lt (F : MetricFlow.{u} I) {H : NNReal} (s T : I)
    (hsT : s ≤ T) {x : F.Slice T} {z y : F.Slice s} (hz : F.IsHCenter H s T hsT x z) {A ρ : ℝ}
    (hA : 0 < A) (hmass : (ENNReal.ofReal A)⁻¹ < F.kernel s T hsT x (ball y ρ)) :
    dist z y < ρ + Real.sqrt (A * ((H : ℝ) * ((T : ℝ) - (s : ℝ)))) := by
  set R := Real.sqrt (A * ((H : ℝ) * ((T : ℝ) - (s : ℝ))))
  have h1 := F.one_sub_inv_le_kernel_closedBall_of_isHCenter s T hsT hz hA
  by_contra hcon
  have hdisj : Disjoint (closedBall z R) (ball y ρ) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    rw [mem_closedBall] at hw
    rw [mem_ball] at hw'
    apply hcon
    calc dist z y ≤ dist z w + dist w y := dist_triangle _ _ _
      _ < ρ + R := by rw [dist_comm] at hw; linarith
  have hle1 : F.kernel s T hsT x (closedBall z R ∪ ball y ρ) ≤ 1 := prob_le_one
  rw [measure_union hdisj measurableSet_ball] at hle1
  have ha1 : (ENNReal.ofReal A)⁻¹ < 1 := hmass.trans_le prob_le_one
  have : 1 < F.kernel s T hsT x (closedBall z R) + F.kernel s T hsT x (ball y ρ) :=
    calc (1 : ℝ≥0∞) = (1 - (ENNReal.ofReal A)⁻¹) + (ENNReal.ofReal A)⁻¹ :=
          (tsub_add_cancel_of_le ha1.le).symm
      _ < (1 - (ENNReal.ofReal A)⁻¹) + F.kernel s T hsT x (ball y ρ) :=
          ENNReal.add_lt_add_left (ENNReal.sub_ne_top ENNReal.one_ne_top) hmass
      _ ≤ _ := by gcongr
  exact absurd hle1 (not_le.mpr this)
end Bamler.MetricFlow
