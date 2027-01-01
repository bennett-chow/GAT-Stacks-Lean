/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartSliceEngine
import RicciFlow.Bamler.MetricFlow.SupportApproximation
import RicciFlow.Bamler.MetricFlow.PointRepresentationKernel
import RicciFlow.Bamler.MetricFlow.KernelTimeTransfer
import RicciFlow.Bamler.MetricFlow.NaturalTopology
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # Chart times of a limit-row limit are a neighbourhood below the top

Proof of child 1 of `limitRowSliceEngine_of_children`, `LimitRowChartTimesNhdStatement E`.

For a nonempty regular chart `c` of the limit flow and a chart time `s < 0`, pick
`x = c(y₀, s)`. The chart image is open in the natural topology, so some two-sided ball
`P*(x; r)` lies in it. The limit flow is `H`-concentrated (`CompactnessBounds.concentrated`):
an `H`-center of `x` at a slightly earlier time lies in `P*(x; r)`
(`wassersteinOnePrimal_kernel_le_of_isHCenter`), and, by full support of `ν^∞_s` and the
reproduction formula, some point at a slightly later time has its backward kernel close to
`δ_x` (`ConjugateHeatFlow.eventually_exists_kernel_close_of_mem_support`), hence lies in
`P*(x; r)` (`wassersteinOnePrimal_kernel_le_dirac_intermediate`). Both points are chart
points, so `c.times` contains times on both sides of `s`; it is an interval, and
`R.times = Iic 0` is a neighbourhood of `s`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An interval containing points on both sides of `s` is a neighbourhood of `s`. -/
theorem mem_nhds_of_ordConnected_of_lt_of_lt {S : Set ℝ} (hS : S.OrdConnected) {s a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (has : a < s) (hsb : s < b) : S ∈ 𝓝 s :=
  Filter.mem_of_superset (Icc_mem_nhds has hsb) (hS.out ha hb)

/-- **Child 1 of the limit-row slice engine.** -/
theorem limitRowChartTimesNhd : LimitRowChartTimesNhdStatement.{u} E := by
  intro _ Y Z _ φ R C hZ c s hs hs0 hne
  obtain ⟨y₀⟩ := hne
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ τ : ℝ, τ ≤ 0 → τ ∈ R.times := fun τ h => by rw [hR]; exact h
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  set H : ℝ≥0 := bamlerHn (Module.finrank ℝ E)
  let f : c.Carrier × c.times → R.flow.SpaceTime := fun p =>
    ⟨⟨p.2, c.times_subset p.2.2⟩, c.slice p.2 p.1⟩
  have hU : IsOpen (range f) := c.isOpenEmbedding.isOpen_range
  let x : R.flow.SpaceTime := f (y₀, ⟨s, hs⟩)
  have hxt : (x.time : ℝ) = s := rfl
  obtain ⟨r, hr, hball⟩ := (isOpen_natural_iff R.flow (range f)).mp hU x ⟨_, rfl⟩
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hbase : (x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ R.times := by
    apply hmem; push_cast; rw [hxt]; linarith
  have hP := hball r hr le_rfl hbase
  -- every point of the ball is a chart point, so its time is a chart time
  have htime : ∀ w ∈ R.flow.parabolicBall x r hbase, (w.time : ℝ) ∈ c.times := by
    intro w hw
    obtain ⟨p, hp⟩ := hP hw
    rw [← hp]
    exact p.2.2
  have hr' : (0 : ℝ) < r := hr
  -- an earlier chart time
  obtain ⟨a, ha, has⟩ : ∃ a ∈ c.times, a < s := by
    set δ : ℝ := (r : ℝ) ^ 2 / (2 * ((H : ℝ) + 1)) with hδ
    have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
    have hδ0 : 0 < δ := by positivity
    have hδr : δ ≤ (r : ℝ) ^ 2 := by
      rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
    have hHδ : (H : ℝ) * δ < (r : ℝ) ^ 2 := by
      rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    let τ : R.times := ⟨s - δ, hmem _ (by linarith)⟩
    have hτt : τ ≤ x.time := by
      change s - δ ≤ (x.time : ℝ); rw [hxt]; linarith
    obtain ⟨z, hz⟩ := R.flow.exists_isHCenter hH τ x.time hτt x.point
    have hw : (⟨τ, z⟩ : R.flow.SpaceTime) ∈ R.flow.parabolicBall x r hbase := by
      have hy : (⟨(x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hbase⟩ : R.times) ≤ τ := by
        change (x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ s - δ
        push_cast; rw [hxt]; linarith
      refine ⟨hy, ?_, ?_⟩
      · change s - δ ≤ (x.time : ℝ) + ((r ^ 2 : ℝ≥0) : ℝ)
        push_cast; rw [hxt]; linarith
      · refine (R.flow.wassersteinOnePrimal_kernel_le_of_isHCenter _ τ x.time hy hτt hz
          z).trans_lt ?_
        rw [edist_self, add_zero, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff hr']
        rw [Real.sqrt_lt' hr']
        change (H : ℝ) * ((x.time : ℝ) - (s - δ)) < _
        rw [hxt]; convert hHδ using 2; ring
    exact ⟨s - δ, htime _ hw, by linarith⟩
  -- a later chart time
  obtain ⟨b, hb, hsb⟩ : ∃ b ∈ c.times, s < b := by
    set δ : ℝ := min ((r : ℝ) ^ 2) (-s) with hδ
    have hδ0 : 0 < δ := lt_min hr2 (by linarith)
    have hδr : δ ≤ (r : ℝ) ^ 2 := min_le_left _ _
    have hδs : δ ≤ -s := min_le_right _ _
    have hq : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
    let t : ℕ → R.times := fun n => ⟨s + δ * (1 / ((n : ℝ) + 1)), hmem _ (by
      nlinarith [hq n])⟩
    have hbefore : ∀ n, x.time ≤ t n := fun n => by
      change (x.time : ℝ) ≤ s + δ * (1 / ((n : ℝ) + 1)); rw [hxt]; nlinarith [hq n]
    have ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (x.time : ℝ)) := by
      rw [hxt]
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ).const_add s
      rw [mul_zero, add_zero] at h2
      exact h2
    have hx : x.point ∈ (R.conjugate.probability x.time : Measure (R.flow.Slice x.time)).support
      := by rw [R.fullSupport]; trivial
    obtain ⟨n, y, hy⟩ := (ConjugateHeatFlow.eventually_exists_kernel_close_of_mem_support
      R.flow hH R.conjugate t atTop x.time hbefore ht x.point hx (r : ℝ) hr').exists
    have hw : (⟨t n, y⟩ : R.flow.SpaceTime) ∈ R.flow.parabolicBall x r hbase := by
      have hbx : (⟨(x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hbase⟩ : R.times) ≤ x.time := by
        change (x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ x.time
        push_cast; linarith
      refine ⟨hbx.trans (hbefore n), ?_, ?_⟩
      · change s + δ * (1 / ((n : ℝ) + 1)) ≤ (x.time : ℝ) + ((r ^ 2 : ℝ≥0) : ℝ)
        push_cast; rw [hxt]; nlinarith [hq n]
      · refine (R.flow.wassersteinOnePrimal_kernel_le_dirac_intermediate _ x.time (t n) hbx
          (hbefore n) x.point y).trans_lt ?_
        rw [wassersteinOnePrimal_comm, ← ENNReal.ofReal_coe_nnreal]
        exact hy
    refine ⟨_, htime _ hw, ?_⟩
    change s < s + δ * (1 / ((n : ℝ) + 1)); nlinarith [hq n]
  exact mem_nhdsWithin_of_mem_nhds
    (mem_nhds_of_ordConnected_of_lt_of_lt c.ordConnected_times ha hb has hsb)

end RicciFlow.Bamler.Structure
