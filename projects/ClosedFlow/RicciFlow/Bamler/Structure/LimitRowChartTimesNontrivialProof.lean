/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitBaseChangeRicciChildren
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Bamler.MetricFlow.NaturalTopology

/-! # Child K3: nonempty regular charts of a limit have a second time

Proof of the frozen `LimitRowChartTimesNontrivialStatement`
(`CentredLimitBaseChangeRicciChildren.lean`), Bamler II Definition 3.32 (natural topology) and
Definition 3.24 / Proposition 3.25 (H-centres).

The generic statement `RegularChart.exists_ne_time_of_isHConcentrated`: in an `H`-concentrated
metric flow over `I`, a regular chart `c` with a point `q` at a chart time `s` such that every
time `≤ s` lies in `I` has a chart time `t ≠ s`.

*Proof.* The image of `c` is open in the natural topology (condition (2)), so it contains the
parabolic ball `P(x; r)` of `x = c(q, s)` for some `r > 0`. Put `δ = r² / (H + 1)` and let `z`
be an `H`-centre of `x` on the slice at time `s - δ` (`exists_isHCenter`). With base time
`s - r²`, `W₁`-monotonicity along the kernels
(`wassersteinOnePrimal_kernel_mono_of_terminal_times`) and the `H`-centre bound give
`d_{W₁}(ν_{x; s-r²}, ν_{z; s-r²}) ≤ d_{W₁}(ν_{x; s-δ}, δ_z) ≤ √(H δ) < r`,
so `(s - δ, z) ∈ P(x; r)` lies in the chart image, at the chart time `s - δ ≠ s`.

The frozen statement follows: for a limit-row slab limit, `R.times = Iic 0` and `R.flow` is
`Hₙ`-concentrated (`CompactnessBounds.concentrated`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

open _root_.Bamler.MetricFlow in
/-- The equal-time kernel is the point mass (any universe). -/
theorem kernelProbability_self_u {I : Set ℝ} (F : MetricFlow.{u} I) (r : I) (h : r ≤ r)
    (x : F.Slice r) :
    F.kernelProbability r r h x = (Measure.dirac x).toProbabilityMeasure := by
  apply Subtype.ext
  change F.kernel r r h x = Measure.dirac x
  rw [F.kernel_refl r, ProbabilityTheory.Kernel.id_apply]

open _root_.Bamler.MetricFlow in
/-- **Regular charts of a concentrated flow have a second time.** In an `H`-concentrated metric
flow over `I`, a regular chart with a point at a chart time `s`, all of whose earlier times lie
in `I`, has a chart time `t ≠ s`. -/
theorem RegularChart.exists_ne_time_of_isHConcentrated {I : Set ℝ} {F : MetricFlow.{u} I}
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times)
    (hI : ∀ t ≤ s, t ∈ I) (q : c.Carrier) : ∃ t ∈ c.times, t ≠ s := by
  set x : F.SpaceTime := c.toSpaceTime (q, ⟨s, hs⟩)
  have hx : (x.time : ℝ) = s := rfl
  obtain ⟨r, hr, hball⟩ :=
    (F.isOpen_natural_iff _).1 c.isOpen_range_toSpaceTime x ⟨(q, ⟨s, hs⟩), rfl⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set δ : ℝ := (r : ℝ) ^ 2 / ((H : ℝ) + 1) with hδdef
  have hH : (0 : ℝ) ≤ H := H.2
  have hδ : 0 < δ := by positivity
  have hδr : δ ≤ (r : ℝ) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  have hHδ : (H : ℝ) * δ < (r : ℝ) ^ 2 := by
    rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hr']
  have hr2 : ((r ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 := NNReal.coe_pow r 2
  have hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I := hI _ (by rw [hx, hr2]; nlinarith)
  let τ : I := ⟨s - δ, hI _ (by linarith)⟩
  let b : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have hbτ : b ≤ τ := by
    change (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s - δ
    rw [hx, hr2]
    linarith
  have hτx : τ ≤ x.time := by
    change s - δ ≤ (x.time : ℝ)
    rw [hx]
    linarith
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF τ x.time hτx x.point
  have hy : (⟨τ, z⟩ : F.SpaceTime) ∈ F.parabolicBall x r hb := by
    refine ⟨hbτ, ?_, ?_⟩
    · change s - δ ≤ (x.time : ℝ) + (r ^ 2 : ℝ≥0)
      rw [hx, hr2]
      nlinarith
    · refine (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b τ x.time τ hbτ hτx le_rfl
        x.point z).trans_lt ?_
      rw [kernelProbability_self_u, wassersteinOnePrimal_comm]
      refine (F.wassersteinOnePrimal_le_of_isHCenter τ x.time hτx hz).trans_lt ?_
      have htime : (x.time : ℝ) - (τ : ℝ) = δ := by
        change (x.time : ℝ) - (s - δ) = δ
        rw [hx]
        ring
      rw [htime, ENNReal.ofReal_lt_iff_lt_toReal (Real.sqrt_nonneg _) ENNReal.coe_ne_top,
        ENNReal.coe_toReal]
      rw [Real.sqrt_lt' hr']
      exact hHδ
  obtain ⟨⟨q', t'⟩, hyq⟩ := hball r hr le_rfl hb hy
  refine ⟨t', t'.2, ?_⟩
  have ht' : (t' : ℝ) = s - δ := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hyq
  rw [ht']
  linarith

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child K3, proved.** A nonempty regular chart of a limit-row slab limit at a time `s < 0`
has a second chart time. -/
theorem limitRowChartTimesNontrivial : LimitRowChartTimesNontrivialStatement.{u} E := by
  intro _ Y Z φ R C hlim c s hs _ hne
  obtain ⟨q⟩ := hne
  have hT : R.times = Iic 0 := hlim.2.1
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hs0 : s ∈ R.times := c.times_subset hs
  refine RegularChart.exists_ne_time_of_isHConcentrated hconc c hs (fun t ht => ?_) q
  rw [hT] at hs0 ⊢
  exact mem_Iic.2 (ht.trans hs0)

end RicciFlow.Bamler.Structure
