/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowLimitSingularCover
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite

/-! # The free singular cover of a bad-row limit from the sublevel cover of `r̃_Rm`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. The child
`BadRowLimitSingularFreeCoverGen` of `BadRowLimitSingularCover.lean` is reduced to the
source form of `Prop_cover_sublevel_tdrrm` (line 4931) at `Δ = 1` (line 5893), together
with `𝒮 ⊆ 𝒮* = {r̃_Rm = 0}` (`Lem_tdrrm`(b), line 4747, and Claim `Cl_rrm_conv_pt`(a),
line 4797), as used in the proof of `Thm_SS_dimension_bound_limit`(a) (line 5014).

## The child

* `BadRowLimitSublevelRadiusCoverGen E n` — on an `𝔽`-limit of bad rows there is a
  function `ρ` (the source's `r̃_Rm`) vanishing on the singular part below the top, such
  that for all `A, T ≥ 0` and `η > 0` and small `r`, the set
  `{ρ ≤ r} ∩ P*(x_∞; A, -T)` (times `< 0`) is covered by at most `C₀ r^{-n-2+1-η}`
  neighbourhoods `P*(x'_j; r)` with centres in the same set.

## What is proved

* `badRowLimitSingularFreeCoverGen_of_children`: the band `[u, v]` is exhausted by the
  pieces `U A = P*(x_∞; A, -u) ∩ {t ∈ [u, v]}`, `A ∈ ℕ`, since `W₁` between kernels of
  an `H`-concentrated flow is finite (`kernelProbability_wassersteinOnePrimal_ne_top`);
  each piece's singular part lies in `{ρ ≤ r} ∩ P*(x_∞; A, -u)`, and `η = 1/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (`Prop_cover_sublevel_tdrrm`, line 4931, at `Δ = 1`, line 5893, with
`𝒮 ⊆ 𝒮* = {r̃_Rm = 0}`, `Lem_tdrrm`(b), line 4747, and `Cl_rrm_conv_pt`(a), line 4797).**
On an `𝔽`-limit of bad rows with tolerances tending to zero there is a function `ρ`
(the source's `r̃_Rm`, the limit of the row curvature radii after a further subsequence,
which does not change the limit) that vanishes on the singular part at times `< 0`, and
such that for every `A, T ≥ 0`, `η > 0` and small `r`, the sublevel set
`{ρ ≤ r} ∩ P*(x_∞; A, -T)` below the top is covered by at most `C₀ r^{-n-2+1-η}`
neighbourhoods `P*(x'_j; r)` centred in that set. -/
def BadRowLimitSublevelRadiusCoverGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∃ ρ : R.flow.SpaceTime → ℝ≥0∞,
        (∀ z ∈ R.flow.singularPart, (z.time : ℝ) < 0 → ρ z = 0) ∧
        ∀ (h0 : (0 : ℝ) ∈ R.times) (pinf : R.flow.Slice ⟨0, h0⟩) (A Tm : ℝ≥0) (η : ℝ),
          0 < η →
          ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
            ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
            ∀ hbase : (0 : ℝ) - (Tm : ℝ) ∈ R.times,
              let V : Set R.flow.SpaceTime :=
                {z | (z.time : ℝ) < 0 ∧ ρ z ≤ (r : ℝ≥0∞)} ∩
                  R.flow.parabolicNeighborhood ⟨⟨0, h0⟩, pinf⟩ A Tm 0 hbase
              ∃ c : Finset R.flow.SpaceTime, (c : Set _) ⊆ V ∧
                (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + ((1 : ℕ) : ℝ) - η) ∧
                ∀ z ∈ V, ∃ q ∈ c, ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
                  z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq

/-- **The free singular cover over the sublevel cover.** Exhaust the band `[u, v]` by
`P*(x_∞; A, -u)`, `A ∈ ℕ` (finite `W₁` from `H`-concentration), and cover the singular
part of each piece by the sublevel cover of `ρ` with `η = 1/2`. -/
theorem badRowLimitSingularFreeCoverGen_of_children {n : ℕ}
    (hsub : BadRowLimitSublevelRadiusCoverGen.{u} E n) :
    BadRowLimitSingularFreeCoverGen.{u} E n := by
  intro _ hdim Y X hlim φ R C hL u v huv hv
  have hRt : R.times = Iic 0 := hL.2.1
  have hH := (hL.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  obtain ⟨ρ, hsing, hcov⟩ := hsub hdim Y X hlim φ R C hL
  have hle0 : ∀ x : ℝ, x ∈ R.times → x ≤ 0 := fun x hx => by
    rw [hRt] at hx
    exact hx
  have h0 : (0 : ℝ) ∈ R.times := by
    rw [hRt]
    exact Set.mem_Iic.mpr le_rfl
  obtain ⟨pinf⟩ := R.nonempty_slice ⟨0, h0⟩
  have hu0 : (0 : ℝ) ≤ -u := by linarith
  let Tm : ℝ≥0 := ⟨-u, hu0⟩
  have hbase : (0 : ℝ) - (Tm : ℝ) ∈ R.times := by
    rw [hRt]
    change (0 : ℝ) - -u ≤ 0
    linarith
  let pole : R.flow.SpaceTime := ⟨⟨0, h0⟩, pinf⟩
  let U : ℕ → Set R.flow.SpaceTime := fun A =>
    {z | (z.time : ℝ) ∈ Icc u v} ∩
      R.flow.parabolicNeighborhood pole (A : ℝ≥0) Tm 0 hbase
  refine ⟨U, fun A z hz => hz.1, ?_, fun A => ?_⟩
  · intro z _ hzt
    have hle : (⟨(0 : ℝ) - (Tm : ℝ), hbase⟩ : R.times) ≤ z.time := by
      change (0 : ℝ) - -u ≤ (z.time : ℝ)
      linarith [hzt.1]
    have hfin := R.flow.kernelProbability_wassersteinOnePrimal_ne_top hH
      ⟨(0 : ℝ) - (Tm : ℝ), hbase⟩ pole.time z.time
      (show ((0 : ℝ) - (Tm : ℝ)) ≤ 0 from sub_le_self _ Tm.coe_nonneg) hle pinf z.point
    obtain ⟨A, hA⟩ := ENNReal.exists_nat_gt hfin
    refine ⟨A, hzt, hle, ?_, ?_⟩
    · have hz0 : (z.time : ℝ) ≤ 0 := hle0 _ z.time.2
      change (z.time : ℝ) ≤ 0 + ((0 : ℝ≥0) : ℝ)
      simpa using hz0
    · simpa using hA
  · obtain ⟨r₀, C₀, hr₀, hC₀, hc⟩ := hcov h0 pinf (A : ℝ≥0) Tm (1 / 2) (by norm_num)
    refine ⟨r₀, C₀, 1 / 2, hr₀, hC₀, by norm_num, by norm_num, fun r hr => ?_⟩
    obtain ⟨c, _, hcard, hcp⟩ := hc r hr hbase
    refine ⟨c, hcard, fun z hzU hzS => ?_⟩
    refine hcp z ⟨⟨?_, ?_⟩, hzU.2⟩
    · exact lt_of_le_of_lt hzU.1.2 hv
    · rw [hsing z hzS (lt_of_le_of_lt hzU.1.2 hv)]
      exact bot_le

end RicciFlow.Bamler.Structure
