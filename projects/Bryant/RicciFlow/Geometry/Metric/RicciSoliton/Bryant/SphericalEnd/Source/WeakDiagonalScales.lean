/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedScales

/-! # Regular time domains for a slow diagonal of the two rescalings

In a finite-time singularity model followed by a blow-down, the first length
scale tends to infinity and the second can tend to zero arbitrarily fast.
For each second-stage scale we can choose a first-stage index so that a
growing interval of recentered times still comes from the open regular
domain of the original closed flow. The diagonal carries every prescribed
approximation test that holds for arbitrarily large first-stage indices.
-/

open Set Filter Bamler
open scoped Topology NNReal
noncomputable section

namespace BryantBlueprint

/-- A zero-time singleton tangent with round negative slices is defined on
every time of the complete closed past. -/
theorem round_tangent_times_eq {I : Set ℝ} {P : MetricFlowPair I}
    {t : P.times} {p : P.flow.Slice t} {Q : MetricFlowPair (Iic (0 : ℝ))}
    (htan : P.IsTangentFlowAtInfinity t p Q) (hround : HasRoundThreeCylinderSlices Q) :
    Q.times = Iic (0 : ℝ) := by
  obtain ⟨d,hd,_,halong⟩ := htan
  obtain ⟨hzero,_⟩ := halong.1
  refine Subset.antisymm Q.subset fun u hu => ?_
  rcases lt_or_eq_of_le (show u ≤ 0 from hu) with h | rfl
  · obtain ⟨hmem,_⟩ := hround ⟨u,h⟩
    exact hmem
  · exact hzero

/-- The combined dilation can be made divergent while the rebased windows
`[-j,0]` lie strictly inside the original regular time domain. At stage `j`
the base time is shifted by `s j` in first-blow-up time units. The indices
can simultaneously satisfy stage-dependent spatial or correspondence tests
whenever these are available for arbitrarily large first-stage indices. -/
theorem exists_recentered_regular_diagonal {T : ℝ} {F : MetricFlow (Ico 0 T)}
    {Q : MetricFlowPair (Iio (0 : ℝ))} {t : ℕ → Ico 0 T}
    {p : ∀ n, F.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    (hl : Tendsto (fun n => (l n : ℝ)) atTop atTop)
    (hc : FConvergesOnCompactIntervals (fun n => F.rescaledPointedPair (t n) (p n) (l n)) Q)
    (d : ℕ → ℝ≥0) (hd : ∀ j, 0 < (d j : ℝ))
    (s : ℕ → ℝ) (hs : ∀ j, s j ≤ 0)
    (Test : ℕ → ℕ → Prop) (htest : ∀ j, ∃ᶠ n in atTop, Test j n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, Test j (k j)) ∧
      Tendsto (fun j => (d j : ℝ) * (l (k j) : ℝ)) atTop atTop ∧
      ∀ j : ℕ, ∀ u ∈ Icc (-(j : ℝ)) 0,
        (t (k j) : ℝ) + s j / (l (k j) : ℝ) ^ 2 +
          u / ((d j : ℝ) * (l (k j) : ℝ)) ^ 2 ∈ Ioo 0 T := by
  let Good (j n : ℕ) := Test j n ∧ (j : ℝ) ≤ (d j : ℝ) * (l n : ℝ) ∧
    ∀ u ∈ Icc (-(j : ℝ)) 0,
      (t n : ℝ) + s j / (l n : ℝ) ^ 2 +
        u / ((d j : ℝ) * (l n : ℝ)) ^ 2 ∈ Ioo 0 T
  have hgood (j : ℕ) : ∃ᶠ n in atTop, Good j n := by
    let K := (j : ℝ) / (d j : ℝ) ^ 2 - s j
    have hwin := eventually_preTime_mem_regular_of_FConverges hc K
    have hsize := hl.eventually_ge_atTop ((j : ℝ) / (d j : ℝ))
    apply (htest j).and_eventually (hsize.and hwin) |>.mono
    rintro n ⟨ht, hn, hw⟩
    refine ⟨ht, by simpa [mul_comm] using (div_le_iff₀ (hd j)).mp hn, ?_⟩
    intro u hu
    have hw' := hw (s j + u / (d j : ℝ) ^ 2) (by
      constructor
      · dsimp [K]
        rw [neg_sub, sub_eq_add_neg, ← neg_div]
        exact add_le_add_right (div_le_div_of_nonneg_right hu.1 (sq_nonneg _)) _
      · exact add_nonpos (hs j) (div_nonpos_of_nonpos_of_nonneg hu.2 (sq_nonneg _)))
    convert hw' using 1
    ring
  obtain ⟨k,hk,hgoodk⟩ := extraction_forall_of_frequently hgood
  exact ⟨k, hk, fun j => (hgoodk j).1,
    tendsto_atTop_mono (fun j => (hgoodk j).2.1) tendsto_natCast_atTop_atTop,
    fun j => (hgoodk j).2.2⟩

end BryantBlueprint
