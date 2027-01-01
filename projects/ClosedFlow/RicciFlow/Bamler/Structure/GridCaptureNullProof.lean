/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RadialEscapeNullSplit

/-! # Box 2.18, (Dn-3): the grid capture count

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, behind l.770. Proof of the generic tube
count `GridCaptureNullStatement` (`Box218RadialEscapeNullSplit.lean`), reused by (Db-2b) with
`k = 1` and by (HD-3P) with `k = 2`.

*Proof.* Fix `ε ∈ (0, 1/3]`, a cover `F` of `S ∩ K` by `ε`-balls and the relations `Ψ_j`,
`j < N`. For `x ∈ F` put `A_x = {y : ∃ s ∈ S ∩ K, d(s, x) < ε, d(ι y, s) < ε}`. If `A_x` is not
empty, pick `z ∈ S ∩ K` with `d(z, x) < ε`; then `ι(A_x) ⊆ B(z, 3ε)`, so `ν A_x ≤ κ (3ε)ⁿ`.
Every `a ∈ P` lies in `{a ∈ P : ∃ y ∈ A_x, Ψ_j a y}` for some `j < N`, `x ∈ F`, whence
`μ P ≤ N |F| C κ (3ε)ⁿ ≤ C · C₂ C₁ max(κ, 0) 3ⁿ ε^{n - k - d'}`, which tends to `0` as `ε → 0⁺`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **(Dn-3) Grid capture count.** `P` is null when every point of it is carried, by one of
`≲ ε^{-k}` volume-controlled relations, to within `ε` of a set `S ∩ K` of Minkowski dimension
`≤ d'`, with `d' + k < n` and ball volumes `≲ rⁿ` around `K`. -/
theorem gridCaptureNull : GridCaptureNullStatement := by
  intro Ω M X _ _ _ μ ν ι S K P n k d' C₁ C₂ κ C hC hdim hcover hball hcap
  set e : ℝ := (n : ℝ) - k - d' with he
  have he0 : 0 < e := by rw [he]; linarith
  set D : ℝ := C₂ * C₁ * (max κ 0 * 3 ^ n) with hD
  -- the bound at one scale `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 3 → μ P ≤ C * ENNReal.ofReal (D * ε ^ e) := by
    intro ε hε hε3
    have hε1 : ε ≤ 1 := by linarith
    obtain ⟨F, hFcard, hFcov⟩ := hcover ε hε hε1
    obtain ⟨N, hN, Ψ, hΨ, hP⟩ := hcap ε hε hε1
    set A : X → Set M := fun x => {y | ∃ s ∈ S ∩ K, dist s x < ε ∧ dist (ι y) s < ε} with hA
    have hAν : ∀ x, ν (A x) ≤ ENNReal.ofReal (κ * (3 * ε) ^ n) := by
      intro x
      by_cases hx : ∃ z ∈ S ∩ K, dist z x < ε
      · obtain ⟨z, hz, hzx⟩ := hx
        refine (measure_mono ?_).trans (hball z hz.2 (3 * ε) (by positivity) (by linarith))
        rintro y ⟨s, -, hsx, hys⟩
        rw [mem_preimage, mem_ball]
        have hxz : dist x z = dist z x := dist_comm x z
        linarith [dist_triangle4 (ι y) s x z]
      · have hAx : A x = ∅ := by
          ext y
          simp only [hA, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨s, hs, hsx, -⟩
          exact hx ⟨s, hs, hsx⟩
        rw [hAx, measure_empty]
        exact zero_le
    have hsub : P ⊆ ⋃ j ∈ Finset.range N, ⋃ x ∈ F, {a | a ∈ P ∧ ∃ y ∈ A x, Ψ j a y} := by
      intro a ha
      obtain ⟨j, hj, y, hy, s, hs, hys⟩ := hP a ha
      have hsF := hFcov hs
      simp only [mem_iUnion, mem_ball] at hsF
      obtain ⟨x, hx, hsx⟩ := hsF
      simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq]
      exact ⟨j, hj, x, hx, ha, y, ⟨s, hs, hsx, hys⟩, hy⟩
    have hbound : μ P ≤
        (N : ℝ≥0∞) * (F.card : ℝ≥0∞) * (C * ENNReal.ofReal (κ * (3 * ε) ^ n)) := by
      calc μ P ≤ μ (⋃ j ∈ Finset.range N, ⋃ x ∈ F, {a | a ∈ P ∧ ∃ y ∈ A x, Ψ j a y}) :=
            measure_mono hsub
        _ ≤ ∑ j ∈ Finset.range N, μ (⋃ x ∈ F, {a | a ∈ P ∧ ∃ y ∈ A x, Ψ j a y}) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.range N, ∑ x ∈ F, μ {a | a ∈ P ∧ ∃ y ∈ A x, Ψ j a y} := by
            gcongr with j hj
            exact measure_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.range N, ∑ x ∈ F, C * ENNReal.ofReal (κ * (3 * ε) ^ n) := by
            gcongr with j hj x hx
            exact (hΨ j (Finset.mem_range.1 hj) (A x)).trans (mul_le_mul_right (hAν x) C)
        _ = (N : ℝ≥0∞) * (F.card : ℝ≥0∞) * (C * ENNReal.ofReal (κ * (3 * ε) ^ n)) := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              nsmul_eq_mul, mul_assoc]
    have hpow : ε ^ e = ε ^ (-k) * ε ^ (-d') * ε ^ n := by
      rw [show e = -k + -d' + (n : ℝ) by rw [he]; ring, Real.rpow_add hε, Real.rpow_add hε,
        Real.rpow_natCast]
    have hNF : (N : ℝ) * F.card ≤ (C₂ * ε ^ (-k)) * (C₁ * ε ^ (-d')) :=
      mul_le_mul hN hFcard (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hN)
    have hreal : (N : ℝ) * F.card * (max κ 0 * (3 * ε) ^ n) ≤ D * ε ^ e := by
      calc (N : ℝ) * F.card * (max κ 0 * (3 * ε) ^ n)
          ≤ (C₂ * ε ^ (-k)) * (C₁ * ε ^ (-d')) * (max κ 0 * (3 * ε) ^ n) :=
            mul_le_mul_of_nonneg_right hNF (by positivity)
        _ = D * ε ^ e := by rw [hpow, hD, mul_pow]; ring
    refine hbound.trans ?_
    calc (N : ℝ≥0∞) * (F.card : ℝ≥0∞) * (C * ENNReal.ofReal (κ * (3 * ε) ^ n))
        ≤ (N : ℝ≥0∞) * (F.card : ℝ≥0∞) * (C * ENNReal.ofReal (max κ 0 * (3 * ε) ^ n)) :=
          mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) C) _
      _ = C * ENNReal.ofReal ((N : ℝ) * F.card * (max κ 0 * (3 * ε) ^ n)) := by
          rw [ENNReal.ofReal_mul (p := (N : ℝ) * F.card) (by positivity),
            ENNReal.ofReal_mul (p := (N : ℝ)) (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          ring
      _ ≤ C * ENNReal.ofReal (D * ε ^ e) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hreal) C
  -- the limit `ε → 0⁺`
  have hlim : Tendsto (fun ε : ℝ => C * ENNReal.ofReal (D * ε ^ e)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => D * ε ^ e) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 e (Or.inr he0.le)).tendsto).const_mul D
      rw [Real.zero_rpow he0.ne', mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0) (Or.inr hC)
    rwa [ENNReal.ofReal_zero, mul_zero] at h
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ P ≤ C * ENNReal.ofReal (D * ε ^ e) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with ε hε
    exact key ε hε.1 hε.2.le
  exact le_antisymm (ge_of_tendsto hlim hev) zero_le

end RicciFlow.Bamler.Structure
