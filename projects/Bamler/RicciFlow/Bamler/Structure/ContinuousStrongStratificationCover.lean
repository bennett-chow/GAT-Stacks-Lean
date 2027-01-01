/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongStratificationCover
import RicciFlow.Topology.ContinuousNatBounds

/-! # Continuous coefficients for strong quantitative stratification covers -/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
namespace RicciFlow.Bamler.Structure

private def strongCoverTable (n i j : ℕ) : ℝ :=
  let θ := 1 / ((j : ℝ) + 2)
  strongStratificationCoverConstant n i θ + transportCoveringConstant n 1 1 1 1 / θ ^ (n + 2)

private theorem exists_continuous_strongCoverTable_bound (n : ℕ) :
    ∃ C : C(ℝ, ℝ), ∀ x, 0 < C x ∧ ∀ i j : ℕ,
      (i : ℝ) ≤ x → (j : ℝ) ≤ x → strongCoverTable n i j ≤ C x := by
  let a : ℕ → ℕ → ℝ := fun i j => |strongCoverTable n i j|
  have ha (i j : ℕ) : 0 ≤ a i j := abs_nonneg _
  let f : ℕ → ℝ := fun N =>
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), a i j
  obtain ⟨C, hC⟩ := Real.exists_continuous_pos_nat_bound f
  refine ⟨C, fun x => ⟨(hC x).1, fun i j hi hj => ?_⟩⟩
  let N := max i j
  have hiN : i ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
  have hjN : j ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  have hNx : (N : ℝ) ≤ x := by exact_mod_cast max_le hi hj
  have hinner : a i j ≤ ∑ k ∈ Finset.range (N + 1), a i k :=
    Finset.single_le_sum (fun k _ => ha i k) hjN
  have houter : (∑ k ∈ Finset.range (N + 1), a i k) ≤ f N :=
    Finset.single_le_sum (f := fun k : ℕ => ∑ l ∈ Finset.range (N + 1), a k l)
      (fun k _ => Finset.sum_nonneg (fun l _ => ha k l)) hiN
  exact (le_abs_self _).trans (hinner.trans (houter.trans ((hC x).2 N hNx)))

/-- A jointly continuous large covering coefficient, fixed before all geometry. -/
def continuousStrongStratificationCoverConstant (n : ℕ) : C(ℝ × Ioi (0 : ℝ), ℝ) :=
  let C := (exists_continuous_strongCoverTable_bound n).choose
  ⟨fun x => 1 + C (|x.1| + 1 / (x.2 : ℝ) + 4), by
    apply continuous_const.add
    apply C.continuous.comp
    exact (continuous_fst.abs.add (continuous_const.div
      (continuous_subtype_val.comp continuous_snd) (fun x => ne_of_gt x.2.property))).add
        continuous_const⟩

/-- The continuous coefficient dominates a fixed smaller-tolerance cover and
its complementary rough-cover bound at rounded numerical parameters. -/
theorem continuousStrongStratificationCoverConstant_spec
    (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 < continuousStrongStratificationCoverConstant n (Y, ⟨ε, hε⟩) ∧
      let i := Nat.ceil |Y|
      let j := Nat.ceil (1 / ε)
      let θ := 1 / ((j : ℝ) + 2)
      0 < θ ∧ θ < ε ∧ θ < 1 ∧ Y ≤ (i : ℝ) ∧
        strongStratificationCoverConstant n i θ +
            transportCoveringConstant n 1 1 1 1 / θ ^ (n + 2) ≤
          continuousStrongStratificationCoverConstant n (Y, ⟨ε, hε⟩) := by
  let C := (exists_continuous_strongCoverTable_bound n).choose
  let x := |Y| + 1 / ε + 4
  have hC := (exists_continuous_strongCoverTable_bound n).choose_spec x
  change 1 < 1 + C x ∧ _
  refine ⟨by linarith only [hC.1], ?_⟩
  dsimp only
  let i := Nat.ceil |Y|
  let j := Nat.ceil (1 / ε)
  let θ := 1 / ((j : ℝ) + 2)
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hden : 0 < (j : ℝ) + 2 := by positivity
  have hθ : 0 < θ := one_div_pos.mpr hden
  have hrec : 1 / ε ≤ (j : ℝ) := Nat.le_ceil _
  have hmul : 1 ≤ (j : ℝ) * ε := (div_le_iff₀ hε).mp hrec
  have hθε : θ < ε := (div_lt_iff₀ hden).mpr (by nlinarith only [hmul, hε])
  have hθ1 : θ < 1 := (div_lt_iff₀ hden).mpr (by linarith only [hj0])
  have hYi : Y ≤ (i : ℝ) := (le_abs_self Y).trans (Nat.le_ceil _)
  have hi : (i : ℝ) ≤ x := by
    have hh := Nat.ceil_lt_add_one (abs_nonneg Y)
    have hr := one_div_pos.mpr hε
    dsimp only [x, i]
    linarith only [hh, hr]
  have hj : (j : ℝ) ≤ x := by
    have hh := Nat.ceil_lt_add_one (one_div_pos.mpr hε).le
    have hy := abs_nonneg Y
    dsimp only [x, j]
    linarith only [hh, hy]
  refine ⟨hθ, hθε, hθ1, hYi, ?_⟩
  have ht := (hC.2 i j hi hj)
  change strongCoverTable n i j ≤ 1 + C x
  exact ht.trans (le_add_of_nonneg_left zero_le_one)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Cover the same strong stratum with a jointly continuous numerical coefficient. -/
theorem exists_finset_strong_stratum_cover_with_continuous_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b Y ε : ℝ} (k : ℕ) (o : M × ℝ) (R τ : ℝ≥0) (hR : 0 < (R : ℝ))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) ε)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K ε k
      ((τ : ℝ) * R) (ENNReal.ofReal (ε * R)) ∩ kernelParabolicBall hK o R)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ continuousStrongStratificationCoverConstant
        (Module.finrank ℝ E) (Y, ⟨ε, hε.1⟩) *
        (τ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (τ * R) := by
  let n := Module.finrank ℝ E
  let i := Nat.ceil |Y|
  let j := Nat.ceil (1 / ε)
  let θ := 1 / ((j : ℝ) + 2)
  let Cw := strongStratificationCoverConstant n i θ
  let Cr := transportCoveringConstant n 1 1 1 1
  let B := Cr / θ ^ (n + 2)
  have hc := continuousStrongStratificationCoverConstant_spec n Y hε.1
  obtain ⟨hθ, hθε, hθ1, hYi, hmajor⟩ := hc.2
  have hCw : 0 < Cw := strongStratificationCoverConstant_pos n i hθ
  have hCr : 0 < Cr := zero_lt_one.trans
    (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  have hB : 0 < B := div_pos hCr (pow_pos hθ _)
  have hτ1 : (τ : ℝ) ≤ 1 := (hτ.2.trans hε.2).le
  have htotal : 0 ≤ Cw + B := (add_pos hCw hB).le
  have hN' : -(i : ℝ) ≤ pointedNashEntropy S.base.metric K
      (o.2 - (R : ℝ) ^ 2) o.2 o.1 := (neg_le_neg hYi).trans hN
  have hfinish : (Cw + B) * (τ : ℝ) ^ (-(k : ℝ) - ε) ≤
      continuousStrongStratificationCoverConstant n (Y, ⟨ε, hε.1⟩) *
        (τ : ℝ) ^ (-(k : ℝ) - ε) :=
    mul_le_mul_of_nonneg_right hmajor (Real.rpow_nonneg τ.coe_nonneg _)
  by_cases hsmall : (τ : ℝ) < θ
  · have hQθ : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K θ k
        ((τ : ℝ) * R) (ENNReal.ofReal (θ * R)) ∩ kernelParabolicBall hK o R := by
      intro z hz
      refine ⟨⟨(hQ hz).1.1, ?_⟩, (hQ hz).2⟩
      intro s hs₁ hs₂
      have hsε := hs₂.trans_le (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hθε.le R.coe_nonneg))
      refine ⟨?_, ?_⟩
      · rintro ⟨hs, hw⟩
        exact ((hQ hz).1.2 s hs₁ hsε).1 ⟨hs.mono hθε.le hε.2, hw.mono hθ hθε.le⟩
      · rintro ⟨hs, hstatic, hw⟩
        exact ((hQ hz).1.2 s hs₁ hsε).2
          ⟨hs.mono hθε.le hε.2, hstatic.mono hθε.le hε.2, hw.mono hθ hθε.le⟩
    obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_scaleNormalized_strong_stratum_cover
      k o R τ hR ⟨hθ, hθ1⟩ ⟨hτ.1, hsmall⟩ hS hK hg hflow hcarrier Q hQθ hN' hao
    refine ⟨u, huQ, hcard.trans (le_trans ?_ hfinish), hcover⟩
    exact mul_le_mul (le_add_of_nonneg_right hB.le)
      (Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ1 (by linarith only [hθε]))
      (Real.rpow_nonneg τ.coe_nonneg _) htotal
  · have hθτ : θ ≤ τ := le_of_not_gt hsmall
    obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_kernelParabolicBall_subset_cover
      o R hR hS hK hg hflow hcarrier ⟨hτ.1, hτ1⟩ hao Q (fun _ hz => (hQ hz).2)
    refine ⟨u, huQ, hcard.trans (le_trans ?_ hfinish), hcover⟩
    have hp : 1 ≤ (τ : ℝ) ^ (-(k : ℝ) - ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ.1 hτ1
        (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
    calc
      Cr / (τ : ℝ) ^ (n + 2) ≤ B :=
        div_le_div_of_nonneg_left hCr.le (pow_pos hθ _)
          (pow_le_pow_left₀ hθ.le hθτ _)
      _ ≤ Cw + B := le_add_of_nonneg_left hCw.le
      _ ≤ (Cw + B) * (τ : ℝ) ^ (-(k : ℝ) - ε) :=
        le_mul_of_one_le_right htotal hp

end RicciFlow.Bamler.Structure
