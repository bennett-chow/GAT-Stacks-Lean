/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.LocalLipschitzApproximation
import RicciFlow.Analysis.Manifold.CountableCompactPartition
import RicciFlow.Analysis.Manifold.PartitionDerivative
import DifferentialGeometry.Geometry.Metric.CompactDerivative
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Global smooth approximation with intrinsic derivative control

Countably many local approximants are glued using errors chosen after the
partition derivative bounds, with a summable total error budget.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Topology ContDiff NNReal ENNReal BigOperators

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Global uniform smooth approximation with arbitrarily small derivative loss. -/
theorem exists_contMDiff_approximation_of_lipschitz
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ h ∧ (∀ x, |h x - f x| < ε) ∧
      ∀ x (v : TangentSpace I x),
        |(show ℝ from mfderiv I 𝓘(ℝ) h x v)| ≤
          (L + ε) * Real.sqrt (g.inner x v v) := by
  classical
  have hn : {k : ℝ | k ^ 2 * L < L + ε / 2} ∈ 𝓝 (1 : ℝ) := by
    exact (show ContinuousAt (fun k : ℝ => k ^ 2 * L) 1 by fun_prop).preimage_mem_nhds
      (Iio_mem_nhds (show 1 ^ 2 * (L : ℝ) < L + ε / 2 by nlinarith))
  obtain ⟨r, hr, hrmem⟩ := Metric.mem_nhds_iff.mp hn
  let κ : ℝ≥0 := ⟨1 + r / 2, by linarith⟩
  have hκ : (1 : ℝ) < κ := by change 1 < 1 + r / 2; linarith
  have hκbound : (κ : ℝ) ^ 2 * L < L + ε / 2 := by
    apply hrmem
    change dist (1 + r / 2) 1 < r
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  choose U hU hpU happ using fun p : M =>
    exists_local_contMDiff_approximation_of_lipschitz g hf hκ p
  obtain ⟨S, hSc, ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_countable_compactSupport_subordinate_chartAt I U
      (fun p => (hU p).mem_nhds (hpU p))
  choose C hC using fun i : S => exists_metric_mfderiv_bound_of_hasCompactSupport g
    ((ρ i).contMDiff.of_le (by simp)) (hρ i).1
  obtain ⟨w, hw, c, hsumw, hc⟩ := hSc.exists_pos_hasSum_le (half_pos hε)
  let δ : S → ℝ≥0 := fun i =>
    ⟨w i / ((C i : ℝ) + 1), div_nonneg (hw i).le (by positivity)⟩
  have hδpos (i : S) : 0 < (δ i : ℝ) := div_pos (hw i) (by positivity)
  have hsum (t : Finset S) : (∑ i ∈ t, (δ i : ℝ) * C i) ≤ ε / 2 := by
    calc
      _ ≤ ∑ i ∈ t, w i := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ (δ i : ℝ) * ((C i : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (δ i).coe_nonneg
          _ = w i := div_mul_cancel₀ _ (by positivity)
      _ ≤ c := sum_le_hasSum t (fun i _ => (hw i).le) hsumw
      _ ≤ ε / 2 := hc
  have hδle (i : S) : (δ i : ℝ) ≤ ε / 2 := by
    have hi : w i ≤ c := by
      simpa only [Finset.sum_singleton] using
        sum_le_hasSum ({i} : Finset S) (fun j _ => (hw j).le) hsumw
    exact (div_le_self (hw i).le (by linarith [(C i).coe_nonneg])).trans (hi.trans hc)
  choose F hFs hFerr hFbound using fun i : S => happ i (δ i) (hδpos i)
  have hFat (i : S) (x : M) (hx : x ∈ tsupport (ρ i)) :
      ContMDiffAt I 𝓘(ℝ) ∞ (F i) x :=
    (hFs i x ((hρ i).2 hx).1).contMDiffAt ((hU i).mem_nhds ((hρ i).2 hx).1)
  let h : M → ℝ := fun x => ∑ᶠ i, ρ i x * F i x
  have hs : ContMDiff I 𝓘(ℝ) ∞ h := by
    simpa only [smul_eq_mul] using ρ.contMDiff_finsum_smul hFat
  refine ⟨h, hs, ?_, ?_⟩
  · intro x
    let t := ρ.fintsupport x
    have heq : h x = ∑ i ∈ t, ρ i x * F i x := by
      apply finsum_eq_sum_of_support_subset
      intro i hi
      apply (ρ.mem_fintsupport_iff x i).2
      apply subset_tsupport (ρ i)
      intro hz
      exact hi (by change ρ i x * F i x = 0; rw [hz, zero_mul])
    have hone : (∑ i ∈ t, ρ i x) = 1 :=
      ρ.sum_finsupport' x (mem_univ x) (ρ.finsupport_subset_fintsupport x)
    have hrewrite : (∑ i ∈ t, ρ i x * F i x) - f x =
        ∑ i ∈ t, ρ i x * (F i x - f x) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul]
    rw [heq, hrewrite]
    calc
      _ ≤ ∑ i ∈ t, |ρ i x * (F i x - f x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ t, ρ i x * (ε / 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (ρ.nonneg i x)]
        exact mul_le_mul_of_nonneg_left
          ((hFerr i x ((hρ i).2 ((ρ.mem_fintsupport_iff x i).1 hi)).1).le.trans
            (hδle i)) (ρ.nonneg i x)
      _ = ε / 2 := by rw [← Finset.sum_mul, hone, one_mul]
      _ < ε := half_lt_self hε
  · intro x v
    let R : ℝ≥0 := ⟨Real.sqrt (g.inner x v v), Real.sqrt_nonneg _⟩
    have hb := ρ.abs_mfderiv_finsum_mul_le (by simp) (fun i hi =>
      (hFat i x hi).mdifferentiableAt (by simp)) (f x) v
      ((κ : ℝ) ^ 2 * L * R) δ (fun i => C i * R)
      (fun i _ => by
        have hi := hC i x v
        change ‖(show ℝ from mfderiv I 𝓘(ℝ) (ρ i) x v)‖ ≤ _ at hi
        rw [Real.norm_eq_abs] at hi
        calc
          _ ≤ (C i : ℝ) * Real.sqrt (g.inner x v v) := hi
          _ = _ := rfl)
      (fun i hi => (hFerr i x ((hρ i).2 hi).1).le)
      (fun i hi => hFbound i x ((hρ i).2 hi).1 v)
    apply hb.trans
    simp only [NNReal.coe_mul]
    calc
      (κ : ℝ) ^ 2 * L * R + ∑ i ∈ ρ.fintsupport x, (δ i : ℝ) * ((C i : ℝ) * R) =
          ((κ : ℝ) ^ 2 * L + ∑ i ∈ ρ.fintsupport x, (δ i : ℝ) * C i) * R := by
        simp only [← mul_assoc, ← Finset.sum_mul]
        ring
      _ ≤ ((κ : ℝ) ^ 2 * L + ε / 2) * R :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (hsum _)) R.coe_nonneg
      _ ≤ (L + ε) * R := mul_le_mul_of_nonneg_right (by linarith) R.coe_nonneg

end DifferentialGeometry.Geometry
