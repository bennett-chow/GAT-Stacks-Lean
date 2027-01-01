/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SingularTimeProjection
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # Excluding metric singularities on a tangent slice with a line

Bamler III, Theorem 2.18 (via the static theorem, part (d)), bounds
the metric singular set. Here any local covering exponent below one suffices.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A 1-Lipschitz real coordinate maps a set admitting these finite ball
covers to a Lebesgue-null set, without any measurability hypothesis on it. -/
theorem coordinate_null_of_spatial_cover {X : Type*} [PseudoMetricSpace X]
    (p : X → ℝ) (hp : LipschitzWith 1 p) {S : Set X} {C d : ℝ} (hd : d < 1)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0))
    (Z : ℕ → Finset X) (hcov : ∀ n, S ⊆ ⋃ z ∈ Z n, closedBall z (r n))
    (hnum : ∀ n, ((Z n).card : ℝ) ≤ C * (r n) ^ (-d)) :
    volume (p '' S) = 0 := by
  classical
  let box := fun n z => Icc (p z - r n) (p z + r n)
  have hcov' (n : ℕ) : p '' S ⊆ ⋃ z ∈ Z n, box n z := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (hcov n hx)
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    have hd := (hp.dist_le_mul x z).trans_eq (one_mul (dist x z))
    rw [Real.dist_eq] at hd
    have hb := abs_le.mp (hd.trans hx')
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hm (n : ℕ) : volume (p '' S) ≤ ENNReal.ofReal ((2 * C) * (r n) ^ (1 - d)) := by
    calc
      _ ≤ volume (⋃ z ∈ Z n, box n z) := measure_mono (hcov' n)
      _ ≤ ∑ z ∈ Z n, volume (box n z) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (((Z n).card : ℝ) * (2 * r n)) := by
        have hb (z : X) : volume (box n z) = ENNReal.ofReal (2 * r n) := by
          dsimp only [box]
          rw [Real.volume_Icc]
          congr 1
          ring
        simp [hb, nsmul_eq_mul, ENNReal.ofReal_mul]
      _ ≤ ENNReal.ofReal ((C * (r n)^(-d)) * (2 * r n)) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hnum n) (mul_nonneg (by norm_num) (hr n).le))
      _ = _ := by
        rw [show (1 : ℝ) - d = -d + 1 by ring, Real.rpow_add (hr n), Real.rpow_one]
        congr 1
        ring
  have hpow : Tendsto (fun n => (r n)^((1 : ℝ) - d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by linarith : (1 : ℝ) - d ≠ 0)] using
      (Real.continuous_rpow_const (by linarith : 0 ≤ (1 : ℝ) - d)).continuousAt.tendsto.comp hlim
  have hbound : Tendsto (fun n => ENNReal.ofReal ((2 * C) * (r n)^(1-d))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpow.const_mul (2 * C))
  exact le_antisymm (ge_of_tendsto' hbound hm) zero_le

/-- A countable bounded exhaustion by sets of spatial Minkowski dimension
below one precludes a singular set invariant under translations of a genuine
Euclidean product line. It is enough to test each orbit on the unit interval. -/
theorem tangent_singular_set_empty_of_product_covers
    {Y : Type*} [PseudoMetricSpace Y] {S : Set (WithLp 2 (Y × ℝ))}
    (A : ℕ → Set (WithLp 2 (Y × ℝ))) (hex : S ⊆ ⋃ k, A k)
    (htranslate : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, WithLp.toLp 2 (z.ofLp.1, t) ∈ S)
    (hcover : ∀ k, ∃ C d : ℝ, d < 1 ∧ ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
      Tendsto r atTop (𝓝 0) ∧ ∃ Z : ℕ → Finset (WithLp 2 (Y × ℝ)),
        (∀ n, A k ⊆ ⋃ z ∈ Z n, closedBall z (r n)) ∧
          ∀ n, ((Z n).card : ℝ) ≤ C * (r n) ^ (-d)) :
    S = ∅ := by
  let p := fun z : WithLp 2 (Y × ℝ) => z.ofLp.2
  have hp : LipschitzWith 1 p := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [p, WithLp.snd, NNReal.coe_one, one_mul] using WithLp.dist_snd_le x y
  have hnull (k : ℕ) : volume (p '' A k) = 0 := by
    obtain ⟨C,d,hd,r,hr,hl,Z,hz,hn⟩ := hcover k
    exact coordinate_null_of_spatial_cover p hp hd hr hl Z hz hn
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hsub : Icc (0 : ℝ) 1 ⊆ ⋃ k, p '' A k := by
    intro t ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hex (htranslate z hz t ht))
    exact mem_iUnion.mpr ⟨k, _, hk, rfl⟩
  have hl := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [measure_iUnion_null hnull, Real.volume_Icc] at hl
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).not_ge hl

end RicciFlow.VolumeDichotomy
