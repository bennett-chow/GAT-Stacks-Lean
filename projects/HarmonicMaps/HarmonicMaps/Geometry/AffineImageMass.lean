/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SharpSphericalImage
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Local and all-ball mass bounds for actual affine-plane images

A proper C1 map has finite spherical image mass on compact target sets.
An upper and inverse Lipschitz bound on the source plane give a rough mass
bound on every ambient ball, including centers outside the image and rank zero.
These are direct image estimates; no desired mass bound is an input.
Source: working2026-10-26-v79, Chapter6, finite-image mass lemmas.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace AffineSubspace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The proper C1 image of an affine plane has finite spherical mass on
compact target sets. Injectivity is not needed for this upper bound. The
exponent is the actual dimension of the source plane, including rank zero. -/
theorem sphericalHausdorffMeasure_image_inter_lt_top_of_contDiff_of_isProperMap
    (P : AffineSubspace ℝ E) [Nonempty P] {f : E → F}
    (hf : ContDiff ℝ 1 f) (hp : IsProperMap f) {K : Set F}
    (hK : IsCompact K) :
    (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P.direction) : Measure F)
      ((f '' (P : Set E)) ∩ K) < ∞ := by
  classical
  let a : P := Classical.choice inferInstance
  let G : P.direction → F := fun v => f ((a : E) + (v : E))
  have hG : ContDiff ℝ 1 G :=
    hf.comp (contDiff_const.add P.direction.subtypeL.contDiff)
  obtain ⟨R, hR, hpre⟩ := (hp.isCompact_preimage hK).isBounded.subset_ball_lt
    0 (a : E)
  obtain ⟨C, hLip⟩ := hG.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : P.direction) R) (isCompact_closedBall _ _)
  have hcover : (f '' (P : Set E)) ∩ K ⊆ G '' ball (0 : P.direction) R := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
    let v : P.direction := ⟨z - (a : E), P.vsub_mem_direction hz a.property⟩
    refine ⟨v, ?_, ?_⟩
    · apply mem_ball.mpr
      rw [dist_zero_right]
      change ‖z - (a : E)‖ < R
      simpa only [mem_ball, dist_eq_norm] using hpre hzK
    · change f ((a : E) + (z - (a : E))) = f z
      congr 1
      abel
  have hbound := (hLip.mono ball_subset_closedBall).sphericalHausdorffMeasure_image_le
  apply ((measure_mono hcover).trans hbound).trans_lt
  rw [Measure.sphericalHausdorffMeasure_ball (0 : P.direction) hR]
  finiteness

end AffineSubspace

end

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace AffineSubspace

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- A Lipschitz image of a finite-dimensional affine plane, with a positive
inverse distance constant on that plane, has a rough all-ball spherical mass
bound. The center may be off the image. No image-mass or measurability premise
is needed; empty planes and rank zero are included. -/
theorem sphericalHausdorffMeasure_image_inter_ball_le_of_lipschitz_antilipschitz
    (P : AffineSubspace ℝ E) [FiniteDimensional ℝ P.direction]
    {f : E → F} {K C : ℝ≥0} (hC : 0 < C)
    (hf : LipschitzOnWith K f (P : Set E))
    (hi : AntilipschitzWith C (fun p : P => f (p : E)))
    (x : F) {r : ℝ} (hr : 0 < r) :
    (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P.direction) : Measure F)
      ((f '' (P : Set E)) ∩ ball x r) ≤
        ((2 * K * C : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P.direction *
          ENNReal.ofReal r ^ Module.finrank ℝ P.direction := by
  classical
  rcases ((f '' (P : Set E)) ∩ ball x r).eq_empty_or_nonempty with he | he
  · rw [he, measure_empty]
    exact zero_le
  obtain ⟨y, ⟨a, ha, rfl⟩, hay⟩ := he
  let G : P.direction → F := fun v => f (a + (v : E))
  have hmem (v : P.direction) : a + (v : E) ∈ P := by
    rw [add_comm]
    exact P.vadd_mem_of_mem_direction v.property ha
  have hG : LipschitzWith K G := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    have h := hf.dist_le_mul _ (hmem v) _ (hmem w)
    simpa only [G, dist_add_left, Subtype.dist_eq] using h
  have hcover : (f '' (P : Set E)) ∩ ball x r ⊆
      G '' ball (0 : P.direction) (2 * (C : ℝ) * r) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzball⟩
    let v : P.direction := ⟨z - a, P.vsub_mem_direction hz ha⟩
    have heq : a + (v : E) = z := by
      dsimp only [v]
      abel
    refine ⟨v, ?_, ?_⟩
    · have hp := hi.le_mul_dist ⟨z, hz⟩ ⟨a, ha⟩
      have htwo : dist (f z) (f a) < 2 * r := by
        have hz' : dist (f z) x < r := hzball
        have ha' : dist (f a) x < r := hay
        have htri := dist_triangle_right (f z) (f a) x
        linarith only [hz', ha', htri]
      have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
      have hdist : dist z a < 2 * (C : ℝ) * r := by
        calc
          dist z a ≤ (C : ℝ) * dist (f z) (f a) := hp
          _ < (C : ℝ) * (2 * r) := mul_lt_mul_of_pos_left htwo hC'
          _ = _ := by ring
      rw [mem_ball, dist_zero_right]
      change ‖z - a‖ < 2 * (C : ℝ) * r
      simpa only [dist_eq_norm] using hdist
    · simp only [G, heq]
  have hR : 0 < 2 * (C : ℝ) * r := by
    have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
    positivity
  calc
    _ ≤ (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P.direction) : Measure F)
        (G '' ball (0 : P.direction) (2 * (C : ℝ) * r)) := measure_mono hcover
    _ ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ P.direction *
        (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P.direction) :
          Measure P.direction) (ball 0 (2 * (C : ℝ) * r)) :=
      hG.lipschitzOnWith.sphericalHausdorffMeasure_image_le
    _ = (K : ℝ≥0∞) ^ Module.finrank ℝ P.direction *
        ENNReal.ofReal (2 * (C : ℝ) * r) ^ Module.finrank ℝ P.direction := by
      rw [Measure.sphericalHausdorffMeasure_ball _ hR]
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (C : ℝ)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_mul, ENNReal.coe_ofNat, mul_pow]
      simp only [mul_comm, mul_left_comm]

end AffineSubspace

end
