/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicBallEnergy
import HarmonicMaps.Analysis.Calculus.QuadraticBallCutoff

/-!
# Near-center comparison of the actual intrinsic truncated energy

The comparison uses only
the metric triangle inequality and the original weak-gradient density. No
stationarity, curvature bound, completeness, or connectedness is assumed.
The original literal ball integrals are retained: the common containing ball
has finite distance from both centers, so no infinite distance is converted
to zero outside the relevant component.

Source: Chow--Jiang--Naber, Chapter4, intrinsic_center_cutoff,
intrinsic_center_corrected and intrinsic_near_center_pinching, V181.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem intrinsic_profile_eq_quadratic (p z : M) (r : ℝ) :
    max (1 - 2 * (((1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2) / r ^ 2)) 0 =
      quadraticBallCutoff (0 : ℝ) r (riemannianEDistOf g p z).toReal := by
  unfold quadraticBallCutoff
  rw [sub_zero, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  congr 1
  ring

private theorem integral_intrinsic_profile_on_containing_set
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun z => u z a))
    (p : M) {r : ℝ} (hr : 0 < r) (S : Set M) (hS : MeasurableSet S)
    (hsub : riemannianBallOf g p r ⊆ S)
    (hfinite : ∀ z ∈ S, riemannianEDistOf g p z ≠ ⊤) :
    regularizedIntrinsicDirichletEnergy hu p r =
      r ^ (2 - (Module.finrank ℝ E : ℝ)) *
        ∫ z in S, weakIntrinsicEnergyDensity hu z *
          quadraticBallCutoff (0 : ℝ) r (riemannianEDistOf g p z).toReal
            ∂riemannianVolumeMeasure I M g := by
  unfold regularizedIntrinsicDirichletEnergy
  simp_rw [intrinsic_profile_eq_quadratic]
  congr 1
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hsub
  intro z hz
  have hd : r ≤ (riemannianEDistOf g p z).toReal := by
    have hh := ENNReal.toReal_mono (hfinite z hz.1) (le_of_not_gt hz.2)
    simpa only [ENNReal.toReal_ofReal hr.le] using hh
  have hs : r ^ 2 ≤ (riemannianEDistOf g p z).toReal ^ 2 :=
    pow_le_pow_left₀ hr.le hd 2
  have hfrac : 1 ≤ (riemannianEDistOf g p z).toReal ^ 2 / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa only [one_mul] using hs)
  have hzero : quadraticBallCutoff (0 : ℝ) r
      (riemannianEDistOf g p z).toReal = 0 := by
    unfold quadraticBallCutoff
    rw [sub_zero, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact max_eq_right (by linarith)
  rw [hzero, mul_zero]

private theorem integrable_intrinsic_quadratic_profile
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun z => u z a))
    (p : M) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => weakIntrinsicEnergyDensity hu z *
      quadraticBallCutoff (0 : ℝ) r (riemannianEDistOf g p z).toReal)
        (riemannianVolumeMeasure I M g) := by
  have hd : Measurable (fun z => (riemannianEDistOf g p z).toReal) :=
    ENNReal.measurable_toReal.comp (continuous_riemannianEDist g p).measurable
  have hχ := (lipschitzWith_quadraticBallCutoff (0 : ℝ) hr).continuous.measurable.comp hd
  have he := integrable_weakIntrinsicEnergyDensity hu
  apply he.mono' (he.aestronglyMeasurable.mul hχ.aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    have hχ0 : 0 ≤ quadraticBallCutoff (0 : ℝ) r
        (riemannianEDistOf g p z).toReal := le_max_right _ _
    have hχ1 : quadraticBallCutoff (0 : ℝ) r
        (riemannianEDistOf g p z).toReal ≤ 1 := by
      apply max_le _ (by norm_num)
      have hh : 0 ≤ ‖(riemannianEDistOf g p z).toReal - 0‖ ^ 2 / r ^ 2 :=
        div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    change ‖weakIntrinsicEnergyDensity hu z *
      quadraticBallCutoff (0 : ℝ) r (riemannianEDistOf g p z).toReal‖ ≤ _
    rw [Real.norm_of_nonneg
      (mul_nonneg (weakIntrinsicEnergyDensity_nonneg hu z) hχ0)]
    exact mul_le_of_le_one_right (weakIntrinsicEnergyDensity_nonneg hu z) hχ1

/-- Moving the center by at most the tested radius costs only the original
energy on the doubled ball. This estimate does not use stationarity. -/
theorem norm_regularizedIntrinsicDirichletEnergy_sub_near_center_le_local
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun z => u z a))
    (x y : M) {r : ℝ} (hr : 0 < r)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal r) :
    ‖regularizedIntrinsicDirichletEnergy hu y r -
      regularizedIntrinsicDirichletEnergy hu x r‖ ≤
      (2 / r) * (riemannianEDistOf g x y).toReal *
        r ^ (2 - (Module.finrank ℝ E : ℝ)) *
          ∫ z in riemannianBallOf g x (2 * r), weakIntrinsicEnergyDensity hu z
            ∂riemannianVolumeMeasure I M g := by
  let B := riemannianBallOf g x (2 * r)
  let χ := fun p z => quadraticBallCutoff (0 : ℝ) r (riemannianEDistOf g p z).toReal
  have hB : MeasurableSet B :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have hxyfin : riemannianEDistOf g x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy
  have hyxfin : riemannianEDistOf g y x ≠ ⊤ := by
    rwa [riemannianEDistOf_comm g y x]
  have hxyreal : (riemannianEDistOf g x y).toReal ≤ r := by
    simpa only [ENNReal.toReal_ofReal hr.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hxy
  have hxfin (z : M) (hz : z ∈ B) : riemannianEDistOf g x z ≠ ⊤ :=
    ne_top_of_lt (hz.trans_le le_top)
  have hyfin (z : M) (hz : z ∈ B) : riemannianEDistOf g y z ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hyxfin, hxfin z hz⟩)
      (riemannianEDistOf_triangle g y x z)
  have hxsub : riemannianBallOf g x r ⊆ B :=
    riemannianBallOf_mono g x (by linarith)
  have hysub : riemannianBallOf g y r ⊆ B := by
    intro z hz
    have hyzfin : riemannianEDistOf g y z ≠ ⊤ :=
      ne_top_of_lt (hz.trans_le le_top)
    have hxzfin : riemannianEDistOf g x z ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hxyfin, hyzfin⟩)
        (riemannianEDistOf_triangle g x y z)
    have htri := riemannianEDistOf_toReal_triangle g x y z hxyfin hyzfin
    change (riemannianEDistOf g x z).toReal ≤
      (riemannianEDistOf g x y).toReal + (riemannianEDistOf g y z).toReal at htri
    apply (ENNReal.toReal_lt_toReal hxzfin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)]
    have hyzr := ENNReal.toReal_lt_of_lt_ofReal hz
    linarith
  have hpoint (z : M) (hz : z ∈ B) :
      ‖χ y z - χ x z‖ ≤ (2 / r) * (riemannianEDistOf g x y).toReal := by
    have htri1 := riemannianEDistOf_toReal_triangle g y x z hyxfin (hxfin z hz)
    have htri2 := riemannianEDistOf_toReal_triangle g x y z hxyfin (hyfin z hz)
    change (riemannianEDistOf g y z).toReal ≤
      (riemannianEDistOf g y x).toReal + (riemannianEDistOf g x z).toReal at htri1
    change (riemannianEDistOf g x z).toReal ≤
      (riemannianEDistOf g x y).toReal + (riemannianEDistOf g y z).toReal at htri2
    rw [riemannianEDistOf_comm g y x] at htri1
    have habs : |(riemannianEDistOf g y z).toReal -
        (riemannianEDistOf g x z).toReal| ≤ (riemannianEDistOf g x y).toReal :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hh := (lipschitzWith_quadraticBallCutoff (0 : ℝ) hr).dist_le_mul
      (riemannianEDistOf g y z).toReal (riemannianEDistOf g x z).toReal
    change ‖χ y z - χ x z‖ ≤ (2 / r) *
      |(riemannianEDistOf g y z).toReal - (riemannianEDistOf g x z).toReal| at hh
    exact hh.trans (mul_le_mul_of_nonneg_left habs (by positivity))
  have hxint := (integrable_intrinsic_quadratic_profile hu x hr).integrableOn (s := B)
  have hyint := (integrable_intrinsic_quadratic_profile hu y hr).integrableOn (s := B)
  have he := (integrable_weakIntrinsicEnergyDensity hu).integrableOn (s := B)
  have hi : ‖∫ z in B, weakIntrinsicEnergyDensity hu z * χ y z -
      weakIntrinsicEnergyDensity hu z * χ x z ∂riemannianVolumeMeasure I M g‖ ≤
      (2 / r) * (riemannianEDistOf g x y).toReal *
        ∫ z in B, weakIntrinsicEnergyDensity hu z ∂riemannianVolumeMeasure I M g := by
    have hbound : ∀ᵐ z ∂(riemannianVolumeMeasure I M g).restrict B,
        ‖weakIntrinsicEnergyDensity hu z * χ y z - weakIntrinsicEnergyDensity hu z * χ x z‖ ≤
          ((2 / r) * (riemannianEDistOf g x y).toReal) * weakIntrinsicEnergyDensity hu z := by
      filter_upwards [ae_restrict_mem hB] with z hz
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (weakIntrinsicEnergyDensity_nonneg hu z)]
      exact (mul_le_mul_of_nonneg_left (hpoint z hz)
        (weakIntrinsicEnergyDensity_nonneg hu z)).trans_eq (mul_comm _ _)
    have hh := norm_integral_le_of_norm_le
      (he.const_mul ((2 / r) * (riemannianEDistOf g x y).toReal))
      hbound
    simpa only [integral_const_mul] using hh
  rw [integral_intrinsic_profile_on_containing_set hu y hr B hB hysub hyfin,
    integral_intrinsic_profile_on_containing_set hu x hr B hB hxsub hxfin,
    ← mul_sub, ← integral_sub hyint hxint, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  exact (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hr.le _)).trans_eq (by ring)

/-- A same-center corrected energy at four times the radius controls the
near-center error with a scale-independent dimensional constant. The two
exponential factors are compared before applying any uniform energy budget. -/
theorem norm_correctedIntrinsicDirichletEnergy_sub_near_center_le
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun z => u z a))
    (x y : M) (K : ℝ) {r : ℝ} (hr : 0 < r)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal r) :
    ‖correctedIntrinsicDirichletEnergy hu y K r -
      correctedIntrinsicDirichletEnergy hu x K r‖ ≤
      ((8 / 3 : ℝ) * (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2)) *
        correctedIntrinsicDirichletEnergy hu x K (4 * r) *
          (riemannianEDistOf g x y).toReal / r := by
  let m : ℝ := Module.finrank ℝ E
  let a := (m + 2) * K ^ 2
  let δ := (riemannianEDistOf g x y).toReal
  let C := (8 / 3 : ℝ) * (4 : ℝ) ^ (m - 2)
  have hraw := norm_regularizedIntrinsicDirichletEnergy_sub_near_center_le_local
    hu x y hr hxy
  have hball := integral_energy_ball_le_regularizedIntrinsicDirichletEnergy_double
    hu x (by positivity : 0 < 2 * r)
  have htwice : 2 * (2 * r) = 4 * r := by ring
  rw [htwice] at hball
  have hp : r ^ (2 - m) * r ^ (m - 2) = 1 := by
    rw [← Real.rpow_add hr]
    simp
  have hcoef : (2 / r) * δ * r ^ (2 - m) *
      ((4 / 3 : ℝ) * (4 * r) ^ (m - 2)) = C * δ / r := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le]
    calc
      _ = ((8 / 3 : ℝ) * (4 : ℝ) ^ (m - 2)) * δ / r *
          (r ^ (2 - m) * r ^ (m - 2)) := by ring
      _ = C * δ / r := by rw [hp, mul_one]
  have hraw' : ‖regularizedIntrinsicDirichletEnergy hu y r -
      regularizedIntrinsicDirichletEnergy hu x r‖ ≤
      (C * δ / r) * regularizedIntrinsicDirichletEnergy hu x (4 * r) := by
    have hh := mul_le_mul_of_nonneg_left hball (by positivity :
      0 ≤ (2 / r) * δ * r ^ (2 - m))
    apply (hraw.trans hh).trans_eq
    rw [← mul_assoc, hcoef]
  have ha : 0 ≤ a := by dsimp only [a, m]; positivity
  have hexp : Real.exp (a * r ^ 2 / 2) ≤ Real.exp (a * (4 * r) ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg r, mul_nonneg ha (sq_nonneg r)]
  have hreg := regularizedIntrinsicDirichletEnergy_nonneg hu x
    (by positivity : 0 ≤ 4 * r)
  have hC : 0 ≤ C * δ / r := by dsimp only [C, δ]; positivity
  have hweighted := mul_le_mul_of_nonneg_left hraw' (Real.exp_pos (a * r ^ 2 / 2)).le
  have hupper := mul_le_mul_of_nonneg_right hexp (mul_nonneg hC hreg)
  unfold correctedIntrinsicDirichletEnergy
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (hweighted.trans hupper).trans_eq (by dsimp only [a, C, δ, m]; ring)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- A fixed outer corrected-energy baseline transfers to a nearby center.
Only the original center needs monotonicity for this upper estimate. -/
theorem correctedIntrinsicDirichletEnergy_drop_near_center_le
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun z => u z a))
    (x y : M) (K : ℝ) {q t κ ζ M₀ : ℝ}
    (hq : 0 < q) (hqt : q ≤ t) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal (κ * q))
    (hmono : MonotoneOn (correctedIntrinsicDirichletEnergy hu x K) (Ioc 0 (8 * t)))
    (hbudget : correctedIntrinsicDirichletEnergy hu x K (8 * t) ≤ M₀)
    (hpinch : correctedIntrinsicDirichletEnergy hu x K (8 * t) -
      correctedIntrinsicDirichletEnergy hu x K q ≤ ζ) :
    correctedIntrinsicDirichletEnergy hu y K (2 * t) -
      correctedIntrinsicDirichletEnergy hu y K q ≤
        ζ + (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1) * M₀ * κ := by
  let m : ℝ := Module.finrank ℝ E
  let C := (8 / 3 : ℝ) * (4 : ℝ) ^ (m - 2)
  let δ := (riemannianEDistOf g x y).toReal
  have ht : 0 < t := hq.trans_le hqt
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM : 0 ≤ M₀ :=
    (correctedIntrinsicDirichletEnergy_nonneg hu x K (by positivity : 0 ≤ 8 * t)).trans
      hbudget
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  have hδκ : δ ≤ κ * q := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hκ0 hq.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hxy
  have hκq : κ * q ≤ q := by nlinarith only [hκ1, hq]
  have hcenter (r : ℝ) (hr : 0 < r) (hr8 : 4 * r ≤ 8 * t) (hκr : κ * q ≤ r) :
      ‖correctedIntrinsicDirichletEnergy hu y K r -
        correctedIntrinsicDirichletEnergy hu x K r‖ ≤ C * M₀ * δ / r := by
    have hxr : riemannianEDistOf g x y ≤ ENNReal.ofReal r :=
      hxy.trans (ENNReal.ofReal_le_ofReal hκr)
    have hb : correctedIntrinsicDirichletEnergy hu x K (4 * r) ≤ M₀ :=
      (hmono ⟨by positivity, hr8⟩ ⟨by positivity, le_rfl⟩ hr8).trans hbudget
    have hh := norm_correctedIntrinsicDirichletEnergy_sub_near_center_le hu x y K hr hxr
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) hδ) hr.le)
  have hsmallnorm := hcenter q hq (by linarith) hκq
  have hlargenorm := hcenter (2 * t) (by positivity) (by nlinarith)
    (by linarith [hκq])
  have hsmallratio : δ / q ≤ κ := (div_le_iff₀ hq).mpr hδκ
  have hlargeratio : δ / (2 * t) ≤ κ / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
    have hκqt := mul_le_mul_of_nonneg_left hqt hκ0
    nlinarith only [hδκ, hκqt]
  have hsmall : correctedIntrinsicDirichletEnergy hu x K q -
      correctedIntrinsicDirichletEnergy hu y K q ≤ C * M₀ * κ := by
    have hh : ‖correctedIntrinsicDirichletEnergy hu y K q -
        correctedIntrinsicDirichletEnergy hu x K q‖ ≤ C * M₀ * κ := by
      apply hsmallnorm.trans
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsmallratio (mul_nonneg hC hM)
    rw [Real.norm_eq_abs] at hh
    linarith only [hh, neg_le_abs (correctedIntrinsicDirichletEnergy hu y K q -
      correctedIntrinsicDirichletEnergy hu x K q)]
  have hlarge : correctedIntrinsicDirichletEnergy hu y K (2 * t) -
      correctedIntrinsicDirichletEnergy hu x K (2 * t) ≤ C * M₀ * (κ / 2) := by
    have hh : ‖correctedIntrinsicDirichletEnergy hu y K (2 * t) -
        correctedIntrinsicDirichletEnergy hu x K (2 * t)‖ ≤ C * M₀ * (κ / 2) := by
      apply hlargenorm.trans
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlargeratio (mul_nonneg hC hM)
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  have houter : correctedIntrinsicDirichletEnergy hu x K (2 * t) ≤
      correctedIntrinsicDirichletEnergy hu x K (8 * t) :=
    hmono ⟨by positivity, by linarith⟩ ⟨by positivity, le_rfl⟩ (by linarith)
  have hsum : correctedIntrinsicDirichletEnergy hu y K (2 * t) -
      correctedIntrinsicDirichletEnergy hu y K q ≤ ζ + (3 / 2 : ℝ) * C * M₀ * κ := by
    linarith only [hsmall, hlarge, houter, hpinch]
  have hpow : (4 : ℝ) ^ (m - 1) = 4 * (4 : ℝ) ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
    ring
  apply hsum.trans_eq
  change ζ + (3 / 2 : ℝ) * C * M₀ * κ = ζ + (4 : ℝ) ^ (m - 1) * M₀ * κ
  rw [hpow]
  dsimp only [C]
  ring

end Intrinsic

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
