/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Manifold.LogSobolev
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Estimate

/-! # Uniform four-dimensional logarithmic Sobolev bound for the fixed initial metric -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Integration
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

private theorem entropy_le_log_fourth_moment
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {v : X → ℝ} (hv : Continuous v)
    (hp : ∀ x, 0 < v x) (hm : (∫ x, (v x) ^ 2 ∂μ) = 1) :
    0 < (lpNorm v 4 μ) ^ 2 ∧
      (∫ x, (v x) ^ 2 * Real.log ((v x) ^ 2) ∂μ) ≤ 2 * Real.log ((lpNorm v 4 μ) ^ 2) := by
  have hi : Integrable (fun x => (v x) ^ 2) μ :=
    (hv.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlog : Integrable (fun x => (v x) ^ 2 * Real.log (v x)) μ :=
    ((hv.pow 2).mul (hv.log fun x => (hp x).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmom : Integrable (fun x => (v x)^(4 : ℝ)) μ := by
    have hnat : Integrable (fun x => v x ^ (4 : ℕ)) μ :=
      (hv.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hnat.congr (Eventually.of_forall fun x => (Real.rpow_natCast (v x) 4).symm)
  have hLp : MemLp v 4 μ := hv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hne : ¬ v =ᵐ[μ] (0 : X → ℝ) := by
    intro hz
    have hzero : (∫ x, (v x) ^ 2 ∂μ) = 0 := by
      convert integral_congr_ae (g := fun _ : X => (0 : ℝ)) _ using 1
      · simp
      filter_upwards [hz] with x h
      simp [h]
    linarith
  have hlpos := lt_of_le_of_ne lpNorm_nonneg
    (Ne.symm ((lpNorm_eq_zero hLp (by norm_num)).not.mpr hne))
  have hmoment : (∫ x, v x ^ (4 : ℝ) ∂μ) = (lpNorm v 4 μ)^4 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hv.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (hp _)]
    exact (Real.rpow_inv_natCast_pow (integral_nonneg fun x => Real.rpow_nonneg (hp x).le _)
      (by norm_num : (4 : ℕ) ≠ 0)).symm
  have hent := entropy_le_moment μ (q := (4 : ℝ)) (by norm_num) (Eventually.of_forall hp)
    hi hm hlog hmom
  rw [hmoment, Real.log_pow] at hent
  refine ⟨sq_pos_of_pos hlpos, ?_⟩
  rw [Real.log_pow]
  norm_num at hent ⊢
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One constant controls all positive scales up to T and all normalized test
densities on a fixed closed four-dimensional Riemannian manifold. -/
theorem logSobolev_four_of_compact (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (T : ℝ) :
    ∃ L : ℝ, ∀ τ ∈ Ioc 0 T, ∀ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, 0 < v x) → (∫ x, (v x) ^ 2 ∂riemannianVolumeMeasure I M g) = 1 →
      (∫ x, (v x) ^ 2 * Real.log ((v x) ^ 2) ∂riemannianVolumeMeasure I M g) ≤
        2 * τ * (∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂riemannianVolumeMeasure I M g) -
          2 * Real.log τ + L := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨C, _hC, hSob⟩ := sobolev_two_integral g (by norm_num [hdim])
  let K := max 1 (2 * C ^ 2)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * Real.log K + 2 * T - 2, ?_⟩
  intro τ hτ v hv hp hm
  let A := ∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂μ
  have hA : 0 ≤ A := by
    apply integral_nonneg
    intro x
    change 0 ≤ g.inner x (gradFun g v x) (gradFun g v x)
    by_cases h : gradFun g v x = 0
    · rw [h, map_zero]
    · exact (g.pos x _ h).le
  obtain ⟨hpos,hent⟩ := entropy_le_log_fourth_moment μ hv.continuous hp hm
  have hb := hSob hv
  rw [hm] at hb
  norm_num [hdim] at hb
  change (lpNorm v 4 μ) ^ 2 ≤ 2 * C ^ 2 * (1 + A) at hb
  have hsq : (lpNorm v 4 μ) ^ 2 ≤ K * (1 + A) := hb.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hl := Real.log_le_log hpos hsq
  have hsum : 0 < 1 + A := by linarith
  rw [Real.log_mul hK.ne' hsum.ne'] at hl
  have hscale := Real.log_le_sub_one_of_pos (mul_pos hτ.1 hsum)
  rw [Real.log_mul hτ.1.ne' hsum.ne', mul_add, mul_one] at hscale
  change _ ≤ 2 * τ * A - 2 * Real.log τ + _
  linarith [hτ.2]

end RicciFlow.VolumeDichotomy
