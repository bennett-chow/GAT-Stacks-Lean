/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.DoublingGaussian
import RicciFlow.Analysis.Parabolic.Moser.MeanValueConstantPositive
import RicciFlow.Analysis.Sobolev.CompactBall
import RicciFlow.Geometry.Comparison.CompactBallVolume
import RicciFlow.Geometry.Metric.Family.CompactDerivativeBound
import RicciFlow.Geometry.Metric.Family.UniformTemporalBounds
import RicciFlow.Geometry.Metric.Family.VolumeRateBound
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-!
# A Gaussian bound for the actual kernel on a fixed compact metric slab

Compact geometry supplies the Sobolev, doubling, metric-comparison and volume
inputs to the actual Davies/Moser kernel theorem. One pair of positive
coefficients works before every supplied kernel, time pair and spatial pole.
The exponent has the physical dimension, including dimension one, and uses
the actual source-time distance. The coefficients may depend on the fixed
metric family and slab. No Ricci-flow equation or Gaussian premise is used.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family RicciFlow.Geometry.Comparison
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem quarter_sqrt_pow (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (Real.sqrt Δ / 4) ^ n = Δ ^ ((n : ℝ) / 2) / (4 : ℝ) ^ n := by
  have hs : (Real.sqrt Δ) ^ n = Δ ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hΔ.le]
    congr 1
    ring
  rw [div_pow, hs]

/-- A fixed compact locally smooth metric slab supplies positive Gaussian
coefficients before all actual kernels, all strict time pairs including both
outer slab faces, and both poles. The distance is at the source time.
All positive physical dimensions are included. -/
theorem MetricFamilyLocallySmoothOn.exists_uniform_gaussian_bound
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b) :
    ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (K : KernelFunction M), IsEvolvingHeatKernel g a b K →
        ∀ (s t : ℝ), a ≤ s → s < t → t ≤ b → ∀ x y : M,
          K x t y s ≤ A * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
            Real.exp (-(riemannianEDistOf (g s) x y).toReal ^ 2 / (B * (t - s))) := by
  rcases isEmpty_or_nonempty M with hEmpty | hNonempty
  · let : IsEmpty M := hEmpty
    refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
    intro K hK s t has hst htb x
    exact isEmptyElim x
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := hNonempty }
  let n := Module.finrank ℝ E
  let m := n + 2
  have hn : 0 < n := NeZero.pos _
  have hm : 2 < m := by dsimp only [m]; omega
  have hnm : Module.finrank ℝ E ≤ m := by dsimp only [m, n]; omega
  let H₀ := b - a
  have hH : 0 < H₀ := sub_pos.mpr hab
  let R := Real.sqrt H₀
  have hR : 0 < R := Real.sqrt_pos.mpr hH
  let q := g a
  obtain ⟨C, hC, hderiv⟩ := hg.exists_uniform_quadratic_derivative_bound hab.le
  have hcmp := uniform_temporal_bounds_of_quadratic_derivative_bound g hC hderiv
  let Λ := Real.exp (C * H₀)
  let L := Real.exp (C * H₀ / 2)
  let θ := (n : ℝ) * C / 2
  have hΛ : 1 ≤ Λ := Real.one_le_exp (mul_nonneg hC hH.le)
  have hΛpos : 0 < Λ := Real.exp_pos _
  have hL : 0 < L := Real.exp_pos _
  have hθ : 0 ≤ θ := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (by norm_num)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  obtain ⟨S, hS, hsob⟩ := exists_uniform_ball_sobolev q m hm hnm hR
  obtain ⟨c, V, hc, hV, hvolumes⟩ := exists_uniform_ball_volume_bounds q hR
  obtain ⟨DB, hDB, hdouble⟩ := exists_uniform_ball_volume_doubling q hR
  let P := 16 * standardMeanValueConstant m n Λ θ 0 S H₀ *
    standardMeanValueConstant m n Λ θ θ S H₀ * Real.sqrt (Λ ^ n) * DB
  have hP : 0 < P := by
    have h₀ := standardMeanValueConstant_pos m n hΛpos θ 0 S H₀
    have h₁ := standardMeanValueConstant_pos m n hΛpos θ θ S H₀
    dsimp only [P]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h₀) h₁)
      (Real.sqrt_pos.mpr (pow_pos hΛpos n))) hDB
  let A := (P / c * (4 : ℝ) ^ n) * Real.exp (θ * H₀ / 2 + (1 / 2 : ℝ))
  let B := 8 * Λ * L ^ 2
  have hA : 0 < A := mul_pos
    (mul_pos (div_pos hP hc) (pow_pos (by norm_num) n)) (Real.exp_pos _)
  have hB : 0 < B := mul_pos (mul_pos (by norm_num) hΛpos) (sq_pos_of_pos hL)
  refine ⟨A, hA, B, hB, fun K hK s t has hst htb x y => ?_⟩
  let Δ := t - s
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hΔH : Δ ≤ H₀ := sub_le_sub htb has
  have hs : s ∈ Icc a b := ⟨has, hst.le.trans htb⟩
  have htime (v : ℝ) (hv : v ∈ Icc s t) : v ∈ Icc a b :=
    ⟨has.trans hv.1, hv.2.trans htb⟩
  let r := Real.sqrt Δ / 4
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hΔ) (by norm_num)
  have hrsq : r ^ 2 = Δ / 16 := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt hΔ.le]
    norm_num
  have hrscale : r ^ 2 ≤ H₀ := by rw [hrsq]; linarith
  have hrR : r ≤ R := by
    have hsqrt := Real.sqrt_le_sqrt hΔH
    dsimp only [r, R]
    nlinarith [Real.sqrt_nonneg Δ]
  have h2rR : 2 * r ≤ R := by
    have hsqrt := Real.sqrt_le_sqrt hΔH
    dsimp only [r, R]
    nlinarith [Real.sqrt_nonneg Δ]
  have hseparated : s + 8 * r ^ 2 < t := by rw [hrsq]; dsimp only [Δ]; linarith
  have hlower (v : ℝ) (hv : v ∈ Icc s t) (z : M) (w : TangentSpace I z) :
      q.inner z w w ≤ Λ * (g v).inner z w w :=
    (hcmp.1 a ha v (htime v hv) z w).2
  have hupper (v : ℝ) (hv : v ∈ Icc s t) (z : M) (w : TangentSpace I z) :
      (g v).inner z w w ≤ Λ * q.inner z w w :=
    (hcmp.1 v (htime v hv) a ha z w).2
  have hrate (v : ℝ) (hv : v ∈ Ioo s t) (z : M) :
      |(1 / 2) * traceTimeDerivMetric I g v z| ≤ θ := by
    have hvab : v ∈ Ioo a b := ⟨has.trans_lt hv.1, hv.2.trans_le htb⟩
    have h := abs_volumeRateWithin_le_of_quadratic_derivative_bound
      g hab ⟨hvab.1.le, hvab.2.le⟩ z (hderiv v ⟨hvab.1.le, hvab.2.le⟩ z)
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g hvab z] at h
    exact h
  have hraw := kernel_gaussian_of_ball_doubling hK hg q m hm x y
    hr hrscale hΛ hθ hS.le has hseparated htb
    (fun o _ f hf _ _ => hsob o r hr hrR f hf)
    hlower hupper hrate hDB.le (fun o _ => hdouble o r hr h2rR)
  let Vx := (riemannianVolumeMeasure I M q).real (riemannianBallOf q x r)
  let Vy := (riemannianVolumeMeasure I M q).real (riemannianBallOf q y r)
  have hx : c * r ^ n ≤ Vx := (hvolumes x r hr hrR).1
  have hy : c * r ^ n ≤ Vy := (hvolumes y r hr hrR).1
  have hcr : 0 < c * r ^ n := mul_pos hc (pow_pos hr n)
  have hVx : 0 < Vx := hcr.trans_le hx
  have hVy : 0 < Vy := hcr.trans_le hy
  have hprod : (c * r ^ n) ^ 2 ≤ Vx * Vy := by
    rw [pow_two]
    exact mul_le_mul hx hy hcr.le hVx.le
  have hden : c * r ^ n ≤ Real.sqrt (Vx * Vy) :=
    (Real.le_sqrt hcr.le (mul_nonneg hVx.le hVy.le)).mpr hprod
  have hcoef : P / Real.sqrt (Vx * Vy) ≤ P / (c * r ^ n) :=
    div_le_div_of_nonneg_left hP.le hcr hden
  have hrpow : r ^ n = Δ ^ ((n : ℝ) / 2) / (4 : ℝ) ^ n :=
    quarter_sqrt_pow n hΔ
  have hcoef_eq : P / (c * r ^ n) =
      (P / c * (4 : ℝ) ^ n) * Δ ^ (-((n : ℝ) / 2)) := by
    rw [hrpow, Real.rpow_neg hΔ.le]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hdist : (riemannianEDistOf (g s) x y).toReal ≤
      L * (riemannianEDistOf q x y).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top q x y))
      (hcmp.2 s hs a ha x y)
    simpa only [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hdistSq : (riemannianEDistOf (g s) x y).toReal ^ 2 ≤
      L ^ 2 * (riemannianEDistOf q x y).toReal ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ ENNReal.toReal_nonneg hdist 2
  have hquot : (riemannianEDistOf (g s) x y).toReal ^ 2 / (B * Δ) ≤
      (riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * Δ) := by
    apply (div_le_div_iff₀ (mul_pos hB hΔ)
      (mul_pos (mul_pos (by norm_num) hΛpos) hΔ)).mpr
    have h := mul_le_mul_of_nonneg_right hdistSq
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hΛpos) hΔ).le
    dsimp only [B]
    nlinarith
  have hexp : Real.exp (θ * Δ / 2 + (1 / 2 : ℝ) -
      (riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * Δ)) ≤
      Real.exp (θ * H₀ / 2 + (1 / 2 : ℝ)) *
        Real.exp (-(riemannianEDistOf (g s) x y).toReal ^ 2 / (B * Δ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hΔH hθ
    simp only [neg_div]
    linarith only [hquot, hh]
  change K x t y s ≤ P / Real.sqrt (Vx * Vy) *
    Real.exp (θ * Δ / 2 + (1 / 2 : ℝ) -
      (riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * Δ)) at hraw
  apply hraw.trans
  calc
    _ ≤ (P / (c * r ^ n)) *
        (Real.exp (θ * H₀ / 2 + (1 / 2 : ℝ)) *
          Real.exp (-(riemannianEDistOf (g s) x y).toReal ^ 2 / (B * Δ))) :=
      mul_le_mul hcoef hexp (Real.exp_pos _).le (div_nonneg hP.le hcr.le)
    _ = A * Δ ^ (-((n : ℝ) / 2)) *
        Real.exp (-(riemannianEDistOf (g s) x y).toReal ^ 2 / (B * Δ)) := by
      rw [hcoef_eq]
      dsimp only [A]
      ring

end RicciFlow.Analysis.Heat.Evolving
