/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciCompactSobolev
import DifferentialGeometry.Analysis.Integration.Holder.Weighted
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local parabolic Sobolev gain from actual Ricci geometry

The proved local Ricci Sobolev inequality and Holder interpolation give a
parabolic gain with effective dimension `dim + 2`, also in dimension two.
The coefficient uses the actual half-ball volume. Both slice and spacetime
estimates apply to smooth functions supported in the open half-ball.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem local_ricci_parabolic_slice_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hsupp : tsupport f ⊆ riemannianBallOf g o (1 / 2)) :
    let n : ℝ := Module.finrank ℝ E
    let q := 2 + 4 / n
    let μ := riemannianVolumeMeasure I M g
    let V := μ.real (riemannianBallOf g o (1 / 2))
    (∫ x, |f x| ^ (2 + 4 / (n + 2)) ∂μ) ≤
      (2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2) * V ^ (2 / q - 1) *
        (∫ x, f x ^ 2 ∂μ) ^ (2 / (n + 2)) *
          ((∫ x, normGradSqFun g f x ∂μ) + ∫ x, f x ^ 2 ∂μ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let n : ℝ := Module.finrank ℝ E
  let q : ℝ := 2 + 4 / n
  have hn0 : 0 < n := by dsimp only [n]; exact_mod_cast (show 0 < Module.finrank ℝ E by omega)
  have hq : 0 < q := by dsimp only [q]; positivity
  have he : 2 * (n + 2) / (n + 2 - 2) = q := by
    dsimp only [q]; field_simp [hn0.ne']; ring
  have hc : HasCompactSupport f :=
    (hg.closedEBall_isCompact o (1 / 2)).of_isClosed_subset (isClosed_tsupport f)
      (fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal (1 / (2 : ℝ)) from hsupp hx).le)
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hc2 : HasCompactSupport (fun x => f x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hc.mul_right (f' := f)
  have hcq : HasCompactSupport (fun x => |f x| ^ q) :=
    hc.comp_left (g := fun r : ℝ => |r| ^ q) (by rw [abs_zero, Real.zero_rpow hq.ne'])
  have hi2 := (hf.continuous.pow 2).integrable_of_hasCompactSupport (μ := μ) hc2
  have hiq := (hf.continuous.abs.rpow_const (fun _ => Or.inr hq.le))
    |>.integrable_of_hasCompactSupport (μ := μ) hcq
  have h := Integral.critical_sobolev_interpolation (d := n + 2) (by linarith)
    hf.continuous.aestronglyMeasurable hi2 (by simpa only [he] using hiq)
  rw [he] at h
  have hlp : lpNorm f (ENNReal.ofReal q) μ ^ 2 = (∫ x, |f x| ^ q ∂μ) ^ (2 / q) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hf.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
    simp only [Real.norm_eq_abs]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg
      (fun x => Real.rpow_nonneg (abs_nonneg (f x)) q))]
    congr 1
    norm_num
    ring
  rw [hlp] at h
  have hs := local_ricci_compact_Sobolev g hg hn o hRic hf hsupp
  dsimp only at hs ⊢
  have hmul := mul_le_mul_of_nonneg_left hs
    (Real.rpow_nonneg (integral_nonneg (μ := μ) (fun x => sq_nonneg (f x))) (2 / (n + 2)))
  exact h.trans (by convert hmul using 1; ring)
theorem local_ricci_parabolic_sobolev
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : ℝ → M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ))
    (hsupp : ∀ t ∈ J, tsupport (f t) ⊆ riemannianBallOf g o (1 / 2))
    {a b S : ℝ} (hab : a ≤ b) (hJab : Icc a b ⊆ J)
    (hmass : ∀ t ∈ Icc a b, (∫ x, f t x ^ 2 ∂riemannianVolumeMeasure I M g) ≤ S) :
    let n : ℝ := Module.finrank ℝ E
    let q := 2 + 4 / n
    let μ := riemannianVolumeMeasure I M g
    let V := μ.real (riemannianBallOf g o (1 / 2))
    (∫ t in a..b, ∫ x, |f t x| ^ (2 + 4 / (n + 2)) ∂μ) ≤
      (2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2) * V ^ (2 / q - 1) *
        S ^ (2 / (n + 2)) *
          ((∫ t in a..b, ∫ x, normGradSqFun g (f t) x ∂μ) +
            ∫ t in a..b, ∫ x, f t x ^ 2 ∂μ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let n : ℝ := Module.finrank ℝ E
  let q : ℝ := 2 + 4 / n
  let p : ℝ := 2 + 4 / (n + 2)
  let θ : ℝ := 2 / (n + 2)
  let C := (2 * localRicciSobolevBound (Module.finrank ℝ E) (1 / 60) ^ 2) *
    (μ.real (riemannianBallOf g o (1 / 2))) ^ (2 / q - 1)
  let K := riemannianClosedBallOf g o (1 / 2)
  have hK : IsCompact K := hg.closedEBall_isCompact o (1 / 2)
  have hp : 0 < p := by dsimp only [p, n]; positivity
  have hθ : 0 ≤ θ := by dsimp only [θ, n]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hs (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) := by
    rw [← contMDiffOn_univ]
    exact hf.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
  have hz (t : ℝ) (ht : t ∈ J) (x : M) (hx : x ∉ K) : x ∉ tsupport (f t) :=
    fun h => hx (show riemannianEDistOf g o x ≤ ENNReal.ofReal (1 / (2 : ℝ)) from
      (show riemannianEDistOf g o x < ENNReal.ofReal (1 / (2 : ℝ)) from hsupp t ht h).le)
  have hL : ContinuousOn (fun t => ∫ x, |f t x| ^ p ∂μ) J := by
    apply continuousOn_integral_of_compact_support hK
      (hf.continuousOn.abs.rpow_const (fun _ _ => Or.inr hp.le))
    intro t x ht hx
    rw [image_eq_zero_of_notMem_tsupport (hz t ht x hx), abs_zero, Real.zero_rpow hp.ne']
  have hM : ContinuousOn (fun t => ∫ x, f t x ^ 2 ∂μ) J := by
    apply continuousOn_integral_of_compact_support hK (hf.pow 2).continuousOn
    intro t x ht hx
    rw [image_eq_zero_of_notMem_tsupport (hz t ht x hx), zero_pow (by decide)]
  have hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Tensor.Coordinates.chartGramMatrix (I := I) g x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    intro x₀ i j
    exact (Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn g x₀ i j).comp
      contMDiffOn_snd (fun p hp => hp.2)
  have hG : ContinuousOn (fun t => ∫ x, normGradSqFun g (f t) x ∂μ) J := by
    apply continuousOn_integral_of_compact_support hK
      (gradSq_joint (fun _ : ℝ => g) hJ hgram f hf).continuousOn
    intro t x ht hx
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hz t ht x hx (tsupport_normGradSqFun_subset g (f t) h))
  have hR : ContinuousOn (fun t => C * S ^ θ *
      ((∫ x, normGradSqFun g (f t) x ∂μ) + ∫ x, f t x ^ 2 ∂μ)) (Icc a b) :=
    ((hG.add hM).const_mul (C * S ^ θ)).mono hJab
  have H := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hL.mono hJab).intervalIntegrable_of_Icc hab) (hR.intervalIntegrable_of_Icc hab)
    (fun t ht => by
      have h := local_ricci_parabolic_slice_bound g hg hn o hRic
        (hs t (hJab ht)) (hsupp t (hJab ht))
      change (∫ x, |f t x| ^ p ∂μ) ≤ C *
        (∫ x, f t x ^ 2 ∂μ) ^ θ *
          ((∫ x, normGradSqFun g (f t) x ∂μ) + ∫ x, f t x ^ 2 ∂μ) at h
      apply h.trans
      apply mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg (fun x => sq_nonneg _))
          (hmass t ht) hθ) hC)
      exact add_nonneg (integral_nonneg (normGradSqFun_nonneg g (f t)))
        (integral_nonneg (fun x => sq_nonneg _)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hG.mono hJab).intervalIntegrable_of_Icc hab)
    ((hM.mono hJab).intervalIntegrable_of_Icc hab)] at H
  exact H

end DifferentialGeometry.Analysis.Parabolic
