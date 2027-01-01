/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSourceHessianAction

/-! # Signed entropy increment allowing scalar curvature jumps -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- The expanded square, before the tensor identification. Here q is
the derivative of C, including the factor two. The curvature defect
is subtracted in the upper bound on the final entropy functional. -/
def nativeSignedActionEstimate (s b θ m : ℝ) (E H C q R A : ℝ → ℝ) : Prop :=
  let h := fun t => θ - t
  let J := fun t => E t + 2 * h t * C t - h t ^ 2 * R t + m / 2 * h t
  let F := fun t => H t + C t - h t * q t - h t * R t + h t ^ 2 * A t + m / 4
  let e := fun t => R t - R s - 2 * ∫ x in s..t, A x
  let D := h b ^ 2 * e b + 2 * ∫ t in Ioc s b, h t * e t
  IntegrableOn R (Ioc s b) ∧ IntegrableOn F (Ioc s b) ∧
    IntegrableOn (fun t => h t * e t) (Ioc s b) ∧
    (∀ t ∈ Icc s b, 0 ≤ e t) ∧ 0 ≤ D ∧
    J b + 2 * (∫ t in Ioc s b, F t) + D ≤ J s

/-- The actual scalar endpoints are used, even if the scalar function
has jumps. Only its increments from s are required. -/
def nativeEntropyIncrementContract : Prop :=
  ∀ (s b θ m : ℝ) (E H C q R A : ℝ → ℝ), s < b → b ≤ θ →
    IntegrableOn H (Ioc s b) → 2 * (∫ t in Ioc s b, H t) ≤ E s - E b →
    AbsolutelyContinuousOnInterval C s b → IntegrableOn q (Ioc s b) →
    (∀ᵐ t ∂volume.restrict (Ioc s b), HasDerivAt C (q t) t) →
    IntegrableOn R (Ioc s b) → IntegrableOn A (Ioc s b) →
    (∀ t ∈ Ioc s b, 2 * (∫ x in Ioc s t, A x) ≤ R t - R s) →
    nativeSignedActionEstimate s b θ m E H C q R A

private lemma weight_integrable {s b : ℝ} {w f : ℝ → ℝ}
    (hw : Continuous w) (hf : IntegrableOn f (Ioc s b)) :
    IntegrableOn (fun t => w t * f t) (Ioc s b) := by
  rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hf ⊢
  exact IntegrableOn.continuousOn_mul hw.continuousOn hf isCompact_Icc

private lemma ac_integrable {s b : ℝ} (hs : s ≤ b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f s b) : IntegrableOn f (Ioc s b) := by
  have h := hf.continuousOn
  rw [uIcc_of_le hs] at h
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma product_increment {s b : ℝ} (hs : s ≤ b)
    (w d : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hd : ∀ t, HasDerivAt w (d t) t)
    {C q : ℝ → ℝ} (hc : AbsolutelyContinuousOnInterval C s b)
    (hq : ∀ᵐ t ∂volume.restrict (Ioc s b), HasDerivAt C (q t) t) :
    (∫ t in Ioc s b, d t * C t + w t * q t) = w b * C b - w s * C s := by
  have h := hw.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hc
  rw [intervalIntegral.integral_of_le hs] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hq] with t ht
  rw [(hd t).deriv, ht.deriv]

private lemma pairing_increment {s b θ : ℝ} (hs : s ≤ b)
    {C q : ℝ → ℝ} (hc : AbsolutelyContinuousOnInterval C s b)
    (hi : IntegrableOn q (Ioc s b))
    (hq : ∀ᵐ t ∂volume.restrict (Ioc s b), HasDerivAt C (q t) t) :
    -(∫ t in Ioc s b, C t) + (∫ t in Ioc s b, (θ - t) * q t) =
      (θ - b) * C b - (θ - s) * C s := by
  have hh : ContDiff ℝ 1 (fun t : ℝ => θ - t) := contDiff_const.sub contDiff_id
  have h := product_increment hs _ (fun _ => -1) hh
    (fun t => (hasDerivAt_id' t).const_sub θ) hc hq
  simp only [neg_one_mul] at h
  have hn : IntegrableOn (fun t => -C t) (Ioc s b) := (ac_integrable hs hc).neg
  rw [integral_add hn (weight_integrable hh.continuous hi),
    integral_neg] at h
  exact h

private lemma curvature_primitive {s b : ℝ} (hs : s ≤ b) (z : ℝ)
    {A : ℝ → ℝ} (hi : IntegrableOn A (Ioc s b)) :
    let Y := fun t => z + ∫ x in s..t, 2 * A x
    AbsolutelyContinuousOnInterval Y s b ∧
      (∀ᵐ t ∂volume.restrict (Ioc s b), HasDerivAt Y (2 * A t) t) := by
  have hj : IntervalIntegrable (fun x => 2 * A x) volume s b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr (hi.const_mul 2)
  have h0 : s ∈ uIcc s b := by simp
  refine ⟨((LipschitzWith.const z).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hj.absolutelyContinuousOnInterval_intervalIntegral h0), ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hj.ae_hasDerivAt_integral] with t ht ht'
  exact (ht (uIoc_subset_uIcc (by rwa [uIoc_of_le hs])) s h0).const_add z

private lemma curvature_increment {s b θ : ℝ} (hs : s ≤ b) (hb : b ≤ θ)
    {R A : ℝ → ℝ} (hr : IntegrableOn R (Ioc s b)) (hi : IntegrableOn A (Ioc s b))
    (hin : ∀ t ∈ Ioc s b, 2 * (∫ x in Ioc s t, A x) ≤ R t - R s) :
    let h := fun t => θ - t
    let e := fun t => R t - R s - 2 * ∫ x in s..t, A x
    let D := h b ^ 2 * e b + 2 * ∫ t in Ioc s b, h t * e t
    IntegrableOn (fun t => h t * e t) (Ioc s b) ∧
    (∀ t ∈ Icc s b, 0 ≤ e t) ∧ 0 ≤ D ∧
    h b ^ 2 * R b - h s ^ 2 * R s =
      -2 * (∫ t in Ioc s b, h t * R t) + 2 * (∫ t in Ioc s b, h t ^ 2 * A t) + D := by
  intro h e D
  have hh : ContDiff ℝ 1 h := contDiff_const.sub contDiff_id
  have hw : ContDiff ℝ 1 (fun t => h t ^ 2) := hh.pow 2
  let Y := fun t => R s + ∫ x in s..t, 2 * A x
  obtain ⟨hy, hd⟩ := curvature_primitive hs (R s) hi
  have hyi : IntegrableOn (fun t => h t * Y t) (Ioc s b) :=
    weight_integrable hh.continuous (ac_integrable hs hy)
  have hri := weight_integrable hh.continuous hr
  have hai := weight_integrable hw.continuous hi
  have he (t) : e t = R t - Y t := by
    unfold e Y
    rw [intervalIntegral.integral_const_mul]
    ring
  have heq : (fun t => h t * e t) = fun t => h t * R t - h t * Y t := by
    funext t
    rw [he, mul_sub]
  have hei : IntegrableOn (fun t => h t * e t) (Ioc s b) := by
    rw [heq]
    exact hri.sub hyi
  have hn (t) (ht : t ∈ Icc s b) : 0 ≤ e t := by
    unfold e
    rcases ht.1.eq_or_lt with rfl | hst
    · simp
    rw [intervalIntegral.integral_of_le hst.le]
    exact sub_nonneg.mpr (hin t ⟨hst, ht.2⟩)
  refine ⟨hei, hn, add_nonneg (mul_nonneg (sq_nonneg _) (hn b (right_mem_Icc.mpr hs)))
    (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioc ?_)), ?_⟩
  · exact fun t ht => mul_nonneg (sub_nonneg.mpr (ht.2.trans hb))
      (hn t (Ioc_subset_Icc_self ht))
  have hw' (t) : HasDerivAt (fun x => h x ^ 2) (-2 * h t) t := by
    convert! ((hasDerivAt_id' t).const_sub θ).pow 2 using 1
    simp [h]
  have hp : -2 * (∫ t in Ioc s b, h t * Y t) + 2 * (∫ t in Ioc s b, h t ^ 2 * A t) =
      h b ^ 2 * Y b - h s ^ 2 * Y s := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hyi.const_mul (-2)) (hai.const_mul 2)]
    refine Eq.trans (integral_congr_ae ?_) (product_increment hs _ _ hw hw' hy hd)
    filter_upwards [] with t
    change -2 * (h t * Y t) + 2 * (h t ^ 2 * A t) =
      -2 * h t * Y t + h t ^ 2 * (2 * A t)
    ring
  have hys : Y s = R s := by simp [Y]
  rw [hys] at hp
  unfold D
  rw [he b, heq, integral_sub hri hyi]
  linarith only [hp]

/-- Combine the one-sided energy increment with the AC pairing
and the exact lag-weighted curvature defect. -/
theorem native_entropy_increment : nativeEntropyIncrementContract := by
  intro s b θ m E H C q R A hs hb hi he hc hq hd hr ha hin
  unfold nativeSignedActionEstimate
  intro h J F e D
  obtain ⟨hei, hen, hdn, hde⟩ := curvature_increment hs.le hb hr ha hin
  have hh : Continuous h := continuous_const.sub continuous_id
  have hci := ac_integrable hs.le hc
  have hqi := weight_integrable hh hq
  have hri := weight_integrable hh hr
  have hai : IntegrableOn (fun t => h t ^ 2 * A t) (Ioc s b) :=
    weight_integrable (hh.pow 2) ha
  have hmi : IntegrableOn (fun _ => m / 4) (Ioc s b) := integrableOn_const measure_Ioc_lt_top.ne
  have i₁ : IntegrableOn (fun t => H t + C t) (Ioc s b) := hi.add hci
  have i₂ : IntegrableOn (fun t => H t + C t - h t * q t) (Ioc s b) := i₁.sub hqi
  have i₃ : IntegrableOn (fun t => H t + C t - h t * q t - h t * R t) (Ioc s b) := i₂.sub hri
  have i₄ : IntegrableOn (fun t => H t + C t - h t * q t - h t * R t + h t ^ 2 * A t)
      (Ioc s b) := i₃.add hai
  refine ⟨hr, i₄.add hmi, hei, hen, hdn, ?_⟩
  have hp := pairing_increment (θ := θ) hs.le hc hq hd
  unfold J F
  rw [integral_add i₄ hmi, integral_add i₃ hai, integral_sub i₂ hri, integral_sub i₁ hqi,
    integral_add hi hci, setIntegral_const, Real.volume_real_Ioc_of_le hs.le, smul_eq_mul]
  change h b ^ 2 * R b - h s ^ 2 * R s =
    -2 * (∫ t in Ioc s b, h t * R t) + 2 * (∫ t in Ioc s b, h t ^ 2 * A t) + D at hde
  unfold h at hde ⊢
  linarith only [hp, hde, he]

end DifferentialGeometry.PDE.RicciFlow
end
