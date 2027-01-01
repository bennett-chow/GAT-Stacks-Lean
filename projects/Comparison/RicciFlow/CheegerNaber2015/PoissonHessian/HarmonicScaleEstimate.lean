/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.UnitExponents
import RicciFlow.CheegerNaber2015.PoissonHessian.BlowupMeasure
import RicciFlow.CheegerNaber2015.PoissonHessian.GradientEstimate

/-! # The original-scale Poisson Hessian moment on elliptic harmonic charts, (7.28) -/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Curvature
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.L2 Integral.Measure
  Tensor0SBundle
universe u
variable {n : ℕ}
local notation "Xn" => Coordinates n

/-- Under the original Poisson hypotheses on B₂, an actual elliptic harmonic chart of
radius c at any point of B₁ gives the unscaled intrinsic Hessian estimate (7.28). -/
theorem exists_hessian_moment_on_elliptic_charts (hn : 2 ≤ n) {m L q v : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hq : 0 ≤ q) (hv : 0 < v) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ 0 ≤ C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) (p : M),
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      v ≤ μ.real (riemannianBallOf g p 1) → RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g p 2) →
      (∀ y ∈ riemannianBallOf g p 2, |f y| ≤ 1) →
      (∀ y ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g f y| ≤ 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ c : ℝ, 0 < c → c ≤ 1/4 → HasEllipticChart g m L x c →
      let B := riemannianBallOf g x (κ*c)
      (∫⁻ y in B, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q) ∂μ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (c ^ (-q)) * μ B := by
  obtain ⟨κ,K,hκ,hκ1,hK,H⟩ := exists_unit_chart_poisson_estimate_all_exponents.{u} hn hm hL hq
  let G₀ := gradientFactor n v
  have h₀ : 0 ≤ G₀ := (gradientFactor_pos n hv).le
  let D := 1+2*G₀
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD1 : 1 ≤ D := by dsimp only [D]; linarith
  have h₂ : 2*G₀ ≤ D := by dsimp only [D]; linarith
  have hGD : G₀ ≤ D := by linarith
  have hDq : 0 ≤ D^q := Real.rpow_nonneg hD.le _
  refine ⟨κ,D^q*K,hκ,hκ1,mul_nonneg hDq hK,?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ Xn) := ⟨by simp only [finrank_euclideanSpace_fin]; omega⟩
  dsimp only
  intro hvol hRic f hf hb hΔ x hx c hc hc1 he
  have hGrad := poisson_interior_lipschitz_and_gradient hn g hg p hv hvol
    (fun z _ => hRic z) hf hb hΔ
  let d := c⁻¹ ^ 2
  have hd : 0 < d := sq_pos_of_pos (inv_pos.mpr hc)
  have hd1 : 1 ≤ d := one_le_pow₀ (one_le_inv_iff₀.mpr ⟨hc,by linarith⟩)
  let G := scaleMetric d hd g
  let a := (D*c)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos hD hc)
  let F := centeredBlowup f x a
  let U := riemannianBallOf g p 2
  let V := riemannianBallOf g p (7/4)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hVU : V ⊆ U := riemannianBallOf_mono g p (by norm_num)
  have hxV : x ∈ V := riemannianBallOf_mono g p (by norm_num : (1:ℝ)≤7/4) hx
  have hball (r : ℝ) : riemannianBallOf G x r = riemannianBallOf g x (r*c) := by
    have h := riemannianBallOf_scaleMetric d hd g x (r*c)
    rwa [show Real.sqrt d = c⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hc.le),
      show c⁻¹*(r*c) = r by field_simp] at h
  have hV : riemannianBallOf G x 2 ⊆ V := by
    intro y hy
    rw [hball] at hy
    apply (riemannianEDistOf_triangle g p x y).trans_lt
    apply (ENNReal.add_lt_add (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx)
      (show riemannianEDistOf g x y < ENNReal.ofReal (2*c) from hy)).trans_le
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h₁ := riemannianBallOf_mono G x (by norm_num : (1:ℝ)≤2)
  have hdist (y z : M) :
      (riemannianEDistOf G y z).toReal = c⁻¹ * (riemannianEDistOf g y z).toReal := by
    rw [show riemannianEDistOf G y z = _ from edistOf_scale d hd g y z,
      Real.sqrt_sq (inv_nonneg.mpr hc.le),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)]
  have hRicG : RicciBoundedBelow G (-((n-1:ℕ):ℝ)) := by
    intro z w
    change _ * (scaleMetric d hd g).inner z w w ≤ ricciTensor (scaleMetric d hd g) z w w
    rw [scaleMetric_inner,ricciTensor_scaleMetric]
    apply le_trans _ (hRic z w)
    have h' := mul_le_mul_of_nonneg_left hd1
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n-1)) (metric_inner_self_nonneg g z w))
    nlinarith only [h']
  have hhe := he.scaleMetric c⁻¹ (inv_pos.mpr hc)
  rw [inv_mul_cancel₀ hc.ne'] at hhe
  obtain ⟨φ,hφ⟩ := hhe
  have hF : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ F (riemannianBallOf G x 2) :=
    (centeredBlowup_smoothOn hf x a).mono (hV.trans hVU)
  have hvalue (z : M) (hz : z ∈ riemannianBallOf G x 2) : |F z| ≤ 1 := by
    have h := hGrad.1 z (hV hz) x hxV
    rw [riemannianEDistOf_comm g z x] at h
    rw [hball] at hz
    have h' := ENNReal.toReal_lt_of_lt_ofReal hz
    change |a * (-f x + f z)| ≤ 1
    rw [abs_mul,abs_of_pos ha,show -f x + f z = f z-f x by ring]
    apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h'.le h₀)) ha.le).trans
    change (D*c)⁻¹ * (G₀*(2*c)) ≤ 1
    rw [inv_mul_eq_div, div_le_one (mul_pos hD hc)]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hc.le]
  have hdcoef : c^2*a ≤ 1 := by
    change c^2*(D*c)⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_one (mul_pos hD hc)]
    nlinarith only [mul_le_mul_of_nonneg_right (show c ≤ D by linarith) hc.le]
  have hΔG (z : M) (hz : z ∈ riemannianBallOf G x 1) : |laplacian (LeviCivita G) G F z| ≤ 1 := by
    have hzu := hVU (hV (h₁ hz))
    rw [(centeredBlowup_jets g hU hf x ha.le hc hzu).1,abs_mul,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hΔ z hzu) (mul_nonneg (sq_nonneg _) ha.le)).trans
      (by simpa only [mul_one] using hdcoef)
  have hratio : G₀*a ≤ c⁻¹ := by
    change G₀*(D*c)⁻¹ ≤ c⁻¹
    rw [← div_eq_mul_inv,div_le_iff₀ (mul_pos hD hc)]
    rwa [mul_left_comm,inv_mul_cancel₀ hc.ne',mul_one]
  have hgradG (z : M) (hz : z ∈ riemannianBallOf G x 1) : Real.sqrt (normGradSqFun G F z) ≤ 1 := by
    have hzV := hV (h₁ hz)
    rw [(centeredBlowup_jets g hU hf x ha.le hc (hVU hzV)).2.1]
    apply (mul_le_mul_of_nonneg_left (hGrad.2 z hzV) (mul_nonneg hc.le ha.le)).trans
    change (c*a)*G₀ ≤ 1
    simpa only [mul_assoc,mul_comm a G₀,mul_inv_cancel₀ hc.ne'] using
      (mul_le_mul_of_nonneg_left hratio hc.le)
  have hlipG (y : M) (hy : y ∈ riemannianBallOf G x 1) (z : M) (hz : z ∈ riemannianBallOf G x 1) :
      |F y - F z| ≤ (riemannianEDistOf G y z).toReal := by
    rw [hdist]
    change |a*(-f x+f y)-a*(-f x+f z)| ≤ _
    rw [show a*(-f x+f y)-a*(-f x+f z) = a*(f y-f z) by ring,abs_mul,abs_of_pos ha]
    apply (mul_le_mul_of_nonneg_left (hGrad.1 y (hV (h₁ hy)) z (hV (h₁ hz))) ha.le).trans
    rw [← mul_assoc,mul_comm a]
    exact mul_le_mul_of_nonneg_right hratio ENNReal.toReal_nonneg
  have hraw := H G (hg.scaleMetric d hd) hφ hRicG F hF hvalue hΔG hgradG hlipG
  rw [hball] at hraw
  let B := riemannianBallOf g x (κ*c)
  have hBU : B ⊆ U := by
    rw [show B = riemannianBallOf G x κ from (hball κ).symm]
    exact (riemannianBallOf_mono G x (by linarith : κ ≤ 2)).trans (hV.trans hVU)
  have hBm : MeasurableSet B :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have hcharge := hessian_moment_of_blowup g hU hf x ha hc B hBm hBU hraw
  apply hcharge.trans_eq
  have halg : (c^2*a)⁻¹ = D*c⁻¹ := by dsimp only [a]; field_simp
  rw [halg,Real.mul_rpow hD.le (inv_nonneg.mpr hc.le),Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le,ENNReal.ofReal_mul hDq,ENNReal.ofReal_mul hDq]
  ac_rfl

end DifferentialGeometry.PoissonHessian
