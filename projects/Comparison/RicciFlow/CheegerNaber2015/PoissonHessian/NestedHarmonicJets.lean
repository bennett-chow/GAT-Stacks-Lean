/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.RescaledHarmonic
import RicciFlow.CheegerNaber2015.PoissonHessian.SimilarityJets
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius

/-! # Scale-uniform Hessian oscillations of true harmonic comparison increments -/

noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  HarmonicRadius
universe u

variable {n : ℕ}
local notation "Xn" => Coordinates n

theorem chart_edist_toReal_le {M : Type*} [TopologicalSpace M] [ChartedSpace Xn M]
    [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph Xn M} {r m L : ℝ} (h : IsEllipticChart g m L o r φ)
    {z w : Xn} (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) :
    (riemannianEDistOf g (φ z) (φ w)).toReal ≤ L * ‖z-w‖ := by
  have H := h.chart.edist_map_le h.ellipticity hz hw
  have H' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top z w)) H
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal h.ellipticity.upper_nonneg,edist_dist,
    dist_eq_norm,ENNReal.toReal_ofReal (norm_nonneg _)] using H'

/-- Two derivatives exactly balance quadratic height. Every harmonic comparison supported in
the indicated original ball enjoys this interior estimate in the one fixed chart. -/
theorem exists_nested_harmonic_hessian_control [NeZero (Module.finrank ℝ Xn)]
    (m : ℝ) {L V : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧ ∃ K : ℝ≥0,
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_ : RiemannianMetricComplete g) {o : M} {φ : OpenPartialHomeomorph Xn M},
      IsEllipticChart g m L o 1 φ → ∀ (a : Xn), ‖a‖ ≤ 1 / 2 → ∀ (c : ℝ), 0 < c → c ≤ 1 →
      ricciBoundedBelowOn g (riemannianBallOf g (φ a) c) (-((n - 1 : ℕ) : ℝ)) →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g (φ a) c) →
      (∀ y ∈ riemannianBallOf g (φ a) c, laplacian (LeviCivita g) g f y = 0) →
      (∀ y ∈ riemannianBallOf g (φ a) c, |f y| ≤ V * c ^ 2) →
      ∀ x ∈ closedBall a (t * c),
        ‖fderiv ℝ (fderiv ℝ (f ∘ φ)) x‖ ≤ K ∧
          ‖fderiv ℝ (fderiv ℝ (f ∘ φ)) x - fderiv ℝ (fderiv ℝ (f ∘ φ)) a‖ ≤
            K * (‖x - a‖ / c) ^ (α : ℝ) := by
  let s := 1 / (8*(1+L))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s ≤ 1/4 := by
    dsimp [s]
    apply (div_le_iff₀ (by positivity : 0 < 8*(1+L))).mpr
    linarith
  have hLs : L*s ≤ 1/4 := by
    dsimp [s]
    rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 8*(1+L))]
    linarith
  obtain ⟨t,ht,hts,K,H⟩ := exists_uniform_harmonic_hessian.{u} (n := n) m L V
    (harmonicSlopeFactor n * V) hs hα hα'
  refine ⟨t,ht,hts.le.trans hs',K,?_⟩
  intro M _ _ _ _ _ _ g hg o φ h a ha c hc hc1 hRic f hf hh hb
  let d := c⁻¹ ^ 2
  let G := scaleMetric d (sq_pos_of_pos (inv_pos.mpr hc)) g
  let ψ := precomposeSimilarity φ c hc a
  let f' := d • f
  let B := riemannianBallOf g (φ a) c
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g _) continuous_const
  have hmap (z : Xn) (hz : z ∈ ball 0 s) : c • z + a ∈ ball 0 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    linarith [mul_le_mul_of_nonneg_right hc1 (norm_nonneg z)]
  have hψ : IsEllipticChart G m L (φ a) s ψ :=
    h.similarity c hc a hs ((mul_le_mul_of_nonneg_left hc1 hs.le).trans (by linarith)) hmap
  have hac : a ∈ ball 0 1 := mem_ball_zero_iff.mpr (by linarith)
  have hdist (z : Xn) (hz : z ∈ ball 0 s) :
      (riemannianEDistOf g (φ a) (ψ z)).toReal ≤ c/4 := by
    have H' := chart_edist_toReal_le h hac (hmap z hz)
    rw [show a-(c • z+a) = -(c • z) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      at H'
    rw [mem_ball_zero_iff] at hz
    apply H'.trans
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.le hL) hc.le
    nlinarith only [this,mul_le_mul_of_nonneg_left hLs hc.le]
  have himg : ψ '' ball 0 s ⊆ B := by
    rintro y ⟨z,hz,rfl⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g _ _)).mpr
      ((hdist z hz).trans_lt (by linarith))
  have hf' : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f' (ψ '' ball 0 s) := contMDiffOn_const.mul (hf.mono himg)
  have hscaled (y : M) (hy : y ∈ ψ '' ball 0 s) :=
    quadratic_harmonic_rescale hB hf hh hc (himg hy)
  have hbound (z : Xn) (hz : z ∈ ball 0 s) : |f' (ψ z)| ≤ V := by
    change |d*f (ψ z)| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hb _ (himg ⟨z,hz,rfl⟩)) (sq_nonneg _)).trans_eq
      (by field_simp [d])
  have hgrad (z : Xn) (hz : z ∈ ball 0 s) :
      Real.sqrt (normGradSqFun G f' (ψ z)) ≤ harmonicSlopeFactor n * V := by
    rw [(hscaled _ ⟨z,hz,rfl⟩).2]
    have hy : ψ z ∈ riemannianClosedBallOf g (φ a) (c/4) :=
      (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g _ _)
        (by positivity)).mpr (hdist z hz)
    have hgg := sqrt_gradient_le_of_harmonic_height hg (φ a) hc hc1 (mul_nonneg hV hc.le)
      hf hh (c := 0) (fun y hy => by rw [sub_zero]; exact (hb y hy).trans_eq (by ring))
      (by simpa only [finrank_euclideanSpace_fin] using hRic) hy
    rw [finrank_euclideanSpace_fin] at hgg
    exact (mul_le_mul_of_nonneg_left hgg (inv_nonneg.mpr hc.le)).trans_eq (by field_simp)
  obtain ⟨hb',hH⟩ := H hψ f' hf' (fun y hy => (hscaled y hy).1) hbound hgrad
  have he : f' ∘ ψ = fun z : Xn => c⁻¹^2 • (f ∘ φ) (c • z+a) := rfl
  rw [he] at hb' hH
  intro x hx
  refine ⟨?_,hessian_holder_from_rescale (f ∘ φ) a hc ht.le hH hx⟩
  let y := c⁻¹ • (x-a)
  have hy : y ∈ closedBall 0 t := by
    rw [mem_closedBall_zero_iff,show y = _ from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc),← div_eq_inv_mul,div_le_iff₀ hc]
    exact mem_closedBall_iff_norm.mp hx
  have H' := hb' y hy
  rw [hessian_quadratic_rescale _ hc.ne',show c • y + a = x by
    dsimp only [y]; rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul,sub_add_cancel]] at H'
  exact H'

end DifferentialGeometry.PoissonHessian
