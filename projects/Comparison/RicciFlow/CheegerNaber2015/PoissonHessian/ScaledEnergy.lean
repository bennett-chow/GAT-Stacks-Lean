/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.Subcritical
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingScaling

/-! # Uniform mean Hessian error from quadratic approximation on a small ball -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure

theorem setAverage_smul_measure_real {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (f : X → ℝ) {d : ℝ≥0∞} (hd : d ≠ 0) (hd' : d ≠ ⊤) :
    (⨍ x in S, f x ∂d • μ) = ⨍ x in S, f x ∂μ := by
  rw [setAverage_eq,setAverage_eq,measureReal_ennreal_smul_apply,Measure.restrict_smul,
    integral_smul_measure,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have hD := (ENNReal.toReal_pos hd hd').ne'
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

/-- When a bounded Poisson correction has height O(r²), the mean square of its original
Hessian on the half ball is O(1), uniformly down to zero radius. -/
theorem mean_hessian_energy_le_of_quadratic_height (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (x : M) {r A : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hA : 0 < A)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g x (2 * r))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g x (2 * r)))
    (hb : ∀ z ∈ riemannianBallOf g x (2 * r), |f z| ≤ A * r ^ 2)
    (hΔ : ∀ z ∈ riemannianBallOf g x (2 * r), |laplacian (LeviCivita g) g f z| ≤ A) :
    (⨍ z in riemannianBallOf g x r, normSq0S g z 2 (hessTensorAt g f z)
      ∂riemannianVolumeMeasure I M g) ≤ A ^ 2 * subquadraticFactor (Module.finrank ℝ E) := by
  let c := r⁻¹ ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
  have hc1 : 1 ≤ c := one_le_pow₀ (one_le_inv_iff₀.mpr ⟨hr,hr'⟩)
  let g' := scaleMetric c hc g
  let d := c/A
  have hd : 0 < d := div_pos hc hA
  let f' := d • f
  let U := riemannianBallOf g x (2*r)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hball (s : ℝ) : riemannianBallOf g' x s = riemannianBallOf g x (s*r) := by
    have H := riemannianBallOf_scaleMetric c hc g x (s*r)
    rwa [show Real.sqrt c = r⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hr.le),
      show r⁻¹*(s*r) = s by field_simp] at H
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' x 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro z hz w
    rw [hball] at hz
    change _ * (scaleMetric c hc g).inner z w w ≤ ricciTensor (scaleMetric c hc g) z w w
    rw [ricciTensor_scaleMetric,scaleMetric_inner]
    apply le_trans _ (hRic z hz w)
    have h := mul_le_mul_of_nonneg_left hc1
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1))
        (metric_inner_self_nonneg g z w))
    nlinarith only [h]
  have hs : ContMDiffOn I 𝓘(ℝ) ∞ f' (riemannianBallOf g' x 2) := by
    rw [hball]; exact contMDiffOn_const.mul hf
  have hB (z : M) (hz : z ∈ riemannianBallOf g' x 2) : |f' z| ≤ 1 := by
    rw [hball] at hz
    change |d * f z| ≤ 1
    rw [abs_mul,abs_of_pos hd]
    apply (mul_le_mul_of_nonneg_left (hb _ hz) hd.le).trans_eq
    dsimp only [d,c]; field_simp
  have hΔ' (z : M) (hz : z ∈ riemannianBallOf g' x 2) :
      |laplacian (LeviCivita g') g' f' z| ≤ 1 := by
    have hz' := hz
    rw [hball] at hz'
    have hreg := hf.contMDiffAt (hU.mem_nhds hz')
    have hnear : ∀ᶠ w in 𝓝 z, MDifferentiableAt I 𝓘(ℝ) f w := by
      filter_upwards [hU.mem_nhds hz'] with w hw
      exact (hf.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
    have hconn : LeviCivita g' = LeviCivita g := lcConn_scaleMetric c hc g
    have hopen : IsOpen (riemannianBallOf g' x 2) :=
      isOpen_lt (continuous_riemannianEDist g' x) continuous_const
    have hgf := gradientFun_contMDiffAt g (hs.contMDiffAt (hopen.mem_nhds hz))
    rw [hconn,laplacian_scaleMetric c hc (LeviCivita g) g (hgf.mdifferentiableAt (by simp)),
      show f' = _ from rfl,laplacian_smul_at (LeviCivita g) g d hnear
        ((gradientFun_contMDiffAt g hreg).mdifferentiableAt (by simp)),
      abs_mul,abs_mul,abs_of_pos hd,abs_of_pos (inv_pos.mpr hc)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΔ z hz') hd.le)
      (inv_nonneg.mpr hc.le)).trans_eq
    dsimp only [d]; field_simp
  have hess (z : M) : hessTensorAt g' f' z = d • hessTensorAt g f z := by
    ext a
    change hessFun (scaleMetric c hc g) (d • f) z (a 0) (a 1) = _
    rw [hessFun_scaleMetric,hessFun_smul]; rfl
  have he (z : M) : normSq0S g' z 2 (hessTensorAt g' f' z) =
      A⁻¹^2 * normSq0S g z 2 (hessTensorAt g f z) := by
    rw [hess,normSq0S_scale,normSq0S_smul]
    dsimp only [d]
    field_simp
  have HH := unit_mean_hessian_le_of_exponent_le_two (hg.scaleMetric c hc) hn x hRic' hs hB hΔ'
    (by norm_num : (0:ℝ)≤2) le_rfl
  simp only [Real.rpow_ofNat,Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at HH
  change (⨍ z in riemannianBallOf g' x 1, normSq0S g' z 2 (hessTensorAt g' f' z)
    ∂riemannianVolumeMeasure I M g') ≤ _ at HH
  rw [hball,one_mul] at HH
  simp_rw [he] at HH
  have hV := volume_scaleMetric c hc g
  change riemannianVolumeMeasure I M g' = _ at hV
  rw [hV,setAverage_smul_measure_real _ _ _ (by positivity) (by finiteness)] at HH
  rw [setAverage_eq,integral_const_mul,smul_eq_mul] at HH
  rw [setAverage_eq,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left HH (sq_nonneg A)).trans' (le_of_eq ?_)
  field_simp

end DifferentialGeometry.PoissonHessian
