/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.PoissonHessian
import RicciFlow.CheegerNaber2015.RegularityScale.RicciDoubling
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ScaledRicciCutoff

/-! # Scale-invariant interior Poisson estimates on Riemannian balls -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure Analysis RegularityScale

def poissonHessianConstant (n : ℕ) (L P : ℝ) : ℝ :=
  ((ricciCutoffBound n / 2 + ((n : ℝ) - 1)) * L ^ 2 + P ^ 2 +
    P * L * Real.sqrt (ricciCutoffBound n)) * unitDoublingFactor n

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The local scale-invariant L² estimate uses bounds on R|∇u| and R²|Δu|
on the doubled ball. Its normalized constant is independent of the ball and metric. -/
theorem ball_hessian_energy_le_of_scaled_poisson (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hRic : ricciBoundedBelowOn g univ (-((n : ℝ) - 1))) (o : M)
    {R L P : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hL : 0 ≤ L) (hP : 0 ≤ P)
    {u : M → ℝ} (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ u (riemannianBallOf g o (2 * R)))
    (hgu : ∀ x ∈ riemannianBallOf g o (2 * R), normGradSqFun g u x ≤ (L / R) ^ 2)
    (hΔu : ∀ x ∈ riemannianBallOf g o (2 * R), |laplacian (LeviCivita g) g u x| ≤ P / R ^ 2) :
    R ^ 4 * (∫ x in riemannianBallOf g o R, normSq0S g x 2 (hessTensorAt g u x)
      ∂riemannianVolumeMeasure (𝓡 n) M g) ≤
        poissonHessianConstant n L P * (riemannianVolumeMeasure (𝓡 n) M g).real
          (riemannianBallOf g o R) := by
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K := riemannianClosedBallOf g o (3 / 2 * R)
  let U := riemannianBallOf g o (2 * R)
  let B := riemannianBallOf g o R
  let D := ricciCutoffBound n
  let V := unitDoublingFactor n
  let κ := (n : ℝ) - 1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith
  have hD : 0 ≤ D := (ricci_cutoff_bound_pos (by omega : 0 < n)).le
  have hRc : ricciBoundedBelowOn g (riemannianBallOf g o (6 * R))
      (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 : ℕ) : ℝ) / R ^ 2) := by
    have h1 : -(κ) / R ^ 2 ≤ -κ := by
      apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
      have hR2 : R ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
      nlinarith [mul_le_mul_of_nonneg_left hR2 hκ]
    rw [hdim, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact fun x _ w => (mul_le_mul_of_nonneg_right h1 (metric_inner_self_nonneg g x w)).trans
      (hRic x (mem_univ x) w)
  obtain ⟨φ, hφ, _, hφK, hφrange, hφone, hφG, hφD⟩ :=
    exists_smooth_ricci_cutoff_at_radius g hg (by rwa [hdim]) o hR hRc
  simp only [hdim] at hφG hφD
  have hKU : K ⊆ U := fun y hy => (show riemannianEDistOf g o y ≤ ENNReal.ofReal (3 / 2 * R)
    from hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hb := setIntegral_hessian_energy_le_of_contMDiffOn_poisson_cutoff g
    hB.measurableSet hK hU hKU
    hu hφ hφK hφrange (fun {x} hx => hφone
      (show riemannianEDistOf g o x ≤ ENNReal.ofReal R from
        (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le)) hκ
    (div_nonneg hD (sq_nonneg R)) (div_nonneg (Real.sqrt_nonneg D) hR.le)
    (div_nonneg hL hR.le) (div_nonneg hP (sq_nonneg R))
    (fun x _ => by rw [← laplacian_levi_eq g hφ x]; exact hφD x)
    (fun x _ => by rw [div_pow, Real.sq_sqrt hD]; exact hφG x) (fun x hx => hΔu x (hKU hx))
    (fun x hx => hgu x (hKU hx)) (fun x _ => hRic x (mem_univ x))
  have hBfin (t : ℝ) : μ (riemannianBallOf g o t) ≠ ⊤ := by
    have hc : IsCompact (riemannianClosedBallOf g o t) := hg.closedEBall_isCompact _ _
    exact ((measure_mono (fun x hx => show x ∈ riemannianClosedBallOf g o t from
      (show riemannianEDistOf g o x < ENNReal.ofReal t from hx).le)).trans_lt hc.measure_lt_top).ne
  have hDB := volume_double_of_ricci_lower hn g hg hRic o hR hR1
  have hV0 : 0 ≤ V := (unitDoublingFactor_pos hn).le
  have hV : μ.real K ≤ V * μ.real B := by
    apply (measureReal_mono hKU (hBfin _)).trans
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBfin R)) hDB
    change (μ U).toReal ≤ V * (μ B).toReal
    change (μ U).toReal ≤ (ENNReal.ofReal V * μ B).toReal at h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV0] using h
  let C := (D / 2 + κ) * L ^ 2 + P ^ 2 + P * L * Real.sqrt D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcoeff : R ^ 4 * ((D / R ^ 2 / 2 + κ) * (L / R) ^ 2 + (P / R ^ 2) ^ 2 +
      P / R ^ 2 * (L / R) * (Real.sqrt D / R)) ≤ C := by
    have heq : R ^ 4 * ((D / R ^ 2 / 2 + κ) * (L / R) ^ 2 + (P / R ^ 2) ^ 2 +
        P / R ^ 2 * (L / R) * (Real.sqrt D / R)) =
        (D / 2 + κ * R ^ 2) * L ^ 2 + P ^ 2 + P * L * Real.sqrt D := by field_simp
    rw [heq]
    dsimp only [C]
    have hr2 : R ^ 2 ≤ 1 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hκ) (sq_nonneg L)]
  calc
    _ ≤ R ^ 4 * (((D / R ^ 2 / 2 + κ) * (L / R) ^ 2 + (P / R ^ 2) ^ 2 +
        P / R ^ 2 * (L / R) * (Real.sqrt D / R)) * μ.real K) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ C * μ.real K := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff ENNReal.toReal_nonneg
    _ ≤ C * (V * μ.real B) := mul_le_mul_of_nonneg_left hV hC
    _ = _ := by change _ = (C * V) * μ.real B; ring

end DifferentialGeometry
