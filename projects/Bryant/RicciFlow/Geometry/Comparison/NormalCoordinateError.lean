/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: The DifferentialGeometry contributors, Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi

/-!
# Quantitative normal-coordinate distortion with arbitrary small error

The Jacobi calculation adapts the pinned DifferentialGeometry LocalJacobi
proof, Copyright 2026 The DifferentialGeometry contributors, Apache-2.0.
Its license and NOTICE are preserved in licenses/. The header above grants
no additional license and does not change the license of the adapted work.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Comparison

private theorem linear_gronwall_models {A s η : ℝ} (hs : 0 ≤ s)
    (herr : gronwallBound 0 (max A 1) A 1 ≤ η) :
    s + gronwallBound 0 (max A 1) (A * s) 1 ≤ (1 + η) * s ∧
      (1 - η) * s ≤ s - gronwallBound 0 (max A 1) (A * s) 1 := by
  have hscale : gronwallBound 0 (max A 1) (A * s) 1 =
      s * gronwallBound 0 (max A 1) A 1 := by
    rw [mul_comm A s, gronwallBound_zero_mul_eps]
  have hmul := mul_le_mul_of_nonneg_left herr hs
  rw [hscale]
  constructor <;> nlinarith

/-- The small Jacobi error scale is chosen before any geometric input. -/
theorem exists_uniform_jacobi_error_scale (n : ℕ) {R K η : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ s : ℝ, 0 ≤ s → s ≤ r →
      gronwallBound 0 (max (Real.sqrt (n : ℝ) * K * s ^ 2) 1)
        (Real.sqrt (n : ℝ) * K * s ^ 2) 1 ≤ η := by
  obtain ⟨κ, buffer, hκ, hbuffer, hsmall⟩ :=
    exists_gron_smallK (B₀ := η) (D := 1) hη zero_le_one
  let A := Real.sqrt (n : ℝ) * K
  let B := max A 1
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hK
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r₀ := Real.sqrt (κ / B)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hκ hB)
  refine ⟨min R r₀, lt_min hR hr₀, min_le_left _ _, ?_⟩
  intro s hs hsr
  have hsq : s ^ 2 ≤ r₀ ^ 2 := (sq_le_sq₀ hs hr₀.le).mpr
    (hsr.trans (min_le_right _ _))
  have hbound : A * s ^ 2 ≤ κ := by
    calc
      A * s ^ 2 ≤ B * s ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ B * r₀ ^ 2 := mul_le_mul_of_nonneg_left hsq hB.le
      _ = κ := by dsimp [r₀]; rw [Real.sq_sqrt (div_pos hκ hB).le]; field_simp
  have h := hsmall (mul_nonneg hA (sq_nonneg s)) hbound
  simp only [mul_one] at h
  change gronwallBound 0 (max (A * s ^ 2) 1) (A * s ^ 2) 1 ≤ η
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The actual pullback metric is arbitrarily close in quadratic form to
Euclidean metric, when the dimensionally selected Jacobi error is small. -/
theorem intrinsicFrameMetric_bounds_of_local_curvature_error
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {R K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal R →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K)
    {z : E} (hz : ‖z‖ < R)
    (herr : gronwallBound 0
      (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2) 1)
      (Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2) 1 ≤ η)
    (v : E) :
    (1 - η) ^ 2 * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I) g hEnorm p z v v ∧
      intrinsicFrameMetric (I := I) g hEnorm p z v v ≤ (1 + η) ^ 2 * ‖v‖ ^ 2 := by
  let u : TangentSpace I p := normalFrame (I := I) g p z
  let w : TangentSpace I p := normalFrame (I := I) g p v
  let A : ℝ := Real.sqrt (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) *
    K * g.inner p u u
  have hA : 0 ≤ A := by
    dsimp only [A, u]
    rw [normalFrame_normSq]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) (sq_nonneg _)
  have herror : gronwallBound 0 (max A 1) A 1 ≤ η := by
    simpa only [A, u, normalFrame_normSq, Fintype.card_fin] using herr
  obtain ⟨hmodelLe, hmodelGe⟩ :=
    linear_gronwall_models (s := ‖v‖) (norm_nonneg _) herror
  have hODE := intrinsicJacobi_ode (I := I) g hEnorm p u w hK
    (intrinsicRm04Bound_of_ball (I := I) g hEnorm p hRm hz)
  obtain ⟨hupper, hlower⟩ := intrinsicJacobi_bounds (I := I) g hEnorm p u w
    hA zero_lt_one (by simpa only [A] using hODE)
  have hupper1 := hupper 1 (by norm_num)
  have hlower1 := hlower 1 (by norm_num)
  have hwNorm : Real.sqrt (g.inner p w w) = ‖v‖ := by
    simpa only [w] using normalFrame_sqrt (I := I) g p v
  simp only [one_mul, hwNorm] at hupper1 hlower1
  let q : M := intrinsicGeodesic (I := I) g hEnorm p u 1
  let J : TangentSpace I q := intrinsicJacobi (I := I) g hEnorm p u w 1
  have hsqrtUpper : Real.sqrt (g.inner q J J) ≤ (1 + η) * ‖v‖ :=
    hupper1.trans hmodelLe
  have hsqrtLower : (1 - η) * ‖v‖ ≤ Real.sqrt (g.inner q J J) :=
    hmodelGe.trans hlower1
  have hmetricNonneg : 0 ≤ g.inner q J J := by
    rcases eq_or_ne J 0 with hJ | hJ
    · simp [hJ]
    · exact (g.pos q J hJ).le
  have hlowerSq : ((1 - η) * ‖v‖) ^ 2 ≤
      (Real.sqrt (g.inner q J J)) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hη1) (norm_nonneg v))
      (Real.sqrt_nonneg _)).2 hsqrtLower
  have hupperSq : (Real.sqrt (g.inner q J J)) ^ 2 ≤
      ((1 + η) * ‖v‖) ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg v))).2 hsqrtUpper
  rw [Real.sq_sqrt hmetricNonneg] at hlowerSq hupperSq
  have hmetric : intrinsicFrameMetric (I := I) g hEnorm p z v v = g.inner q J J := by
    rw [intrinsic_metric_jacobi (I := I) g hEnorm p z v v]
    dsimp only [q, J, u, w, intrinsicFramedExp, expMapIntrinsic]
    rw [intrinsicFrameCLM_apply]
    rfl
  rw [hmetric]
  exact ⟨by simpa only [mul_pow] using hlowerSq, by simpa only [mul_pow] using hupperSq⟩

end RicciFlow.Geometry.Comparison
