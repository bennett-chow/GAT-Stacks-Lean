/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Metric.Completeness
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingScaling
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci

/-! The actual smooth buffer, harmonic equation and Ricci bound after blow-up. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The original two-ball supplies a genuine expanding smooth harmonic buffer
around the recentered basepoint, with its actual scaled metric and Ricci bound. -/
theorem IsComponentSplittingOnBall.blowup_geometry
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o x : M} {δ κ r : ℝ} (h : IsComponentSplittingOnBall g u o 2 δ)
    (hg : RiemannianMetricComplete g) (hx : x ∈ riemannianBallOf g o 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 3) κ)
    (hr : 0 < r) (A : Matrix (Fin k) (Fin k) ℝ) :
    let g' := DifferentialGeometry.scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g
    let v := fun a y => ∑ b, A a b * (r⁻¹ * (u b y - u b x))
    RiemannianMetricComplete g' ∧
    ricciBoundedBelowOn g' (riemannianBallOf g' x r⁻¹) (κ * r ^ 2) ∧
    ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v a) (riemannianBallOf g' x r⁻¹) ∧
      (∀ y ∈ riemannianBallOf g' x r⁻¹, laplacian (LeviCivita g') g' (v a) y = 0) ∧
      v a x = 0 := by
  let c := r⁻¹ ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
  let g' := DifferentialGeometry.scaleMetric c hc g
  let w := fun a y => r⁻¹ * (u a y - u a x)
  have hball (z : M) (t : ℝ) :
      riemannianBallOf g' z (r⁻¹ * t) = riemannianBallOf g z t := by
    simpa only [g', c, Real.sqrt_sq (inv_nonneg.mpr hr.le)] using
      riemannianBallOf_scaleMetric c hc g z t
  have hsmall : riemannianBallOf g' x r⁻¹ = riemannianBallOf g x 1 := by
    simpa only [mul_one] using hball x 1
  have hsub : riemannianBallOf g' x r⁻¹ ⊆ riemannianBallOf g' o (r⁻¹ * 2) := by
    rw [hsmall, hball]
    intro y hy
    change riemannianEDistOf g o y < ENNReal.ofReal 2
    have hh := ENNReal.add_lt_add
      (show riemannianEDistOf g o x < ENNReal.ofReal 1 from hx)
      (show riemannianEDistOf g x y < ENNReal.ofReal 1 from hy)
    have heq : ENNReal.ofReal 1 + ENNReal.ofReal 1 = ENNReal.ofReal 2 := by norm_num
    exact (riemannianEDistOf_triangle g o x y).trans_lt (by simpa only [heq] using hh)
  have hscaled : IsComponentSplittingOnBall g' w o (r⁻¹ * 2) δ := by
    have hh := (h.sub_const (fun a => u a x)).scaleMetric hc
    rw [show Real.sqrt c = r⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hr.le)] at hh
    have heq : (fun a => r⁻¹ • (fun y => u a y - u a x)) = w := by
      funext a y
      rfl
    rw [heq] at hh
    exact hh
  have hU : IsOpen (riemannianBallOf g' x r⁻¹) :=
    isOpen_lt (continuous_riemannianEDist g' x) continuous_const
  dsimp only
  refine ⟨hg.scaleMetric c hc, ?_, ?_⟩
  · intro y hy z
    have hyold : y ∈ riemannianBallOf g o 2 := by
      have ht := hsub hy
      rwa [hball] at ht
    have hy3 := riemannianBallOf_mono g o (by norm_num : (2 : ℝ) ≤ 3) hyold
    change (κ * r ^ 2) * (DifferentialGeometry.scaleMetric c hc g).inner y z z ≤
      ricciTensor (DifferentialGeometry.scaleMetric c hc g) y z z
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have heq : (κ * r ^ 2) * (c * g.inner y z z) = κ * g.inner y z z := by
      dsimp only [c]
      field_simp [hr.ne']
    rw [heq]
    exact hRic y hy3 z
  · intro a
    obtain ⟨hs, hh⟩ := contMDiffOn_harmonic_combination g' w hU
      (fun b => (hscaled.smooth b).mono hsub)
      (fun b y hy => hscaled.harmonic b y (hsub hy)) (A a)
    refine ⟨hs, hh, ?_⟩
    simp only [sub_self, mul_zero, Finset.sum_const_zero]
end DifferentialGeometry
