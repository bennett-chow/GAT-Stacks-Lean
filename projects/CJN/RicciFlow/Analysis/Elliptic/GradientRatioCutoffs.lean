/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.SmallGradientLaplacianCutoffs

/-!
# Cutoffs with vanishing gradient-to-value and Laplacian bounds

Squaring the actual averaged cutoffs gives `|grad χ|² ≤ ε χ` and `|Δχ| ≤ ε`,
with an explicit error tending to zero. No cutoff existence is assumed.
-/

noncomputable section
namespace DifferentialGeometry
open Bundle _root_.Manifold Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_small_gradient_ratio_laplacian_cutoffs
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) (a : ℝ) (ha : 0 < a)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * a)) :
    ∃ χ : ℕ → M → ℝ, (∀ N, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ N)) ∧
      (∀ N, HasCompactSupport (χ N)) ∧ (∀ N x, χ N x ∈ Icc (0 : ℝ) 1) ∧
      (∀ N, χ N o = 1) ∧
      (∀ N x, normGradSqFun g (χ N) x ≤
        (4 * a * ricciCutoffGapBound (Module.finrank ℝ E) / ((N : ℝ) + 1)) * χ N x) ∧
      ∀ N x, |laplacian (LeviCivita g) g (χ N) x| ≤
        (4 * a * ricciCutoffGapBound (Module.finrank ℝ E)) / ((N : ℝ) + 1) := by
  obtain ⟨f, hf, hfc, hfr, hfo, hfg, hfl⟩ :=
    exists_small_gradient_laplacian_cutoffs_scaled g hg hn o a ha hRic
  let C := a * ricciCutoffGapBound (Module.finrank ℝ E)
  have hC : 0 ≤ C := mul_nonneg ha.le (ricci_cutoff_gap_bound_pos (by omega)).le
  have hg' (N : ℕ) (x : M) : normGradSqFun g (f N) x ≤ C / ((N : ℝ) + 1) := by
    apply (hfg N x).trans
    apply div_le_div_of_nonneg_left hC (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨fun N x => f N x * f N x, fun N => (hf N).mul (hf N),
    fun N => (hfc N).mul_right, ?_, ?_, ?_, ?_⟩
  · intro N x
    obtain ⟨h0, h1⟩ := hfr N x
    exact ⟨mul_nonneg h0 h0, (mul_le_mul_of_nonneg_left h1 h0).trans
      (by simpa only [mul_one] using h1)⟩
  · intro N
    simp only [hfo, one_mul]
  · intro N x
    change g.inner x (gradientFun g (fun y => f N y * f N y) x)
      (gradientFun g (fun y => f N y * f N y) x) ≤ _
    rw [gradientFun_mul_self g ((hf N).mdifferentiable (by simp) x)]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left (hg' N x) (sq_nonneg (2 * f N x))
    change (2 * f N x) ^ 2 * g.inner x (gradientFun g (f N) x)
      (gradientFun g (f N) x) ≤ _ at hh
    convert hh using 1
    · ring
    · dsimp only [C]; ring
  · intro N x
    have hd := (hf N).mdifferentiable (by simp)
    have hgd := (gradientFun_contMDiffAt g
      ((hf N).contMDiffAt (x := x))).mdifferentiableAt (by simp)
    rw [laplacian_mul_at (LeviCivita g) g (Eventually.of_forall hd)
      (Eventually.of_forall hd) hgd hgd]
    have hN : 0 ≤ C / ((N : ℝ) + 1) := div_nonneg hC (by positivity)
    have hl := abs_le.mp (hfl N x)
    have hn0 := normGradSqFun_nonneg g (f N) x
    have hng := hg' N x
    have hlow : -(C / ((N : ℝ) + 1)) ≤
        f N x * laplacian (LeviCivita g) g (f N) x := by
      have h1 := mul_le_mul_of_nonneg_left hl.1 (hfr N x).1
      have h2 := mul_le_mul_of_nonpos_right (hfr N x).2 (neg_nonpos.mpr hN)
      dsimp only [C] at h1 h2 ⊢
      nlinarith
    have hupp : f N x * laplacian (LeviCivita g) g (f N) x ≤
        C / ((N : ℝ) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hl.2 (hfr N x).1
      have h2 := mul_le_mul_of_nonneg_right (hfr N x).2 hN
      dsimp only [C] at h1 h2 ⊢
      nlinarith
    change 0 ≤ g.inner x (gradientFun g (f N) x) (gradientFun g (f N) x) at hn0
    change g.inner x (gradientFun g (f N) x) (gradientFun g (f N) x) ≤ _ at hng
    have he : 4 * a * ricciCutoffGapBound (Module.finrank ℝ E) / ((N : ℝ) + 1) =
        4 * (C / ((N : ℝ) + 1)) := by dsimp only [C]; ring
    rw [he]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
end DifferentialGeometry

end
