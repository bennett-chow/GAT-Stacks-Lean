/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RicciCutoffGap
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Cutoff

/-!
# Actual nested cutoffs for local Ricci Moser iteration

A genuine Ricci cutoff and the pinned scalar cutoff profile construct a sequence
with compact support in the half ball, equal to one on the quarter ball.
Neighboring powers and gradients have the exact domination needed for iteration;
the common coefficient depends only on dimension and the fixed cutoff profile.
-/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Moser
  _root_.DifferentialGeometry.Analysis.Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]

omit [I.Boundaryless] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem tsupport_spatialMoserCutoff_subset
    (g : SmoothRiemannianMetric I M) (ρ : SmoothScalar g) (k : ℕ) :
    tsupport (spatialMoserCutoff ρ k).toFun ⊆ tsupport ρ.toFun := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hxρ
  have hzero := image_eq_zero_of_notMem_tsupport hxρ
  have hlevel : 0 ≤ moserCutoffLevel k := by
    dsimp [moserCutoffLevel]
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  exact hx (spatialMoserCutoff_eq_zero_of_le_level (by rw [hzero]; exact hlevel))

/-- An actual compact cutoff sequence on the half ball, equal to one on the
quarter ball, with the neighboring-power and gradient bounds for Moser iteration. -/
theorem exists_local_ricci_moser_cutoffs
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    let C := 256 * CutoffProfile.derivBound ^ 2 * ricciCutoffGapBound (Module.finrank ℝ E)
    ∃ χ : ℕ → M → ℝ,
      (∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ k)) ∧
      (∀ k, HasCompactSupport (χ k)) ∧
      (∀ k, tsupport (χ k) ⊆ riemannianBallOf g o (1 / 2)) ∧
      (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, EqOn (χ k) (fun _ => 1) (riemannianClosedBallOf g o (1 / 4))) ∧
      (∀ k x, χ (k + 1) x ^ 2 ≤ χ k x ^ 2) ∧
      (∀ k x (p : ℝ), χ (k + 2) x ^ 2 ≤ χ (k + 1) x ^ p) ∧
      (∀ k x, normGradSqFun g (χ (k + 1)) x ≤ C * 4 ^ k * χ k x ^ 2) := by
  obtain ⟨ρ, hρ, hc, hs, hrange, hone, hgrad, _⟩ :=
    exists_smooth_ricci_cutoff_between_radii g hg hn o
      (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hRic
  let ρs : SmoothScalar g := ⟨ρ, hρ⟩
  let χ := fun k => (spatialMoserCutoff ρs k).toFun
  have hsupport (k : ℕ) : tsupport (χ k) ⊆ tsupport ρ :=
    tsupport_spatialMoserCutoff_subset g ρs k
  have hB : 0 ≤ 16 * ricciCutoffGapBound (Module.finrank ℝ E) :=
    mul_nonneg (by norm_num) (ricci_cutoff_gap_bound_pos (by omega)).le
  have hgrad' (x : M) : g.inner x (gradFun g ρs.toFun x) (gradFun g ρs.toFun x) ≤
      16 * ricciCutoffGapBound (Module.finrank ℝ E) := by
    change normGradSqFun g ρ x ≤ _
    calc
      _ ≤ ricciCutoffGapBound (Module.finrank ℝ E) / (1 / 2 - 1 / 4) ^ 2 := hgrad x
      _ = 16 * ricciCutoffGapBound (Module.finrank ℝ E) := by ring
  refine ⟨χ, fun k => (spatialMoserCutoff ρs k).smooth,
    fun k => hc.of_isClosed_subset (isClosed_tsupport _) (hsupport k), ?_,
    spatialMoserCutoff_mem_Icc ρs, ?_, spatialMoserCutoff_succ_sq_le ρs,
    spatialMoserCutoff_add_two_sq_le_rpow ρs, ?_⟩
  · intro k x hx
    have h := hs (hsupport k hx)
    change riemannianEDistOf g o x < ENNReal.ofReal (1 / (2 : ℝ))
    apply h.trans_lt
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  · intro k x hx
    apply spatialMoserCutoff_eq_one_of_level_le
    change moserCutoffLevel (k + 1) ≤ ρ x
    rw [hone hx]
    exact (moserCutoffLevel_lt_one _).le
  · intro k x
    have h := spatialMoserCutoff_succ_gradient_le g ρs hB hgrad' k x
    change normGradSqFun g (χ (k + 1)) x ≤ _ at h
    apply h.trans_eq
    rw [div_eq_mul_inv, moserCutoffWidth_succ_inv_sq]
    dsimp only [χ]
    ring
end DifferentialGeometry.Analysis.Parabolic
