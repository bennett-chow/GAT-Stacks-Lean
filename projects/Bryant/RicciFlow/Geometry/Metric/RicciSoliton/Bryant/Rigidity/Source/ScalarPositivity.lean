/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.Normalization

/-! # Positivity of scalar curvature from a cylindrical end

A nonpositive value and strict positivity outside a compact set force a global minimum.
Hamilton's scalar identity and the strong minimum principle then give a contradiction.
The argument precedes normalization.
-/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- On a connected soliton chart an attained scalar minimum forces constant scalar. -/
theorem scalar_eq_of_attained_min (hsol : gradientRicciSoliton g (-f) 0) (p : M)
    (hp : ∀ x, metricScalarAt g p ≤ metricScalarAt g x) (q : M) :
    metricScalarAt g q = metricScalarAt g p := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let u := R - ContMDiffMap.const (R p)
  have hX (s : Set M) (hs : IsCompact s) : ∃ C ≥ 0, ∀ y ∈ s,
      g.inner y (gradFun g f y) (gradFun g f y) ≤ C := by
    obtain ⟨K, hK⟩ := hs.bddAbove_image (normGradSqFun_continuous g f.contMDiff).continuousOn
    exact ⟨max K 0, le_max_right .., fun y hy => (hK ⟨y, hy, rfl⟩).trans (le_max_left ..)⟩
  have hL (y : M) : laplacian (LeviCivita g) g u y +
      g.inner y (gradFun g f y) (gradientFun g u y) ≤ 0 * u y := by
    have h := gradientRicciSoliton_weightedLaplacian_scalar hsol y
    change weightedLaplacian g (-f) R y = _ at h
    have hle : weightedLaplacian g (-f) u y ≤ 0 := by
      rw [weightedLaplacian_sub_const, h, zero_mul, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (normSq0S_nonneg g y 2 _))
    rw [weightedLaplacian_apply] at hle
    have hn : gradFun g (⇑(-f)) y = -gradFun g f y :=
      Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) y)
    rw [hn, map_neg, neg_apply, sub_neg_eq_add] at hle
    rw [laplacian_levi_eq g u.contMDiff y]
    simp only [zero_mul, gradient_eq_gradFun]
    change ΔG g u y + g.inner y (gradFun g f y) (gradFun g u y) ≤ 0
    exact hle
  have hz := BryantComparison.strong_minimum g (gradFun g f) 0 u hX
    (fun y => sub_nonneg.mpr (hp y)) hL p (sub_self _)
  exact sub_eq_zero.mp (hz q)

theorem positive_scalar_of_positive_end [NoncompactSpace M] (hsol : gradientRicciSoliton g (-f) 0)
    (hend : ∀ᶠ x in cocompact M, 0 < metricScalarAt g x) (x : M) : 0 < metricScalarAt g x := by
  by_contra! hx
  obtain ⟨p, hp⟩ := (metricScalar_smooth g).continuous.exists_forall_le' x
    (hend.mono fun _ h => hx.trans h.le)
  obtain ⟨q, hq⟩ := hend.exists
  linarith [scalar_eq_of_attained_min hsol p hp q, hp x]

end BryantBlueprint
