/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarTailCutoffCalculus
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # The pointwise error from switching the scalar weight to one

Source: `VolumeDichotomy02.tex`, equation `eq:scalar-cut`. The two actual
cutoff terms have the transition size `S^(2-p)`. The integrated product
identity and removal of exterior cutoffs are separate obligations.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- The two derivative terms in `eq:scalar-cut` have the claimed scalar
power. No estimate on their sum is a hypothesis. -/
theorem scalar_tail_cutoff_error_abs_le (g : SmoothRiemannianMetric I M)
    (f S ξ : C^∞⟮I, M; ℝ⟯) (x : M) {p C A K : ℝ} (hp : p ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hS : 1 ≤ S x)
    (hSgrad : Real.sqrt (normGradSqFun g S x) ≤ A * S x * Real.sqrt (S x))
    (hξgrad : Real.sqrt (normGradSqFun g ξ x) ≤ K * Real.sqrt (S x))
    (hξlap : |weightedLaplacian g f ξ x| ≤ K * S x) :
    |-(C * S x ^ (-p) * S x / 2 - 1) * weightedLaplacian g f ξ x -
      (C * S x ^ (-p)) * g.inner x (gradientFun g S x) (gradientFun g ξ x)| ≤
      (K * (C / 2 + 1) + C * A * K) * S x ^ (2 - p) := by
  have hspos : 0 < S x := by linarith
  have hpow0 : 0 ≤ S x ^ (-p) := Real.rpow_nonneg hspos.le _
  have hpow1 : 1 ≤ S x ^ (1 - p) := Real.one_le_rpow hS (by linarith)
  have hpowmul : S x ^ (-p) * S x = S x ^ (1 - p) := by
    calc
      _ = S x ^ (-p) * S x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = S x ^ (-p + 1) := (Real.rpow_add hspos _ _).symm
      _ = _ := by congr 1; ring
  have hpowmul2 : S x ^ (1 - p) * S x = S x ^ (2 - p) := by
    calc
      _ = S x ^ (1 - p) * S x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = S x ^ ((1 - p) + 1) := (Real.rpow_add hspos _ _).symm
      _ = _ := by congr 1; ring
  have hcoeff : |C * S x ^ (-p) * S x / 2 - 1| ≤
      (C / 2 + 1) * S x ^ (1 - p) := by
    have hab := abs_sub (C * S x ^ (-p) * S x / 2) 1
    rw [abs_of_nonneg (show 0 ≤ C * S x ^ (-p) * S x / 2 by positivity), abs_one] at hab
    rw [show C * S x ^ (-p) * S x / 2 = C / 2 * S x ^ (1 - p) by
      rw [← hpowmul]; ring] at hab ⊢
    nlinarith
  have hinner : |g.inner x (gradientFun g S x) (gradientFun g ξ x)| ≤
      A * K * S x ^ 2 := by
    have hh := (Riemannian.abs_inner_le_sqrt_mul_sqrt g x
      (gradientFun g S x) (gradientFun g ξ x)).trans
      (mul_le_mul hSgrad hξgrad (Real.sqrt_nonneg _) (by positivity))
    convert hh using 1
    rw [show A * S x * Real.sqrt (S x) * (K * Real.sqrt (S x)) =
      A * K * S x * Real.sqrt (S x) ^ 2 by ring, Real.sq_sqrt hspos.le]
    ring
  have hfirst : |(C * S x ^ (-p) * S x / 2 - 1) * weightedLaplacian g f ξ x| ≤
      K * (C / 2 + 1) * S x ^ (2 - p) := by
    calc
      _ = |C * S x ^ (-p) * S x / 2 - 1| * |weightedLaplacian g f ξ x| := abs_mul _ _
      _ ≤ ((C / 2 + 1) * S x ^ (1 - p)) * (K * S x) :=
        mul_le_mul hcoeff hξlap (abs_nonneg _) (by positivity)
      _ = _ := by rw [← hpowmul2]; ring
  have hsecond : |(C * S x ^ (-p)) *
      g.inner x (gradientFun g S x) (gradientFun g ξ x)| ≤
      C * A * K * S x ^ (2 - p) := by
    calc
      _ = C * S x ^ (-p) * |g.inner x (gradientFun g S x) (gradientFun g ξ x)| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hC hpow0)]
      _ ≤ C * S x ^ (-p) * (A * K * S x ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg hC hpow0)
      _ = _ := by rw [← hpowmul2, ← hpowmul]; ring
  have hh := abs_add_le
    ((C * S x ^ (-p) * S x / 2 - 1) * weightedLaplacian g f ξ x)
    ((C * S x ^ (-p)) * g.inner x (gradientFun g S x) (gradientFun g ξ x))
  rw [show -(C * S x ^ (-p) * S x / 2 - 1) * weightedLaplacian g f ξ x -
      C * S x ^ (-p) * g.inner x (gradientFun g S x) (gradientFun g ξ x) =
      -((C * S x ^ (-p) * S x / 2 - 1) * weightedLaplacian g f ξ x +
        C * S x ^ (-p) * g.inner x (gradientFun g S x) (gradientFun g ξ x)) by ring, abs_neg]
  nlinarith

/-- Both intrinsic derivatives vanish outside the closed scalar
transition. This supplies the actual support needed for its integral. -/
theorem scalarTailCutoffMap_derivatives_zero_outside_transition
    (g : SmoothRiemannianMetric I M) (f S V : C^∞⟮I, M; ℝ⟯)
    (hV : ∀ x, 0 < V x) (x : M)
    (hx : ¬ (Real.sqrt (V x) ≤ S x ∧ S x ≤ 2 * Real.sqrt (V x))) :
    gradientFun g (scalarTailCutoffMap S V hV) x = 0 ∧
      weightedLaplacian g f (scalarTailCutoffMap S V hV) x = 0 := by
  let q := scalarTailRatio S V hV
  let ξ := scalarTailCutoffMap S V hV
  have hroot : 0 < Real.sqrt (V x) := Real.sqrt_pos.mpr (hV x)
  have hloc : ∃ c : ℝ, (ξ : M → ℝ) =ᶠ[𝓝 x] fun _ => c := by
    by_cases hlo : S x < Real.sqrt (V x)
    · have hq : q x < 1 := by
        rw [scalarTailRatio_eq_div_sqrt]
        exact (div_lt_one hroot).2 hlo
      refine ⟨1, ?_⟩
      filter_upwards [q.contMDiff.continuous.continuousAt.eventually (gt_mem_nhds hq)] with y hy
      exact scalarTailCutoff_one hy.le
    · have hhi : 2 * Real.sqrt (V x) < S x := by
        by_contra hh
        exact hx ⟨le_of_not_gt hlo, le_of_not_gt hh⟩
      have hq : 2 < q x := by
        rw [scalarTailRatio_eq_div_sqrt]
        exact (lt_div_iff₀ hroot).2 hhi
      refine ⟨0, ?_⟩
      filter_upwards [q.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hq)] with y hy
      exact scalarTailCutoff_zero hy.le
  obtain ⟨c, hc⟩ := hloc
  obtain ⟨hlap, hgrad⟩ := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hc
  refine ⟨hgrad, ?_⟩
  have hbridge : laplacian (LeviCivita g) g (ξ : M → ℝ) x = ΔG g ξ x :=
    laplacian_levi_eq g ξ.contMDiff x
  change weightedLaplacian g f ξ x = 0
  rw [weightedLaplacian_apply, ← hbridge, hlap]
  change 0 - g.inner x (gradientFun g f x) (gradientFun g ξ x) = 0
  rw [hgrad]
  simp

end RicciFlow.VolumeDichotomy
