/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ExhaustionComparison
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology

/-! # The limit of vector Dirichlet corrections on a cofinal sequence of levels

The comparison estimate gives convergence of the entire exhaustion with uniform
control on each sublevel. No choice of subsequence or local frame occurs in
the conclusion. Smoothness of the limit requires interior elliptic regularity.
-/

noncomputable section
open Bundle Filter Set Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- A common pointwise limit of compact Dirichlet corrections, its power decay, and
its uniform rate of convergence on each sublevel. The sections may have arbitrary
values outside their respective Dirichlet domains. -/
theorem NormalizedSmoothSoliton.vector_exhaustion_limit (h : NormalizedSmoothSoliton g f)
    {a e B : ℝ} (he : 0 < e) (ha : 2 * (1 + 2 * e) ≤ a) (hB : 0 ≤ B)
    (t : ℕ → ℝ) (hmono : Monotone t) (ht : Tendsto t atTop atTop)
    (U : ℕ → Vec) (Q : (x : M) → TangentSpace I₄ x)
    (hQ : ∀ n y, f y < t n → weightedVectorLaplacian g (-f) (U n) y = Q y)
    (hF : ∀ y, Real.sqrt (g.inner y (Q y) (Q y)) ≤ B * (a + f y) ^ (-e - 1))
    (hbd : ∀ n y, f y = t n → U n y = 0) :
    ∃ V : (x : M) → TangentSpace I₄ x, ∀ x,
      Tendsto (fun n => U n x) atTop (𝓝 (V x)) ∧
      Real.sqrt (g.inner x (V x) (V x)) ≤ (2 * B / e) * (a + f x) ^ (-e) ∧
      ∀ n, f x ≤ t n → Real.sqrt (g.inner x (V x - U n x) (V x - U n x)) ≤
        (2 * B / e) * (a + t n) ^ (-e) := by
  classical
  refine Classical.axiomOfChoice (r := fun x (v : TangentSpace I₄ x) =>
    Tendsto (fun n => U n x) atTop (𝓝 v) ∧
      Real.sqrt (g.inner x v v) ≤ (2 * B / e) * (a + f x) ^ (-e) ∧
      ∀ n, f x ≤ t n → Real.sqrt (g.inner x (v - U n x) (v - U n x)) ≤
        (2 * B / e) * (a + t n) ^ (-e)) ?_
  intro x
  let D := (tangentMetricData g x).metric
  obtain ⟨T, hT⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := Euc 4)) (by rfl)
  have hn (v : TangentSpace I₄ x) : Real.sqrt (g.inner x v v) = ‖T v‖ := by
    rw [← (tangentMetricData g x).inner_eq, ← hT, MetricFiberData.ofInnerProductSpace_inner,
      real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm]
  let b := fun n : ℕ => (2 * B / e) * (a + t n) ^ (-e)
  let Z := fun n : ℕ => T (U n x)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_rpow_neg_atTop he |>.comp
      (tendsto_atTop_add_const_left _ a ht)).const_mul (2 * B / e)
  have hdist {m n : ℕ} (hnm : n ≤ m) (hx : f x ≤ t n) : dist (Z m) (Z n) ≤ b n := by
    rw [dist_eq_norm_sub, show Z m - Z n = T (U m x - U n x) from (map_sub T _ _).symm, ← hn]
    exact h.vector_exhaustion_comparison (U n) (U m) (hmono hnm) he ha hB
      (fun y hy => (hQ m y (hy.trans_le (hmono hnm))).trans (hQ n y hy).symm)
      (fun y hy => by rw [hQ m y hy]; exact hF y) (hbd n) (hbd m) x hx
  have hcz : CauchySeq Z := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N, hN, hN'⟩ := ((hb.eventually_lt_const hε).and (ht.eventually_ge_atTop (f x))).exists
    exact ⟨N, fun n hn => (hdist hn hN').trans_lt hN⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcz
  refine ⟨T.symm z, ?_, ?_, ?_⟩
  · simpa [Z, Function.comp_def] using (T.symm.continuous.tendsto z).comp hz
  · rw [hn, T.apply_symm_apply]
    apply le_of_tendsto hz.norm
    filter_upwards [ht.eventually_ge_atTop (f x)] with n hx
    rw [show Z n = T (U n x) from rfl, ← hn]
    exact h.vector_dirichlet_decay (U n) he ha hB
      (fun y hy => by rw [hQ n y hy]; exact hF y) (hbd n) x hx
  · intro n hx
    rw [hn, map_sub, T.apply_symm_apply, ← dist_eq_norm_sub]
    apply le_of_tendsto (hz.dist (tendsto_const_nhds (x := Z n)))
    filter_upwards [eventually_ge_atTop n] with m hm using hdist hm hx

end BryantBlueprint
