/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.MetricComparison
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFiniteCover

/-! # Pointwise growth for one ambient product -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A single smooth nonnegative ambient function suffices.
The lower metric comparison is assumed only on its positive
open set and the given set of clocks. -/
def nativeDiscLogGrowthContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (Ω : TopologicalSpace.Opens X) (R : X → ℝ) (T : Set ℝ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (N : ℕ),
    (∀ p, p ∈ Ω ↔ 0 < R p) → (∀ x : Ω, R x ≤ 1) → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ R →
    let L := fun x : Ω => 1 - Real.log (R x)
    (∀ t ∈ T, ∀ x : Ω, ∀ u, Real.exp (-(N : ℝ) * L x) *
      (h.restrictOpen Ω).inner x u u ≤ (g t).inner x u u) →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ L ∧ (∀ x, 1 ≤ L x) ∧
    (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ T, ∀ x,
      normGradSqFun (g t) L x ≤ C * Real.exp (C * L x)

private theorem log_cost {r n B C : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hc : 1 ≤ C) (hn : n + 2 ≤ C) (hb : B ≤ C) :
    r⁻¹ ^ 2 * (Real.exp (n * (1 - Real.log r)) * B) ≤
      C * Real.exp (C * (1 - Real.log r)) := by
  let L := 1 - Real.log r
  have hl : 1 ≤ L := by unfold L; linarith only [Real.log_nonpos hr.le hr']
  have he : r⁻¹ ^ 2 = Real.exp (-(2 * Real.log r)) := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hr, mul_inv, sq]
  rw [he, mul_left_comm, ← mul_assoc, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le |>.trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hc)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hn (zero_le_one.trans hl)
  unfold L at h
  linarith only [h]

/-- Restrict the gradient of the smooth ambient product.
Its logarithmic derivative costs two additional powers in
the squared estimate. -/
theorem native_disc_log_growth : nativeDiscLogGrowthContract := by
  intro X E _ _ _ _ _ _ _ _ Ω R T h g N ho hr hs L hg
  let f := fun x : Ω => R x
  have hp (x : Ω) : 0 < f x := (ho _).mp x.property
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := hs.comp contMDiff_subtype_val
  refine ⟨contMDiff_const.sub (fun x =>
    (Real.contDiffAt_log.mpr (hp x).ne').contMDiffAt.comp x (hf x)), ?_, ?_, ?_⟩
  · intro x
    unfold L
    linarith only [Real.log_nonpos (hp x).le (hr x)]
  · intro z
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' {x : Ω | L x ≤ z} = {p | Real.exp (1 - z) ≤ R p} := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        apply (Real.le_log_iff_exp_le (hp x)).mp
        exact sub_le_comm.mp hx
      · intro hx
        have hp' := (Real.exp_pos (1 - z)).trans_le hx
        exact ⟨⟨p, (ho _).mpr hp'⟩, sub_le_comm.mp ((Real.le_log_iff_exp_le hp').mpr hx), rfl⟩
    rw [he]
    exact (isClosed_le continuous_const hs.continuous).isCompact
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (normGradSqFun_continuous h hs).continuousOn
  let C := max 1 (max ((N : ℝ) + 2) B)
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C, hc, ?_⟩
  intro t ht x
  have hbound (u : TangentSpace 𝓘(ℝ, E) x) :
      (h.restrictOpen Ω).inner x u u ≤ Real.exp ((N : ℝ) * L x) * (g t).inner x u u := by
    have he := hg t ht x u
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at he
    exact he
  have hd : normGradSqFun (g t) f x ≤
      Real.exp ((N : ℝ) * L x) * normGradSqFun (h.restrictOpen Ω) f x :=
    inner_gradFun_le_of_metric_lower_bound (h.restrictOpen Ω) (g t) f x _ hbound
  have hrest : normGradSqFun (h.restrictOpen Ω) f x = normGradSqFun h R (x : X) := by
    have h' := gradFun_restrictOpen h Ω R x (hs.mdifferentiable (by simp) x)
    rw [mfderiv_subtype_val_apply] at h'
    rw [normGradSqFun_def, normGradSqFun_def, SmoothRiemannianMetric.restrictOpen_inner]
    rw [show gradFun (h.restrictOpen Ω) f x = gradFun h R (x : X) from h']
  have hlog := (Real.hasDerivAt_log (hp x).ne').const_sub 1
  have he : normGradSqFun (g t) L x = (f x)⁻¹ ^ 2 * normGradSqFun (g t) f x := by
    change normGradSqFun (g t) (fun y => 1 - Real.log (f y)) x = _
    rw [normGradSqFun_def, gradFun_comp (g t) hlog.differentiableAt
      (hf.mdifferentiable (by simp) x), hlog.deriv, normGradSqFun_def]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
    (log_cost (hp x) (hr x) hc ((le_max_left _ _).trans (le_max_right _ _)) ?_)
  rw [hrest]
  exact (le_abs_self _).trans ((show |normGradSqFun h R (x : X)| ≤ B by
    simpa only [Real.norm_eq_abs] using hb x (mem_univ _)).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

end DifferentialGeometry.PDE.RicciFlow
end
