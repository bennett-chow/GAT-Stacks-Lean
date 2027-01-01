/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion
import RicciFlow.Geometry.Flow.RicciFlow.MovingBall
import RicciFlow.Pseudolocality.CurvatureVolume.Solution

/-!
# Moving balls inside an initially controlled curvature region

The full curvature cap is imposed only on the fixed initial ball. The metric
ODE and the local first-exit distance comparison give the moving ball needed
by the finite cutoff argument. No curvature bound outside the initial ball
and no terminally short path hypothesis are used.
-/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Pseudolocality
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Two-time metric comparison from a full curvature cap on a fixed region. -/
theorem metric_inner_le_exp_of_local_curvature
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b Q s t : ℝ} {Ω : Set M}
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hcap : ∀ r ∈ Icc a b, ∀ x ∈ Ω, curvatureNorm (S.base.metric r) x ≤ Q)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x : M} (hx : x ∈ Ω)
    (v : TangentSpace I x) :
    (S.base.metric s).inner x v v ≤
      Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Q) * |s - t|) *
        (S.base.metric t).inner x v v := by
  have hpde := metricPDE_Icc S hS hslab hreg
  apply inner_le_exp_mul_inner_of_abs_deriv_le S.base.metric x v ?_ hs ht
  intro r hr
  refine ⟨_, hpde r hr x v v, ?_⟩
  rw [abs_mul, abs_neg, abs_two]
  have hh := (ricci_quadratic_form_le_dim_sq_rm S r x v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcap r hr x hx) (sq_nonneg _))
      (metric_inner_self_nonneg _ _ _))
  nlinarith

/-- Moving balls inside a fixed initial ball using only its local full-curvature cap.
The same outer radius is retained for every time, including both slab faces. -/
theorem moving_ball_subset_initial_ball_of_curvature_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b Q L t : ℝ} (hQ : 0 ≤ Q) (p : M)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hcap : ∀ r ∈ Icc a b, ∀ x ∈ riemannianBallOf (S.base.metric a) p L,
      curvatureNorm (S.base.metric r) x ≤ Q)
    (ht : t ∈ Icc a b) :
    riemannianBallOf (S.base.metric t) p
        (Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * Q * (b - a))) * L) ⊆
      riemannianBallOf (S.base.metric a) p L := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hlocal : ∀ x, riemannianEDistOf (S.base.metric a) p x < ENNReal.ofReal L →
      ∀ v : TangentSpace I x, (S.base.metric a).inner x v v ≤
        Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Q) * (b - a)) *
          (S.base.metric t).inner x v v := by
    intro x hx v
    have hh := metric_inner_le_exp_of_local_curvature S hS hslab hreg hcap ha ht hx v
    have hd : |a - t| ≤ b - a := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (by positivity)))
      (metric_inner_self_nonneg _ _ _))
  have hh := riemannianEDistOf_ball_subset_of_local_quad_centered
    (S.base.metric a) (S.base.metric t) p
    (Real.exp_pos (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Q) * (b - a))) hlocal
  have heq : L / Real.sqrt (Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Q) * (b - a))) =
      Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * Q * (b - a))) * L := by
    rw [← Real.exp_half, show 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Q) * (b - a) / 2 =
      (Module.finrank ℝ E : ℝ) ^ 2 * Q * (b - a) by ring,
      div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  simpa only [heq, riemannianBallOf] using hh

end DifferentialGeometry.PDE.RicciFlow
