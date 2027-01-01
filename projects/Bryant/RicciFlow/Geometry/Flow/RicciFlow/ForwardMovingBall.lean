/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.MovingBall
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Forward control of initially short paths in moving balls

The local Ricci bound applies only while the path remains in the moving ball.
A compact-family first-exit argument closes that condition, including both
time endpoints. This is a geometric dependency, not a pseudolocality theorem.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {D : RealTimeInterval}

/-- An initially short fixed path stays inside the controlled moving balls
throughout the closed slab. The radius uses only the local Ricci bound. -/
theorem path_stays_in_moving_ball_of_initial_length
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (q : M)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hcont : ContinuousOn (fun p : ℝ × M => riemannianEDistOf (S.base.metric p.1) q p.2)
      (Icc a b ×ˢ univ))
    (hRic : ∀ t ∈ Icc a b, ∀ y,
      riemannianEDistOf (S.base.metric t) q y ≤ ENNReal.ofReal R →
      ∀ v : TangentSpace I y, |ricciTensor (S.base.metric t) y v v| ≤
        K * (S.base.metric t).inner y v v)
    (γ : ℝ → M) (hγ : PiecewiseContMDiffOn I 1 γ 0 1) (hstart : γ 0 = q)
    (hlen : riemannianPathELength (S.base.metric a) γ 0 1 <
      ENNReal.ofReal (Real.exp (-(K * (b - a))) * R)) :
    ∀ t ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1,
      riemannianEDistOf (S.base.metric t) q (γ u) < ENNReal.ofReal R := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let U := Icc (0 : ℝ) 1
  let : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  have hprefix (s : ℝ) (u : U) :
      riemannianEDistOf (S.base.metric s) q (γ u) ≤
        riemannianPathELength (S.base.metric s) γ 0 1 := by
    have h := riemannianEDistOf_le_riemannianPathELength (S.base.metric s) γ
      (hγ.mono_Icc le_rfl u.2.1 u.2.2) u.2.1
    rw [hstart] at h
    exact h.trans (riemannianPathELength_mono _ _ le_rfl u.2.2)
  have hc : ContinuousOn (fun p : ℝ × U =>
      riemannianEDistOf (S.base.metric p.1) q (γ p.2)) (Icc a b ×ˢ univ) :=
    hcont.comp
      (continuous_id.prodMap
        (continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn)).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hall := hc.lt_of_initial_window_improvement (R := ENNReal.ofReal R) ?_ ?_
  · intro u hu
    exact hall t ht ⟨u, hu⟩
  · intro u
    apply (hprefix a u).trans_lt (hlen.trans_le _)
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith)) hR.le).trans_eq (one_mul R)
  · intro s hs hweak u
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
    have hsubreg : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hs.2
    have hpde := metricPDE_Icc S hS (hsub.trans hslab) (hsubreg.trans hreg)
    have hquad (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (v : TangentSpace I (γ r)) :
        (S.base.metric s).inner (γ r) v v ≤
          Real.exp (2 * K * |s - a|) * (S.base.metric a).inner (γ r) v v := by
      apply inner_le_exp_mul_inner_of_abs_deriv_le S.base.metric (γ r) v ?_
        (right_mem_Icc.mpr hs.1) (left_mem_Icc.mpr hs.1)
      intro w hw
      refine ⟨_, hpde w hw (γ r) v v, ?_⟩
      rw [abs_mul, abs_neg, abs_two]
      have hh := hRic w (hsub hw) (γ r) (hweak w hw ⟨r, hr.1.le, hr.2.le⟩) v
      nlinarith
    have hlenst := riemannianPathELength_le_of_quad (S.base.metric s) (S.base.metric a)
      (Real.exp_pos (2 * K * |s - a|)) γ 0 1 hquad
    rw [← Real.exp_half, show 2 * K * |s - a| / 2 = K * |s - a| by ring] at hlenst
    have hfactor : ENNReal.ofReal (Real.exp (K * |s - a|)) ≤
        ENNReal.ofReal (Real.exp (K * (b - a))) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK
    have hbound := hlenst.trans (mul_le_mul' hfactor le_rfl)
    have hlt := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (K * (b - a)))) ENNReal.ofReal_ne_top hlen
    have he : ENNReal.ofReal (Real.exp (K * (b - a))) *
        ENNReal.ofReal (Real.exp (-(K * (b - a))) * R) = ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    rw [he] at hlt
    exact (hprefix s u).trans_lt (hbound.trans_lt hlt)

/-- An initial ball stays in every controlled moving ball. The proof uses
actual near-minimizing paths and does not require a minimizing geodesic. -/
theorem initial_ball_subset_moving_ball_of_local_ricci
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (q : M)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hcont : ContinuousOn (fun p : ℝ × M => riemannianEDistOf (S.base.metric p.1) q p.2)
      (Icc a b ×ˢ univ))
    (hRic : ∀ t ∈ Icc a b, ∀ y,
      riemannianEDistOf (S.base.metric t) q y ≤ ENNReal.ofReal R →
      ∀ v : TangentSpace I y, |ricciTensor (S.base.metric t) y v v| ≤
        K * (S.base.metric t).inner y v v) :
    ∀ t ∈ Icc a b,
      riemannianBallOf (S.base.metric a) q (Real.exp (-(K * (b - a))) * R) ⊆
        riemannianBallOf (S.base.metric t) q R := by
  intro t ht x hx
  obtain ⟨γ, h0, h1, hγ, hlen⟩ :=
    exists_riemannianPathELength_lt (S.base.metric a) q x _ hx
  have h := path_stays_in_moving_ball_of_initial_length S hS hK hR q
    hslab hreg hcont hRic γ (.of_contMDiffOn hγ.contMDiffOn) h0 hlen
    t ht 1 ⟨by norm_num, le_rfl⟩
  simpa only [h1, riemannianBallOf, Set.mem_ofPred_eq] using h

/-- A moving-ball curvature bound gives fixed initial-ball control, with an
explicit buffer and local length factor. Compactness supplies continuity only;
no global curvature bound enters the radius or the local estimate. -/
theorem curvature_bound_on_initial_ball_of_moving_bound [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b Q ρ : ℝ} (hQ : 0 ≤ Q) (hρ : 0 < ρ) (q : M)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRm : ∀ t ∈ Icc a b, ∀ y ∈ riemannianBallOf (S.base.metric t) q ρ,
      Real.sqrt (normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) ≤ Q) :
    ∀ t ∈ Icc a b, ∀ x ∈ riemannianBallOf (S.base.metric a) q
      (Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * Q * (b - a))) * (ρ / 2)),
      Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) ≤ Q := by
  have hhalf : 0 < ρ / 2 := by positivity
  have hless : ENNReal.ofReal (ρ / 2) < ENNReal.ofReal ρ :=
    (ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith)
  have hRic : ∀ t ∈ Icc a b, ∀ y,
      riemannianEDistOf (S.base.metric t) q y ≤ ENNReal.ofReal (ρ / 2) →
      ∀ v : TangentSpace I y, |ricciTensor (S.base.metric t) y v v| ≤
        ((Module.finrank ℝ E : ℝ) ^ 2 * Q) * (S.base.metric t).inner y v v := by
    intro t ht y hy v
    exact (ricci_quadratic_form_le_dim_sq_rm S t y v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRm t ht y (hy.trans_lt hless)) (sq_nonneg _))
        (metric_inner_self_nonneg _ _ _))
  have hball := initial_ball_subset_moving_ball_of_local_ricci S hS
    (mul_nonneg (sq_nonneg _) hQ) hhalf q hslab hreg
    (continuousOn_edist_of_compact_flow S hS hslab hreg q) hRic
  intro t ht x hx
  exact hRm t ht x ((hball t ht hx).trans hless)

end DifferentialGeometry.PDE.RicciFlow
