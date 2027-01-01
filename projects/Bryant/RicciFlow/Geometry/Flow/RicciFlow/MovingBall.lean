/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.CompactBarrier
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.QuadraticForm

/-!
# Fixed-path control in moving Ricci-flow balls
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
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

/-- A pointwise dimensional quadratic Ricci bound from the actual Riemann norm. -/
theorem ricci_quadratic_form_le_dim_sq_rm
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (v : TangentSpace I x) :
    |ricciTensor (S.base.metric t) x v v| ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt
        (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x))) *
          (S.base.metric t).inner x v v := by
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact tensor02_quadForm_abs_le_of_unit_bound (S.base.metric t) (S.ricciAt t x)
    (fun u hu => ricci_quadratic_form_on_unit_vector_le_of_solution S x u hu) v

/-- Compactness supplies distance continuity on the closed time slab, including endpoints.
The auxiliary global bound is used only for continuity, not for any local distortion constant. -/
theorem continuousOn_edist_of_compact_flow [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (q : M) :
    ContinuousOn (fun p : ℝ × M => riemannianEDistOf (S.base.metric p.1) q p.2)
      (Icc a b ×ˢ univ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hS.continuousOn_riemannNorm.mono (prod_mono hslab subset_rfl))
  apply edistCont_Icc S hS hslab hreg (K := (Module.finrank ℝ E : ℝ) ^ 2 * C)
  intro t ht x v
  have hc := hC (t, x) ⟨ht, mem_univ _⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hc
  exact (ricci_quadratic_form_le_dim_sq_rm S t x v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
      (metric_inner_self_nonneg _ _ _))

/-- A terminally short fixed path remains in moving balls under local Ricci control.
The bound is imposed only on each moving closed ball; no global bound enters the radius. -/
theorem path_stays_in_moving_ball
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
    (hlen : riemannianPathELength (S.base.metric b) γ 0 1 <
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
      riemannianEDistOf (S.base.metric p.1) q (γ p.2)) (Icc a b ×ˢ univ) := by
    exact hcont.comp
      (continuous_id.prodMap
        (continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn)).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hall := hc.lt_of_terminal_window_improvement (R := ENNReal.ofReal R) ?_ ?_
  · intro u hu
    exact hall t ht ⟨u, hu⟩
  · intro u
    apply (hprefix b u).trans_lt (hlen.trans_le _)
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith)) hR.le).trans_eq (one_mul R)
  · intro s hs hweak u
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
    have hsubreg : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo hs.1 le_rfl
    have hpde := metricPDE_Icc S hS (hsub.trans hslab) (hsubreg.trans hreg)
    have hquad (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (v : TangentSpace I (γ r)) :
        (S.base.metric s).inner (γ r) v v ≤
          Real.exp (2 * K * |s - b|) * (S.base.metric b).inner (γ r) v v := by
      apply inner_le_exp_mul_inner_of_abs_deriv_le S.base.metric (γ r) v ?_
        (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2)
      intro w hw
      refine ⟨_, hpde w hw (γ r) v v, ?_⟩
      rw [abs_mul, abs_neg, abs_two]
      have hh := hRic w (hsub hw) (γ r) (hweak w hw ⟨r, hr.1.le, hr.2.le⟩) v
      nlinarith
    have hlenst := riemannianPathELength_le_of_quad (S.base.metric s) (S.base.metric b)
      (Real.exp_pos (2 * K * |s - b|)) γ 0 1 hquad
    rw [← Real.exp_half, show 2 * K * |s - b| / 2 = K * |s - b| by ring] at hlenst
    have hfactor : ENNReal.ofReal (Real.exp (K * |s - b|)) ≤
        ENNReal.ofReal (Real.exp (K * (b - a))) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hK
    have hbound := hlenst.trans (mul_le_mul' hfactor le_rfl)
    have hlt := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (K * (b - a)))) ENNReal.ofReal_ne_top hlen
    have he : ENNReal.ofReal (Real.exp (K * (b - a))) *
        ENNReal.ofReal (Real.exp (-(K * (b - a))) * R) = ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    rw [he] at hlt
    exact (hprefix s u).trans_lt (hbound.trans_lt hlt)

end DifferentialGeometry.PDE.RicciFlow
