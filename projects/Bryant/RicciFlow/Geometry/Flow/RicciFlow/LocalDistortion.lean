/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import RicciFlow.Geometry.Metric.LocalBallComparison
import RicciFlow.Analysis.Calculus.IntervalDisplacement

/-!
# Sharp local Ricci-flow metric and path distortion (ER-RICCI-local-distortion)

Integrated iteration136 lem:local-distortion; reconstruction of the local
distance input to Bamler arXiv:2008.07093v3 Section9. Actual local Ricci norm,
exact time supremum, endpoints, piecewise C1 paths and sharp first-exit radius
are retained. No curvature control outside the reference ball is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology BigOperators
open Real (timeDisplacementSup abs_sub_le_timeDisplacementSup)
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The intrinsic Hilbert-Schmidt Ricci norm gives a sharp quadratic-form bound. -/
theorem ricci_quadratic_form_le_of_norm_le [T2Space M] [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t K : ℝ} (x : M) (v : TangentSpace I x)
    (hRic : Real.sqrt (normSq0S (S.base.metric t) x 2 (S.ricciAt t x)) ≤ K) :
    |ricciTensor (S.base.metric t) x v v| ≤ K * (S.base.metric t).inner x v v := by
  have heval := abs_apply_le_norm0S (S.base.metric t) x 2 (S.ricciAt t x) (vec2 v v)
  have h : |S.ricciAt t x (vec2 v v)| ≤
      Real.sqrt (normSq0S (S.base.metric t) x 2 (S.ricciAt t x)) *
        (Real.sqrt ((S.base.metric t).inner x v v) *
          Real.sqrt ((S.base.metric t).inner x v v)) := by
    simpa [Fin.prod_univ_two,vec2,sq] using heval
  rw [Real.mul_self_sqrt (metric_inner_self_nonneg (S.base.metric t) x v)] at h
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact h.trans (mul_le_mul_of_nonneg_right hRic (metric_inner_self_nonneg _ _ _))

variable [I.Boundaryless] [T2Space M]

/-- Sharp two-time metric comparison at every point of a fixed local region. -/
theorem metric_inner_le_exp_of_local_ricci_norm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K s t : ℝ} {Ω : Set M}
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω,
      Real.sqrt (normSq0S (S.base.metric r) x 2 (S.ricciAt r x)) ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x : M} (hx : x ∈ Ω)
    (v : TangentSpace I x) :
    (S.base.metric s).inner x v v ≤
      Real.exp (2 * K * |s-t|) * (S.base.metric t).inner x v v := by
  have hpde := metricPDE_Icc S hS hslab hreg
  apply inner_le_exp_mul_inner_of_abs_deriv_le S.base.metric x v ?_ hs ht
  intro r hr
  refine ⟨_,hpde r hr x v v,?_⟩
  rw [abs_mul,abs_neg,abs_two]
  have h := ricci_quadratic_form_le_of_norm_le S x v (hRic r hr x hx)
  nlinarith

/-- Local two-sided metric comparison with the exact time separation. -/
theorem metric_comparison_of_local_ricci_norm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K s t : ℝ} {Ω : Set M}
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω,
      Real.sqrt (normSq0S (S.base.metric r) x 2 (S.ricciAt r x)) ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x : M} (hx : x ∈ Ω)
    (v : TangentSpace I x) :
    Real.exp (-(2 * K * |s-t|)) * (S.base.metric t).inner x v v ≤
        (S.base.metric s).inner x v v ∧
      (S.base.metric s).inner x v v ≤
        Real.exp (2 * K * |s-t|) * (S.base.metric t).inner x v v := by
  refine ⟨?_,metric_inner_le_exp_of_local_ricci_norm S hS hslab hreg hRic hs ht hx v⟩
  have h := metric_inner_le_exp_of_local_ricci_norm S hS hslab hreg hRic ht hs hx v
  rw [abs_sub_comm t s] at h
  calc
    _ ≤ Real.exp (-(2 * K * |s-t|)) *
        (Real.exp (2 * K * |s-t|) * (S.base.metric s).inner x v v) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

/-- Uniform local comparison using exactly the supremum from the blueprint. -/
theorem metric_comparison_of_local_ricci_norm_sup
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K t t₀ : ℝ} {Ω : Set M} (hK : 0 ≤ K)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω,
      Real.sqrt (normSq0S (S.base.metric r) x 2 (S.ricciAt r x)) ≤ K)
    (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) {x : M} (hx : x ∈ Ω)
    (v : TangentSpace I x) :
    Real.exp (-(2 * K * timeDisplacementSup a b t₀)) * (S.base.metric t₀).inner x v v ≤
        (S.base.metric t).inner x v v ∧
      (S.base.metric t).inner x v v ≤
        Real.exp (2 * K * timeDisplacementSup a b t₀) * (S.base.metric t₀).inner x v v := by
  have h := metric_comparison_of_local_ricci_norm S hS hslab hreg hRic ht ht₀ hx v
  have hd := mul_le_mul_of_nonneg_left (abs_sub_le_timeDisplacementSup (t₀ := t₀) ht)
    (show 0 ≤ 2*K by positivity)
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hd))
    (metric_inner_self_nonneg _ _ _)).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd)
      (metric_inner_self_nonneg _ _ _))⟩

/-- Every path staying in the controlled region has the sharp upper length factor. -/
theorem pathELength_le_exp_of_local_ricci_norm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K s t u v : ℝ} {Ω : Set M}
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω,
      Real.sqrt (normSq0S (S.base.metric r) x 2 (S.ricciAt r x)) ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (gamma : ℝ → M) (hstay : ∀ r ∈ Ioo u v, gamma r ∈ Ω) :
    riemannianPathELength (S.base.metric s) gamma u v ≤
      ENNReal.ofReal (Real.exp (K*|s-t|)) * riemannianPathELength (S.base.metric t) gamma u v := by
  have h := riemannianPathELength_le_of_quad (S.base.metric s) (S.base.metric t)
    (Real.exp_pos (2*K*|s-t|)) gamma u v
    (fun r hr w =>
      metric_inner_le_exp_of_local_ricci_norm S hS hslab hreg hRic hs ht (hstay r hr) w)
  rw [← Real.exp_half,show 2*K*|s-t|/2 = K*|s-t| by ring] at h
  exact h

/-- Both length inequalities hold in ENNReal, so no finiteness is silently assumed. -/
theorem pathELength_comparison_of_local_ricci_norm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K s t u v : ℝ} {Ω : Set M}
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω,
      Real.sqrt (normSq0S (S.base.metric r) x 2 (S.ricciAt r x)) ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (gamma : ℝ → M) (hstay : ∀ r ∈ Ioo u v, gamma r ∈ Ω) :
    riemannianPathELength (S.base.metric s) gamma u v ≤
        ENNReal.ofReal (Real.exp (K*|s-t|)) * riemannianPathELength (S.base.metric t) gamma u v ∧
      riemannianPathELength (S.base.metric t) gamma u v ≤
        ENNReal.ofReal (Real.exp (K*|s-t|)) *
          riemannianPathELength (S.base.metric s) gamma u v := by
  refine ⟨pathELength_le_exp_of_local_ricci_norm S hS hslab hreg hRic hs ht gamma hstay,?_⟩
  simpa only [abs_sub_comm t s] using
    pathELength_le_exp_of_local_ricci_norm S hS hslab hreg hRic ht hs gamma hstay


private theorem metric_reference_le_exp_of_local_ricci_norm_sup
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K t t₀ : ℝ} {Ω : Set M} (hK : 0 ≤ K)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω,
      Real.sqrt (normSq0S (S.base.metric r) x 2 (S.ricciAt r x)) ≤ K)
    (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) {x : M} (hx : x ∈ Ω)
    (v : TangentSpace I x) :
    (S.base.metric t₀).inner x v v ≤
      Real.exp (2*K*timeDisplacementSup a b t₀) * (S.base.metric t).inner x v v := by
  have h := (metric_comparison_of_local_ricci_norm_sup S hS hK hslab hreg hRic ht ht₀ hx v).1
  calc
    _ = Real.exp (2*K*timeDisplacementSup a b t₀) *
        (Real.exp (-(2*K*timeDisplacementSup a b t₀)) * (S.base.metric t₀).inner x v v) := by
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

private theorem radius_div_sqrt_exp (R K T : ℝ) :
    R / Real.sqrt (Real.exp (2*K*T)) = Real.exp (-(K*T))*R := by
  rw [← Real.exp_half,show 2*K*T/2 = K*T by ring,div_eq_mul_inv,← Real.exp_neg]
  ring

/-- First-exit prefix control under a Ricci norm bound only on the original ball. -/
theorem exists_first_exit_of_local_ricci_norm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K t t₀ R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (p : M)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x,
      riemannianEDistOf (S.base.metric t₀) p x < ENNReal.ofReal R →
        Real.sqrt (normSq0S (S.base.metric r) x 2 (S.ricciAt r x)) ≤ K)
    (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b)
    (gamma : ℝ → M) (hgamma : PiecewiseContMDiffOn I 1 gamma 0 1)
    (hstart : gamma 0 = p)
    (hend : ¬ riemannianEDistOf (S.base.metric t₀) p (gamma 1) < ENNReal.ofReal R) :
    ∃ τ ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Ico (0 : ℝ) τ,
        riemannianEDistOf (S.base.metric t₀) p (gamma s) < ENNReal.ofReal R) ∧
      (¬ riemannianEDistOf (S.base.metric t₀) p (gamma τ) < ENNReal.ofReal R) ∧
      gamma τ ∈ frontier {x | riemannianEDistOf (S.base.metric t₀) p x < ENNReal.ofReal R} ∧
      ENNReal.ofReal (Real.exp (-(K*timeDisplacementSup a b t₀))*R) ≤
        riemannianPathELength (S.base.metric t) gamma 0 τ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hlocal : ∀ x, riemannianEDistOf (S.base.metric t₀) p x < ENNReal.ofReal R →
      ∀ v : TangentSpace I x, (S.base.metric t₀).inner x v v ≤
        Real.exp (2*K*timeDisplacementSup a b t₀) * (S.base.metric t).inner x v v := by
    intro x hx v
    exact metric_reference_le_exp_of_local_ricci_norm_sup S hS hK hslab hreg hRic ht ht₀ hx v
  simpa only [radius_div_sqrt_exp] using exists_first_exit_riemannianPathELength
    (S.base.metric t₀) (S.base.metric t) p hR (Real.exp_pos (2*K*timeDisplacementSup a b t₀))
    gamma hgamma hstart hend hlocal

/-- Sharp local ball containment. The Ricci bound is confined to the reference ball.
Zero and negative radii are also included as empty balls. -/
theorem ball_subset_of_local_ricci_norm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K t t₀ R : ℝ} (hK : 0 ≤ K) (p : M)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x,
      riemannianEDistOf (S.base.metric t₀) p x < ENNReal.ofReal R →
        Real.sqrt (normSq0S (S.base.metric r) x 2 (S.ricciAt r x)) ≤ K)
    (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b) :
    {x | riemannianEDistOf (S.base.metric t) p x <
        ENNReal.ofReal (Real.exp (-(K*timeDisplacementSup a b t₀))*R)} ⊆
      {x | riemannianEDistOf (S.base.metric t₀) p x < ENNReal.ofReal R} := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hlocal : ∀ x, riemannianEDistOf (S.base.metric t₀) p x < ENNReal.ofReal R →
      ∀ v : TangentSpace I x, (S.base.metric t₀).inner x v v ≤
        Real.exp (2*K*timeDisplacementSup a b t₀) * (S.base.metric t).inner x v v := by
    intro x hx v
    exact metric_reference_le_exp_of_local_ricci_norm_sup S hS hK hslab hreg hRic ht ht₀ hx v
  simpa only [radius_div_sqrt_exp] using riemannianEDistOf_ball_subset_of_local_quad_centered
    (S.base.metric t₀) (S.base.metric t) p (Real.exp_pos (2*K*timeDisplacementSup a b t₀)) hlocal

end DifferentialGeometry.PDE.RicciFlow
