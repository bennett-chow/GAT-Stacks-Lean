/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Stability of a positive covariant Hessian in plane coordinates

Compactness of the unit tangent circle gives one positive perturbation size
and one neighborhood that work in every tangent direction.
-/
noncomputable section
open Bundle Filter Manifold Set Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private abbrev planeModel := 𝓘(ℝ, ℂ)

private def constantField (v : ℂ) :
    ContMDiffSection planeModel ℂ ∞ (TangentSpace planeModel : ℂ → Type _) :=
  ⟨fun _ => v, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩

private theorem continuous_hessFun_const (g : SmoothRiemannianMetric planeModel ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v w : ℂ) :
    Continuous (fun x : ℂ => hessFun g f x v w) := by
  let G : ContMDiffSection planeModel ℂ ∞ (TangentSpace planeModel : ℂ → Type _) :=
    ⟨gradFun g f, gradFun_contMDiff_total g hf.contMDiff⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc := (Curvature.CovariantDerivative.metric_inner_contMDiffAt g
    (Curvature.CovariantDerivative.cov_smooth_apply_contMDiffAt (metricCov g)
      (metricCov_smooth g) (constantField v) G x)
    ((constantField w).contMDiff x) le_rfl).continuousAt
  exact hc.congr (Eventually.of_forall fun y => (hessFun_eq_cov_grad g hf.contMDiff y v w).symm)

/-- Joint continuity of the intrinsic Hessian quadratic form in ordinary
plane coordinates. -/
theorem continuous_hessFun_plane_diagonal (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun z : ℂ × ℂ => hessFun g f z.1 z.2 z.2) := by
  let b := Complex.basisOneI
  have expand (L : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (v : ℂ) : L v v =
      ∑ i, ∑ j, b.repr v i * (b.repr v j * L (b i) (b j)) := by
    calc
      L v v = L (∑ i, b.repr v i • b i) (∑ j, b.repr v j • b j) := by rw [b.sum_repr]
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have he (z : ℂ × ℂ) : hessFun g f z.1 z.2 z.2 =
      ∑ i, ∑ j, b.repr z.2 i * (b.repr z.2 j * hessFun g f z.1 (b i) (b j)) :=
    expand (hessFun g f z.1) z.2
  simp_rw [he]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((b.coord i).continuous_of_finiteDimensional).comp continuous_snd).mul
    ((((b.coord j).continuous_of_finiteDimensional).comp continuous_snd).mul
      ((continuous_hessFun_const g hf _ _).comp continuous_fst))

set_option maxHeartbeats 1000000 in
-- The tube argument compares model-space and tangent-space bilinear forms at varying points.
/-- A sufficiently small multiple of any prescribed smooth Hessian can be
subtracted while preserving strict positivity throughout a neighborhood. -/
theorem exists_pos_hessFun_perturbation_plane (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    {f q : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q) (p : ℂ)
    (hp : ∀ v : ℂ, v ≠ 0 → 0 < hessFun g f p v v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 p, ∀ v : ℂ, v ≠ 0 →
      ε * hessFun g q y v v < hessFun g f y v v := by
  let T : Set ((ℝ × ℂ) × ℂ) := {z | z.1.1 * hessFun g q z.1.2 z.2 z.2 <
    hessFun g f z.1.2 z.2 z.2}
  have hsel : Continuous (fun z : (ℝ × ℂ) × ℂ => (z.1.2,z.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hcoord : Continuous (fun z : (ℝ × ℂ) × ℂ => z.1.1) := continuous_fst.comp continuous_fst
  have hcont {k : ℂ → ℝ} (hk : ContDiff ℝ ∞ k) :
      Continuous (fun z : (ℝ × ℂ) × ℂ => hessFun g k z.1.2 z.2 z.2) :=
    (continuous_hessFun_plane_diagonal g hk).comp
      (f := fun z : (ℝ × ℂ) × ℂ => (z.1.2,z.2)) hsel
  have hT : IsOpen T := isOpen_lt (hcoord.mul (hcont hq)) (hcont hf)
  have hsub : {(0,p)} ×ˢ sphere (0 : ℂ) 1 ⊆ T := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    change z = (0,p) at hz
    subst z
    change (0:ℝ) * hessFun g q p v v < hessFun g f p v v
    rw [zero_mul]
    exact hp v (by intro he; simp [he] at hv)
  obtain ⟨A, B, hA, _, hpa, hsB, hAB⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_sphere (0 : ℂ) 1) hT hsub
  have ha : A ∈ 𝓝 ((0 : ℝ),p) := hA.mem_nhds (hpa (mem_singleton _))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp ha
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨ε,hεU,hε⟩ := (hpos.and
    (show ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ U from mem_nhdsWithin_of_mem_nhds hU)).exists
  refine ⟨ε,hεU, ?_⟩
  filter_upwards [hV] with y hy v hv
  let u := ‖v‖⁻¹ • v
  have hnorm := norm_pos_iff.mpr hv
  have hu : u ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [u, hnorm.ne']
  have hin := hAB (show ((ε,y),u) ∈ A ×ˢ B from ⟨hUV ⟨hε,hy⟩,hsB hu⟩)
  change ε * hessFun g q y u u < hessFun g f y u u at hin
  have hrepr : ‖v‖ • u = v := by simp [u, hnorm.ne']
  let Q : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := hessFun g q y
  let P : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := hessFun g f y
  have scale (L : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) : L v v = ‖v‖ ^ 2 * L u u := by
    calc
      L v v = L (‖v‖ • u) (‖v‖ • u) := by rw [hrepr]
      _ = _ := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
  change ε * Q v v < P v v
  change ε * Q u u < P u u at hin
  rw [scale Q, scale P]
  calc
    ε * (‖v‖ ^ 2 * Q u u) = ‖v‖ ^ 2 * (ε * Q u u) := by ring
    _ < _ := mul_lt_mul_of_pos_left hin (sq_pos_of_pos hnorm)

end RicciFlow.VolumeDichotomy
