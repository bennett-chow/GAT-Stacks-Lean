/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

/-! # Squared-distance Hessian at a short physical endpoint

The buffered primary retains the original geometry and the exact unit-ball API. -/



noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A short endpoint of an original five-quarters-ball point has its own uniform
normal and potential windows. The Hessian error at the input point depends
on the actual supplied physical scale, with the original metric retained. -/
theorem squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    0 < ρ ∧ ρ ≤ 1 / 16 ∧
      ∀ q ∈ riemannianBallOf g p (5 / 4), ∀ (y : M) (ell : ℝ),
        0 ≤ ell → ell ≤ ρ → riemannianEDistOf g q y ≤ ENNReal.ofReal ell →
        y ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g y q ≠ ⊤ ∧ (riemannianEDistOf g y q).toReal ≤ ell ∧
        q ∈ riemannianBallOf g y (2 * ρ) ∧
        IsOpen (riemannianBallOf g y (2 * ρ)) ∧
        IsCompact (riemannianClosedBallOf g y (2 * ρ)) ∧
        riemannianBallOf g y (4 * ρ) ⊆ riemannianBallOf g p 2 ∧
        InjOn (framedExpMap g y) (Metric.ball (0 : E) (4 * ρ)) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
          (framedExpMap g y) (Metric.ball (0 : E) (4 * ρ)) ∧
        let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g y (2 * ρ)) ∧
        ∀ X : TangentSpace I q,
          |hessFun g f q X X - g.inner q X X| ≤ K ^ 2 * ell ^ 2 * g.inner q X X := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, hρ16, hwindows⟩ :=
    squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _
  refine ⟨hρ, hρ16, ?_⟩
  intro q hq y ell hell hellρ hdist
  have hy : y ∈ riemannianBallOf g p (3 / 2) := by
    calc
      riemannianEDistOf g p y ≤
          riemannianEDistOf g p q + riemannianEDistOf g q y :=
        riemannianEDistOf_triangle g p q y
      _ ≤ ENNReal.ofReal (5 / 4 : ℝ) + ENNReal.ofReal ell := add_le_add hq.le hdist
      _ = ENNReal.ofReal (5 / 4 + ell) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 5 / 4) hell).symm
      _ < ENNReal.ofReal (3 / 2 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3 / 2)).mpr
          (by linarith)
  have hdistrev : riemannianEDistOf g y q ≤ ENNReal.ofReal ell := by
    rw [riemannianEDistOf_comm g y q]
    exact hdist
  have hfinite : riemannianEDistOf g y q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdistrev
  have hreal : (riemannianEDistOf g y q).toReal ≤ ell :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdistrev).trans_eq
      (ENNReal.toReal_ofReal hell)
  have hqwindow : q ∈ riemannianBallOf g y (2 * ρ) :=
    hdistrev.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr (by linarith))
  have hopen : IsOpen (riemannianBallOf g y (2 * ρ)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g y)
      continuous_const
  obtain ⟨hcontain, hcompact, hf, hpoint⟩ := hwindows y hy
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have h4ι : 4 * ρ < ι := by linarith
  have hi : InjOn (framedExpMap g y) (Metric.ball (0 : E) (4 * ρ)) :=
    injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g y
      (((ENNReal.ofReal_lt_ofReal_iff hι).mpr h4ι).trans_le (hinj y hy))
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h4K : K * (4 * ρ) ≤ 1 / 4 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsmall : K ^ 2 * (4 * ρ) ^ 2 < (Real.pi / 2) ^ 2 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 4 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr h4K
    nlinarith [Real.pi_gt_three]
  have hl : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g y) (Metric.ball (0 : E) (4 * ρ)) :=
    isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g y hi hsmall
      (fun z hz => hsec z (hcontain hz))
  refine ⟨hy, hfinite, hreal, hqwindow, hopen, hcompact, hcontain, hi, hl, hf, ?_⟩
  intro X
  have hsquare : (riemannianEDistOf g y q).toReal ^ 2 ≤ ell ^ 2 :=
    (sq_le_sq₀ ENNReal.toReal_nonneg hell).mpr hreal
  exact ((hpoint q hqwindow).2 X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (sq_nonneg K))
      (metric_inner_self_nonneg g q X))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Unit-ball specialization of the buffered endpoint Hessian estimate. -/
theorem squaredDistance_hessian_bound_at_short_endpoint_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    0 < ρ ∧ ρ ≤ 1 / 16 ∧
      ∀ q ∈ riemannianBallOf g p 1, ∀ (y : M) (ell : ℝ),
        0 ≤ ell → ell ≤ ρ → riemannianEDistOf g q y ≤ ENNReal.ofReal ell →
        y ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g y q ≠ ⊤ ∧ (riemannianEDistOf g y q).toReal ≤ ell ∧
        q ∈ riemannianBallOf g y (2 * ρ) ∧
        IsOpen (riemannianBallOf g y (2 * ρ)) ∧
        IsCompact (riemannianClosedBallOf g y (2 * ρ)) ∧
        riemannianBallOf g y (4 * ρ) ⊆ riemannianBallOf g p 2 ∧
        InjOn (framedExpMap g y) (Metric.ball (0 : E) (4 * ρ)) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
          (framedExpMap g y) (Metric.ball (0 : E) (4 * ρ)) ∧
        let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g y (2 * ρ)) ∧
        ∀ X : TangentSpace I q,
          |hessFun g f q X X - g.inner q X X| ≤ K ^ 2 * ell ^ 2 * g.inner q X X := by
  obtain ⟨hρ, hρ16, hpoint⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
      g p hK hι hinj hsec
  refine ⟨hρ, hρ16, ?_⟩
  intro q hq
  exact hpoint q (hq.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 5 / 4)))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
