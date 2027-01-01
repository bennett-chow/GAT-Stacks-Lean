/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PinchingSources
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PointwiseReaction

/-! # Component estimates for the lower-order Brendle source -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {x : M}
  (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))

private theorem finite_sum_bound {A : Fin 4 → ℝ} {s : ℝ} (h : ∀ i, |A i| ≤ s) :
    |∑ i, A i| ≤ 4*s := by
  calc
    _ ≤ ∑ i, |A i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin 4, s := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem df_unit (hs : PositiveSolitonChart g f)
    (he : BryantComparison.IsMetricOrthonormal g x e)
    (a : Fin 4) : |g.inner x (gradFun g f x) (e a)| ≤ 1 := by
  have hu : g.inner x (e a) (e a) = 1 := by simpa only [ite_true] using he a a
  have h := Riemannian.abs_inner_le_sqrt_mul_sqrt g x (gradFun g f x) (e a)
  rw [hu, Real.sqrt_one, mul_one] at h
  exact h.trans (Real.sqrt_le_one.mpr (by linarith only [hs.hamilton x, hs.scalar_pos x]))

/-- A bound on the contracted scalar derivative controls the entire normal row of the
rescaled deviation. -/
theorem PositiveSolitonChart.scale_normal_deviation (hs : PositiveSolitonChart g f)
    (he : BryantComparison.IsMetricOrthonormal g x e) {q r t K : ℝ}
    (hq : 1 / 2 ≤ q) (hX : gradFun g f x = q • e 0) (hr : 0 ≤ r)
    (hR : r * (metricScalarAt g x) ^ 2 ≤ 4 * t)
    (hdR : ∀ i, r * |mvfderiv I₄ (metricScalarAt g) x (e i)| ≤ K * t) (i : Fin 4) :
    r * |tensorFrameEntries e (brendleDeviation g f x) 0 i| ≤ (3 * K+8) * t := by
  let X := gradFun g f x
  let T (u v) := brendleDeviation g f x (vec2 (I := I₄) u v)
  let R := metricScalarAt g x
  let S := mvfderiv I₄ (metricScalarAt g) x (e i)
  let F := g.inner x X (e i)
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hT : T X (e i) = q*T (e 0) (e i) := by
    change X = q • e 0 at hX
    rw [hX]
    unfold T; rw [brendleDeviation_apply, brendleDeviation_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  have h := hs.brendleDeviation_gradient x (e i)
  change T X (e i) = -(3/2)*S-R^2*F at h
  rw [hT] at h
  have hh := abs_sub (-(3/2)*S) (R^2*F)
  rw [← h, abs_mul q, abs_of_nonneg hq₀, abs_mul (-(3/2 : ℝ)), abs_mul (R^2), abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/2), abs_of_nonneg (sq_nonneg R)] at hh
  have hF : |F| ≤ 1 := df_unit e hs he i
  have h₁ := mul_le_mul_of_nonneg_right hq (abs_nonneg (T (e 0) (e i)))
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hh) hr
  have h₃ := mul_le_mul_of_nonneg_left hF (mul_nonneg hr (sq_nonneg R))
  change r * |T (e 0) (e i)| ≤ _
  change r*R^2 ≤ _ at hR
  have hS := hdR i
  change r*|S| ≤ _ at hS
  linarith only [h₂, h₃, hS, hR]

/-- Bounds on curvature, the radial components of curvature and the scalar derivative
give a bound for the complete source matrix. -/
theorem PositiveSolitonChart.scale_brendle_source (hs : PositiveSolitonChart g f)
    (he : BryantComparison.IsMetricOrthonormal g x e) {r t J K : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hR : r * metricScalarAt g x ≤ 2) (hR₁ : metricScalarAt g x ≤ 1)
    (hRt : metricScalarAt g x ≤ 2 * t)
    (hRc : ∀ i j, r * |ricciTensor g x (e i) (e j)| ≤ J)
    (hdR : ∀ i, r * |mvfderiv I₄ (metricScalarAt g) x (e i)| ≤ K * t)
    (hRm : ∀ i j, r * |metricRm04StandardAt g x (e i) (e 0) (e 0) (e j)| ≤ K * t) (a b : Fin 4) :
    r ^ 2 * |brendleFrameSource e g f a b| ≤ (4 * K+16 * J ^ 2+16 * J * K) * t := by
  let R := metricScalarAt g x
  let G := metricRm04StandardAt g x (e a) (e 0) (e 0) (e b)
  let F := fun i => g.inner x (gradFun g f x) (e i)
  let Rc := fun i j => r*ricciTensor g x (e i) (e j)
  let D := fun i => r*mvfderiv I₄ (metricScalarAt g) x (e i)
  have hG : |r*G| ≤ K*t := by rw [abs_mul, abs_of_nonneg hr]; exact hRm a b
  have hrR : |r*R| ≤ 2 := by rw [abs_of_nonneg (mul_nonneg hr (hs.scalar_pos x).le)]; exact hR
  have hh : |1-R| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hR₁)]; linarith only [hs.scalar_pos x]
  have hR' : 0 ≤ R := (hs.scalar_pos x).le
  have hF := df_unit e hs he
  have hA (i j) : |Rc i j| ≤ J := by rw [abs_mul, abs_of_nonneg hr]; exact hRc i j
  have hD (i) : |D i| ≤ K*t := by rw [abs_mul, abs_of_nonneg hr]; exact hdR i
  have h₁ : |2*(r*R)*(1-R)*(r*G)| ≤ 4*K*t := by
    rw [abs_mul _ (r*G), abs_mul _ (1-R), abs_mul 2, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    have h := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrR (by norm_num : 0 ≤ (2 : ℝ)))
      hh (abs_nonneg _) (by norm_num)) hG (abs_nonneg _) (by norm_num)
    linarith only [h]
  have h₂ : |∑ i, Rc i a*Rc i b| ≤ 4*J^2 := by
    apply finite_sum_bound; intro i; rw [abs_mul, sq]
    exact mul_le_mul (hA i a) (hA i b) (abs_nonneg _) hJ
  have h₃ : |∑ i, D i*(Rc i a*F b+F a*Rc i b)| ≤ 4*(K*t*(2*J)) := by
    apply finite_sum_bound; intro i
    rw [abs_mul]
    have h := abs_add_le (Rc i a*F b) (F a*Rc i b)
    rw [abs_mul (Rc i a) (F b), abs_mul (F a) (Rc i b)] at h
    have h₄ := mul_le_mul (hA i a) (hF b) (abs_nonneg _) hJ
    have h₅ := mul_le_mul (hF a) (hA i b) (abs_nonneg _) zero_le_one
    change |Rc i a| * |F b| ≤ J*1 at h₄
    change |F a| * |Rc i b| ≤ 1*J at h₅
    apply mul_le_mul (hD i) _ (abs_nonneg _) (mul_nonneg hK ht)
    linarith only [h, h₄, h₅]
  let F₁ := 2*(r*R)*(1-R)*(r*G)
  let F₂ := 2*R*(∑ i, Rc i a*Rc i b)
  let F₃ := 2*(∑ i, D i*(Rc i a*F b+F a*Rc i b))
  have heq : r^2*brendleFrameSource e g f a b = F₁+F₂+F₃ := by
    unfold brendleFrameSource
    dsimp only [F₁, F₂, F₃, G, R, D, Rc, F]
    simp only [Fin.sum_univ_four]
    ring
  rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, heq]
  have htot := (abs_add_le (F₁+F₂) F₃).trans (add_le_add (abs_add_le F₁ F₂) le_rfl)
  have hb₂ : |F₂| ≤ 16*J^2*t := by
    dsimp only [F₂]; rw [abs_mul, abs_of_nonneg (by positivity)]
    have h := mul_le_mul (show 2*R ≤ 2*(2*t) by linarith only [hRt]) h₂
      (abs_nonneg _) (by positivity)
    linarith only [h]
  have hb₃ : |F₃| ≤ 16*J*K*t := by
    dsimp only [F₃]; rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    linarith only [h₃]
  change |F₁| ≤ _ at h₁
  linarith only [htot, h₁, hb₂, hb₃]

end BryantBlueprint
