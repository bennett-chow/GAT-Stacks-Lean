/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.Koszul
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.EuclideanCover

/-! Quantitative first and second derivative bounds on a lifted Cartesian transition. -/
noncomputable section
open Filter Function
open scoped Topology ContDiff InnerProductSpace
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "Forms" => V →L[ℝ] V →L[ℝ] ℝ

private theorem near_flat_quadratic {A : Forms} {ε : ℝ}
    (h : ‖A - cartesianFlatMetric‖ ≤ ε) (u : V) :
    (1-ε)*‖u‖^2 ≤ A u u ∧ A u u ≤ (1+ε)*‖u‖^2 := by
  let T := A - cartesianFlatMetric
  have he : |A u u - ‖u‖^2| ≤ ε*‖u‖^2 := calc
    _ = ‖T u u‖ := by
      change |A u u - ‖u‖^2| = |A u u - ⟪u,u⟫_ℝ|
      rw [real_inner_self_eq_norm_sq]
    _ ≤ ‖T u‖ * ‖u‖ := (T u).le_opNorm u
    _ ≤ ε*‖u‖^2 := by
      rw [sq,← mul_assoc]
      gcongr
      exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [abs_le] at he
  constructor <;> linarith

/-- The differential and its inverse are uniformly controlled by zeroth-order strain in
the two coordinate metrics. The bound is independent of the particular transition. -/
theorem derivative_bounds_of_near_flat_pullback {A B : Forms} (L : V →L[ℝ] V) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hA : ‖A - cartesianFlatMetric‖ ≤ ε) (hB : ‖B - cartesianFlatMetric‖ ≤ ε)
    (hp : ∀ u, A u u = B (L u) (L u)) :
    (∀ u, ‖L u‖ ≤ 2*‖u‖ ∧ ‖u‖ ≤ 2*‖L u‖) ∧ Surjective L := by
  have ht (u : V) := near_flat_quadratic hA u
  have hq (u : V) := near_flat_quadratic hB (L u)
  have hc (u : V) : ‖L u‖ ≤ 2*‖u‖ ∧ ‖u‖ ≤ 2*‖L u‖ := by
    have h₁ := ht u
    have h₂ := hq u
    rw [hp u] at h₁
    constructor
    · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      nlinarith [mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg ‖u‖),
        mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg ‖L u‖),sq_nonneg ‖u‖]
    · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      nlinarith [mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg ‖u‖),
        mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg ‖L u‖),sq_nonneg ‖L u‖]
  refine ⟨hc,LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.mp ?_⟩
  apply (injective_iff_map_eq_zero L).mpr
  intro x hx
  have h := (hc x).2
  simpa [hx] using h

theorem norm_sq_transition_sub_le {A B : Forms} (L : V →L[ℝ] V) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hA : ‖A - cartesianFlatMetric‖ ≤ ε) (hB : ‖B - cartesianFlatMetric‖ ≤ ε)
    (hp : ∀ u, A u u = B (L u) (L u)) (u : V) :
    |‖L u‖^2 - ‖u‖^2| ≤ 5*ε*‖u‖^2 := by
  have h₁ := near_flat_quadratic hA u
  have h₂ := near_flat_quadratic hB (L u)
  have hN := ((derivative_bounds_of_near_flat_pullback L hε hA hB hp).1 u).1
  have hsq := sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 2*‖u‖ by positivity) |>.mpr hN
  have he : 0 ≤ ε := (norm_nonneg _).trans hA
  have hh := mul_le_mul_of_nonneg_left hsq he
  rw [hp] at h₁
  rw [abs_le]
  constructor <;> linarith

private theorem abs_triple_le (T : V →L[ℝ] Forms) (d u v : V) :
    |T d u v| ≤ ‖T‖*‖d‖*‖u‖*‖v‖ := by
  apply ((T d u).le_opNorm v).trans
  gcongr
  apply ((T d).le_opNorm u).trans
  gcongr
  exact T.le_opNorm d

private theorem abs_koszul_le {T : V →L[ℝ] Forms} {ε : ℝ} (h : ‖T‖ ≤ ε) (d u v : V) :
    |T d u v + T u d v - T v d u| ≤ 3*ε*‖d‖*‖u‖*‖v‖ := by
  have H (i j k : V) : |T i j k| ≤ ε*‖i‖*‖j‖*‖k‖ := (abs_triple_le T i j k).trans (by gcongr)
  calc
    _ ≤ |T d u v| + |T u d v| + |T v d u| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith [H d u v,H u d v,H v d u]

/-- The lifted coordinate change has Hessian at most 54ε when the two Cartesian metrics
are ε-close to flat in C¹ and ε≤1 / 2. The proof differentiates the metric identity itself. -/
theorem norm_second_derivative_of_near_flat_pullback {A B : V → Forms} {F : V → V} {x : V}
    (hF : ContDiffAt ℝ ∞ F x) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B (F x))
    (hs : ∀ u v, B (F x) u v = B (F x) v u)
    (hp : ∀ᶠ y in 𝓝 x, ∀ u v, A y u v = B (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    {ε : ℝ} (hε : ε ≤ 1 / 2) (ha : ‖A x - cartesianFlatMetric‖ ≤ ε)
    (hb : ‖B (F x) - cartesianFlatMetric‖ ≤ ε)
    (hda : ‖fderiv ℝ A x‖ ≤ ε) (hdb : ‖fderiv ℝ B (F x)‖ ≤ ε) :
    ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 54*ε := by
  let L := fderiv ℝ F x
  let H := fderiv ℝ (fderiv ℝ F) x
  have he : 0 ≤ ε := (norm_nonneg _).trans ha
  obtain ⟨hL,hsur⟩ := derivative_bounds_of_near_flat_pullback L hε ha hb
    (fun u => hp.self_of_nhds u u)
  apply H.opNorm_le_bound (by positivity)
  intro d
  apply (H d).opNorm_le_bound (by positivity)
  intro u
  let q := H d u
  by_cases hq : q = 0
  · change ‖q‖ ≤ _
    rw [hq,norm_zero]; positivity
  obtain ⟨v,hv⟩ := hsur q
  have hk := second_derivative_transition_pairing hF hA hB hs hp d u v
  have ht : |2 * B (F x) q (L v)| ≤ 27*ε*‖d‖*‖u‖*‖v‖ := calc
    _ ≤ _ := hk ▸ abs_sub _ _
    _ ≤ 3*ε*‖d‖*‖u‖*‖v‖ + 3*ε*‖L d‖*‖L u‖*‖L v‖ :=
      add_le_add (abs_koszul_le hda d u v) (abs_koszul_le hdb _ _ _)
    _ ≤ 3*ε*‖d‖*‖u‖*‖v‖ + 3*ε*(2*‖d‖)*(2*‖u‖)*(2*‖v‖) := by
      gcongr <;> exact (hL _).1
    _ = _ := by ring
  rw [hv] at ht
  have hv' : ‖v‖ ≤ 2*‖q‖ := hv ▸ (hL v).2
  have hlo := (near_flat_quadratic hb q).1
  have hq' := norm_pos_iff.mpr hq
  have hh : ‖q‖^2 ≤ 54*ε*‖d‖*‖u‖*‖q‖ := calc
    _ ≤ 2*B (F x) q q := by nlinarith [mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg ‖q‖)]
    _ ≤ |2*B (F x) q q| := le_abs_self _
    _ ≤ _ := ht.trans (by
      have hmul := mul_le_mul_of_nonneg_left hv' (show 0 ≤ 27*ε*‖d‖*‖u‖ by positivity)
      linarith)
  exact (le_of_mul_le_mul_right (by simpa only [sq] using hh) hq')

end DifferentialGeometry.FourManifold
