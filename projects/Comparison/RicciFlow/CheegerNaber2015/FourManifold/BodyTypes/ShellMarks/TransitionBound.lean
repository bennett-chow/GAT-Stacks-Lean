import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.Estimates

/-! The scale of the derivative bound in a body chart can differ from the metric strain. -/
noncomputable section
open Function Filter
open scoped Topology ContDiff InnerProductSpace
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "Forms" => V →L[ℝ] V →L[ℝ] ℝ

private theorem norm_koszul_expression {T : V →L[ℝ] Forms} {D : ℝ} (hD : ‖T‖ ≤ D) (x y z : V) :
    |T x y z + T y x z - T z x y| ≤ 3 * D * ‖x‖ * ‖y‖ * ‖z‖ := by
  have bound (u v w : V) : |T u v w| ≤ D * ‖u‖ * ‖v‖ * ‖w‖ := calc
    _ ≤ ‖T u v‖ * ‖w‖ := (T u v).le_opNorm w
    _ ≤ _ := by
      gcongr
      apply ((T u).le_opNorm v).trans
      gcongr
      exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  apply ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
  linarith [bound x y z,bound y x z,bound z x y]

private theorem flat_lower_bound {B : Forms} (hb : ‖B - cartesianFlatMetric‖ ≤ 1 / 2) (q : V) :
    (1 / 2:ℝ)*‖q‖^2 ≤ B q q := by
  let A := B-cartesianFlatMetric
  have h : ‖A q q‖ ≤ 1 / 2*‖q‖*‖q‖ := ((A q).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right ((A.le_opNorm q).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))
  change |B q q - ⟪q,q⟫_ℝ| ≤ _ at h
  rw [real_inner_self_eq_norm_sq] at h
  linarith [(abs_le.mp h).1]

/-- Under bounded C⁰ strain the Hessian of the transition grows at most linearly in the
actual first-derivative bounds of its two metrics. -/
theorem norm_second_derivative_of_bounded_metric_jets {A B : V → Forms} {F : V → V} {x : V}
    (hF : ContDiffAt ℝ ∞ F x) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B (F x))
    (hs : ∀ u v, B (F x) u v = B (F x) v u)
    (hp : ∀ᶠ y in 𝓝 x, ∀ u v, A y u v = B (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    {ε D : ℝ} (hε : ε ≤ 1 / 2) (ha : ‖A x - cartesianFlatMetric‖ ≤ ε)
    (hb : ‖B (F x) - cartesianFlatMetric‖ ≤ ε)
    (hda : ‖fderiv ℝ A x‖ ≤ D) (hdb : ‖fderiv ℝ B (F x)‖ ≤ D) :
    ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 54*D := by
  let L := fderiv ℝ F x
  let H := fderiv ℝ (fderiv ℝ F) x
  have he : 0 ≤ D := (norm_nonneg _).trans hda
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
  have ht : |2 * B (F x) q (L v)| ≤ 27*D*‖d‖*‖u‖*‖v‖ := calc
    _ ≤ _ := hk ▸ abs_sub _ _
    _ ≤ 3*D*‖d‖*‖u‖*‖v‖ + 3*D*‖L d‖*‖L u‖*‖L v‖ :=
      add_le_add (norm_koszul_expression hda d u v) (norm_koszul_expression hdb _ _ _)
    _ ≤ 3*D*‖d‖*‖u‖*‖v‖ + 3*D*(2*‖d‖)*(2*‖u‖)*(2*‖v‖) := by
      gcongr <;> exact (hL _).1
    _ = _ := by ring
  rw [hv] at ht
  have hv' : ‖v‖ ≤ 2*‖q‖ := hv ▸ (hL v).2
  have hlo := flat_lower_bound (hb.trans hε) q
  have hq' := norm_pos_iff.mpr hq
  have hh : ‖q‖^2 ≤ 54*D*‖d‖*‖u‖*‖q‖ := calc
    _ ≤ 2*B (F x) q q := by linarith
    _ ≤ |2*B (F x) q q| := le_abs_self _
    _ ≤ _ := ht.trans (by
      have hmul := mul_le_mul_of_nonneg_left hv' (show 0 ≤ 27*D*‖d‖*‖u‖ by positivity)
      linarith)
  exact (le_of_mul_le_mul_right (by simpa only [sq] using hh) hq')


end DifferentialGeometry.FourManifold
