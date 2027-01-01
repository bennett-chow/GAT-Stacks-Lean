import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! # Counting the regular collapse charts that are active at one point

After moving a reference plane through zero, the active centers
lie close to one actual two-plane. The packing estimate counts disjoint
disks in that plane. The ambient label space can have any dimension.
-/

set_option autoImplicit false
noncomputable section
open Metric MeasureTheory
open scoped BigOperators

namespace RicciFlow.Geometrization.ActiveChartPacking

/-- Disjoint selection balls of radii at least half the working scale
have centers separated by that scale. Use their common midpoint. -/
-- BEGIN READER separated_centers
theorem separated_centers {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x y : H} {r a b : ℝ} (ha : r / 2 ≤ a) (hb : r / 2 ≤ b)
    (hd : Disjoint (ball x a) (ball y b)) : r ≤ dist x y := by
  by_contra! h
  let m := midpoint ℝ x y
  have hm : dist m x < a := by
    rw [dist_midpoint_left]
    norm_num
    linarith
  have hn : dist m y < b := by
    rw [dist_midpoint_right]
    norm_num
    linarith
  exact Set.disjoint_left.mp hd hm hn
-- END READER separated_centers

/-- Compare the actual Lebesgue areas of the disjoint projected disks
and one disk containing them all. -/
-- BEGIN READER planar_disk_count
theorem planar_disk_count {ι : Type*} [Fintype ι]
    (u : ι → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r)
    (hfar : ∀ i j, i ≠ j → r / 2 ≤ dist (u i) (u j))
    (hregion : ∀ i, dist (u i) p ≤ 20 * r) : Fintype.card ι ≤ 81 ^ 2 := by
  classical
  let t := r / 4
  let disk := fun i => ball (u i) t
  let R := 20 * r + t
  have ht : 0 < t := by dsimp [t]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hdis : Pairwise (fun i j => Disjoint (disk i) (disk j)) := by
    intro i j hij
    exact ball_disjoint_ball (by dsimp [t]; linarith [hfar i j hij])
  have hsub : (⋃ i, disk i) ⊆ ball p R := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have hzi : dist z (u i) < t := hi
    change dist z p < R
    dsimp [R]
    linarith [dist_triangle z (u i) p, hregion i]
  have area (z : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s) :
      volume.real (ball z s) = s ^ 2 * Real.pi := by
    simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, hs, Real.pi_pos.le]
  have h := measureReal_mono (μ := volume) hsub
  rw [measureReal_iUnion_fintype hdis (fun i => measurableSet_ball), area p hR.le] at h
  have hterms (i : ι) : volume.real (disk i) = t ^ 2 * Real.pi := area _ ht.le
  simp only [hterms, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hR' : R = 81 * t := by dsimp [R, t]; ring
  rw [hR'] at h
  have hpos : 0 < t ^ 2 * Real.pi := by positivity
  have hsmall : (Fintype.card ι : ℝ) ≤ 81 ^ 2 := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith only [h]
  exact_mod_cast hsmall
-- END READER planar_disk_count

/-- Translate the reference plane through zero and choose any orthonormal
coordinates on the reference plane. The hypotheses name the actual
selection balls, the common cutoff point and the normal errors.
The count does not involve the dimension of the ambient label space. -/
-- BEGIN READER active_chart_count
theorem active_chart_count {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (A : Submodule ℝ H) [A.HasOrthogonalProjection]
    (e : A ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (x : ι → H) (ρ : ι → ℝ)
    {r : ℝ} (hr : 0 < r) (v : H)
    (hsize : ∀ i, r / 2 ≤ ρ i ∧ ρ i ≤ r)
    (hactive : ∀ i, dist (x i) v < 20 * ρ i)
    (hdis : ∀ i j, i ≠ j → Disjoint (ball (x i) (ρ i)) (ball (x j) (ρ j)))
    (hflat : ∀ i, dist (x i) (A.starProjection (x i)) ≤ r / 4) :
    Fintype.card ι ≤ 81 ^ 2 := by
  let u := fun i => e (A.orthogonalProjectionOnto (x i))
  apply planar_disk_count u (e (A.orthogonalProjectionOnto v)) hr
  · intro i j hij
    have hs := separated_centers (hsize i).1 (hsize j).1 (hdis i j hij)
    have he : dist (u i) (u j) = dist (A.starProjection (x i)) (A.starProjection (x j)) := by
      rw [show dist (u i) (u j) = _ from e.dist_map _ _]
      rfl
    rw [he]
    have hh := dist_triangle4 (x i) (A.starProjection (x i)) (A.starProjection (x j)) (x j)
    rw [dist_comm (A.starProjection (x j)) (x j)] at hh
    linarith [hflat i, hflat j]
  · intro i
    change dist (e (A.orthogonalProjectionOnto (x i))) (e (A.orthogonalProjectionOnto v)) ≤ 20 * r
    rw [e.dist_map, dist_eq_norm, ← map_sub]
    apply (A.norm_orthogonalProjectionOnto_apply_le _).trans
    rw [← dist_eq_norm]
    linarith [(hsize i).2, hactive i]
-- END READER active_chart_count

/-- Normalize the cutoffs by their sum and differentiate along a line.
The denominator is at least one on the covered set. If every cutoff
changes at rate at most b, there is a bound in terms of the number of
active cutoffs. -/
-- BEGIN READER normalized_cutoff_derivative
theorem normalized_cutoff_derivative {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (df : ι → ℝ) (t b : ℝ) (hd : ∀ j, HasDerivAt (f j) (df j) t)
    (hpos : ∀ j, 0 ≤ f j t) (hden : 1 ≤ ∑ j, f j t) (hdf : ∀ j, |df j| ≤ b) (i : ι) :
    ∃ z : ℝ, HasDerivAt (fun s => f i s / ∑ j, f j s) z t ∧
      |z| ≤ (Fintype.card ι + 1 : ℝ) * b := by
  classical
  let D := ∑ j, f j t
  let T := ∑ j, df j
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hden
  have hT : |T| ≤ Fintype.card ι * b := by
    calc
      |T| ≤ ∑ j, |df j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, b := Finset.sum_le_sum (fun j _ => hdf j)
      _ = _ := by simp
  have hf : f i t ≤ D := Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  have hs : HasDerivAt (fun s => ∑ j, f j s) T t :=
    HasDerivAt.fun_sum (fun j _ => hd j)
  refine ⟨(df i * D - f i t * T) / D ^ 2, (hd i).div hs hD.ne', ?_⟩
  have hab : |df i * D - f i t * T| ≤ (|df i| + |T|) * D := by
    calc
      _ ≤ |df i * D| + |f i t * T| := abs_sub _ _
      _ = |df i| * D + f i t * |T| := by
        rw [abs_mul, abs_mul, abs_of_pos hD, abs_of_nonneg (hpos i)]
      _ ≤ (|df i| + |T|) * D := by nlinarith [mul_le_mul_of_nonneg_right hf (abs_nonneg T)]
  rw [abs_div, abs_of_pos (sq_pos_of_pos hD), div_le_iff₀ (sq_pos_of_pos hD)]
  have hb := (abs_nonneg (df i)).trans (hdf i)
  have hden' : 1 ≤ D := hden
  calc
    _ ≤ (|df i| + |T|) * D := hab
    _ ≤ (Fintype.card ι + 1 : ℝ) * b * D := by
      apply mul_le_mul_of_nonneg_right _ hD.le
      linarith [hdf i]
    _ ≤ (Fintype.card ι + 1 : ℝ) * b * D ^ 2 := by
      gcongr
      nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hden')]
-- END READER normalized_cutoff_derivative

/-- In the figure's normal section the two centers of radius-one-half
balls stay one unit apart as their signed heights change. -/
-- BEGIN READER moving_center_distance
theorem moving_center_distance (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / 4) :
    let s := Real.sqrt (1 - 4 * t ^ 2)
    let x := (WithLp.toLp 2 ![0, t] : EuclideanSpace ℝ (Fin 2))
    let y := (WithLp.toLp 2 ![s, -t] : EuclideanSpace ℝ (Fin 2))
    dist x y = 1 ∧ 1 / 2 ≤ s := by
  dsimp only
  have hsq : 0 ≤ 1 - 4 * t ^ 2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]
  have hroot := Real.sq_sqrt hsq
  have hpos := Real.sqrt_nonneg (1 - 4 * t ^ 2)
  let x := (WithLp.toLp 2 ![0, t] : EuclideanSpace ℝ (Fin 2))
  let y := (WithLp.toLp 2 ![Real.sqrt (1 - 4 * t ^ 2), -t] : EuclideanSpace ℝ (Fin 2))
  have h := EuclideanSpace.dist_sq_eq x y
  simp [x, y, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h
  constructor
  · change dist x y = 1
    nlinarith [show 0 ≤ dist x y from dist_nonneg]
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]
-- END READER moving_center_distance

/-- In an arbitrarily large ambient space, all the cutoff balls can
overlap before we impose closeness to a common two-plane. -/
-- BEGIN READER ambient_axis_family
theorem ambient_axis_family (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, dist 0 (x i) < 20 * r) ∧
      ∀ i j, i ≠ j → Disjoint (ball (x i) r) (ball (x j) r) := by
  let x := fun (i : Fin n) => (PiLp.single 2 i (2 * r) : EuclideanSpace ℝ (Fin n))
  refine ⟨x, ?_, ?_⟩
  · intro i
    simp [x, Real.norm_eq_abs, abs_of_pos hr]
    linarith
  · intro i j hij
    apply ball_disjoint_ball
    have h := PiLp.dist_apply_le (x i) (x j) i
    simpa [x, PiLp.single_apply, hij, Real.dist_eq, two_mul, abs_of_pos (add_pos hr hr)] using h
-- END READER ambient_axis_family

end RicciFlow.Geometrization.ActiveChartPacking

#print axioms RicciFlow.Geometrization.ActiveChartPacking.separated_centers
#print axioms RicciFlow.Geometrization.ActiveChartPacking.planar_disk_count
#print axioms RicciFlow.Geometrization.ActiveChartPacking.active_chart_count
#print axioms RicciFlow.Geometrization.ActiveChartPacking.normalized_cutoff_derivative
#print axioms RicciFlow.Geometrization.ActiveChartPacking.moving_center_distance
#print axioms RicciFlow.Geometrization.ActiveChartPacking.ambient_axis_family
