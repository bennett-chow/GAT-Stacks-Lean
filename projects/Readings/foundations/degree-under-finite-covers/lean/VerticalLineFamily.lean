/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Vertical lines as a sphere of circles
The horizontal foot is a point on the compactified parameter plane.  The last
coordinate of this two-sphere equals one at the infinite foot. -/
noncomputable section
namespace RicciFlow.Geometrization.VerticalLineFamily
open Metric
open scoped Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : E n) 1

/-- The square of the radius of the circle corresponding to a foot. -/
def radiusSq (y : UnitSphere 3) : ℝ := (1 - (y.val 2)) / 2

private theorem foot_unit (y : UnitSphere 3) :
    y.val 0 ^ 2 + y.val 1 ^ 2 + y.val 2 ^ 2 = 1 := by
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have hh := EuclideanSpace.real_norm_sq_eq y.val
  rw [hy] at hh
  simpa [Fin.sum_univ_succ, add_assoc] using hh.symm

theorem radiusSq_nonneg (y : UnitSphere 3) : 0 ≤ radiusSq y := by
  unfold radiusSq
  nlinarith [foot_unit y, sq_nonneg (y.val 0), sq_nonneg (y.val 1), sq_nonneg (1 - y.val 2)]

private theorem horizontal_sq (y : UnitSphere 3) :
    (y.val 0 / 2)^2 + (y.val 1 / 2)^2 = radiusSq y - (radiusSq y)^2 := by
  unfold radiusSq
  linarith [foot_unit y]

private theorem clock_unit (z : Circle) : (z : ℂ).re^2 + (z : ℂ).im^2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using z.normSq_coe

/-- The horizontal pair, vertical coordinate and north coordinate of the pictured loop. -/
def coordinates (y : UnitSphere 3) (z : Circle) : E 4 :=
  WithLp.toLp 2 ![(1 - (z : ℂ).re) * (y.val 0 / 2),
    (1 - (z : ℂ).re) * (y.val 1 / 2),
    -(z : ℂ).im * Real.sqrt (radiusSq y), 1 - (1 - (z : ℂ).re) * radiusSq y]

theorem norm_coordinates (y : UnitSphere 3) (z : Circle) : ‖coordinates y z‖ = 1 := by
  have hs := Real.sq_sqrt (radiusSq_nonneg y)
  have hv : ‖coordinates y z‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [coordinates, Fin.sum_univ_succ, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    ring_nf at *
    nlinarith only [horizontal_sq y, clock_unit z, hs,
      congrArg (fun a : ℝ => (1 - (z : ℂ).re)^2 * a) (horizontal_sq y),
      congrArg (fun a : ℝ => (z : ℂ).im^2 * a) hs,
      congrArg (fun a : ℝ => radiusSq y * a) (clock_unit z)]
  nlinarith [norm_nonneg (coordinates y z)]

/-- The evaluation of the entire family, including the infinite foot. -/
def evaluation : C(UnitSphere 3 × Circle, UnitSphere 4) where
  toFun p := ⟨coordinates p.1 p.2, mem_sphere_zero_iff_norm.mpr (norm_coordinates _ _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold coordinates
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : UnitSphere 3 × Circle => (1 - (p.2 : ℂ).re) * (p.1.val 0 / 2))
      fun_prop
    · change Continuous (fun p : UnitSphere 3 × Circle => (1 - (p.2 : ℂ).re) * (p.1.val 1 / 2))
      fun_prop
    · change Continuous (fun p : UnitSphere 3 × Circle => -(p.2 : ℂ).im * Real.sqrt (radiusSq p.1))
      unfold radiusSq
      fun_prop
    · change Continuous (fun p : UnitSphere 3 × Circle => 1 - (1 - (p.2 : ℂ).re) * radiusSq p.1)
      unfold radiusSq
      fun_prop

/-- The marked point at infinity on either compactification sphere. -/
def pole {n : ℕ} (i : Fin n) : UnitSphere n :=
  ⟨EuclideanSpace.single i 1, by simp [PiLp.norm_single]⟩

private lemma pole_coord {n : ℕ} (i j : Fin n) :
    (pole i).val j = if j = i then 1 else 0 := by
  simp [pole, EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- At the marked time every circle is at the north pole. -/
theorem evaluation_one (y : UnitSphere 3) : evaluation (y, 1) = pole 3 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> norm_num [evaluation, coordinates, pole_coord, pole, EuclideanSpace.single,
    PiLp.single_apply]

/-- The infinite foot gives the constant loop. -/
theorem evaluation_pole (z : Circle) : evaluation (pole 2, z) = pole 3 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> norm_num [evaluation, coordinates, radiusSq, pole, EuclideanSpace.single,
    PiLp.single_apply]

/-- The tangent to the circle as its angle increases by one radian. -/
def velocity (y : UnitSphere 3) (θ : ℝ) : E 4 :=
  WithLp.toLp 2 ![Real.sin θ * (y.val 0 / 2), Real.sin θ * (y.val 1 / 2),
    -Real.cos θ * Real.sqrt (radiusSq y), -Real.sin θ * radiusSq y]

-- BEGIN READER norm_velocity
theorem norm_velocity (y : UnitSphere 3) (θ : ℝ) :
    ‖velocity y θ‖ = Real.sqrt (radiusSq y) := by
  have hs := Real.sq_sqrt (radiusSq_nonneg y)
  have hv : ‖velocity y θ‖^2 = radiusSq y := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [velocity, Fin.sum_univ_succ, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    nlinarith only [congrArg (fun a : ℝ => (Real.sin θ)^2 * a) (horizontal_sq y),
      congrArg (fun a : ℝ => (Real.cos θ)^2 * a) hs,
      congrArg (fun a : ℝ => radiusSq y * a) (Real.sin_sq_add_cos_sq θ)]
  nlinarith [norm_nonneg (velocity y θ), Real.sqrt_nonneg (radiusSq y)]
-- END READER norm_velocity

private lemma exp_re (u : ℝ) : ((Circle.exp u : Circle) : ℂ).re = Real.cos u := by
  simp [Circle.coe_exp, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private lemma exp_im (u : ℝ) : ((Circle.exp u : Circle) : ℂ).im = Real.sin u := by
  simp [Circle.coe_exp, Complex.exp_im, Complex.mul_re, Complex.mul_im]

/-- Differentiate the parametrized circle in the fixed ambient Euclidean space. -/
-- BEGIN READER hasDerivAt_evaluation
theorem hasDerivAt_evaluation (y : UnitSphere 3) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (evaluation (y, Circle.exp t)).val) (velocity y θ) θ := by
  let c : (Fin 4 → ℝ) ≃L[ℝ] E 4 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  change HasDerivAt (fun t => coordinates y (Circle.exp t)) (velocity y θ) θ
  unfold coordinates velocity
  simp_rw [exp_re, exp_im]
  have hcoords : HasDerivAt (fun u : ℝ => ![(1 - Real.cos u) * (y.val 0 / 2),
      (1 - Real.cos u) * (y.val 1 / 2), -Real.sin u * Real.sqrt (radiusSq y),
      1 - (1 - Real.cos u) * radiusSq y])
      ![Real.sin θ * (y.val 0 / 2), Real.sin θ * (y.val 1 / 2),
      -Real.cos θ * Real.sqrt (radiusSq y), -Real.sin θ * radiusSq y] θ := by
    apply hasDerivAt_pi.mpr
    intro i
    have hd := (hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)
    fin_cases i
    · simpa using hd.mul_const (y.val 0 / 2)
    · simpa using hd.mul_const (y.val 1 / 2)
    · simpa using (Real.hasDerivAt_sin θ).neg.mul_const (Real.sqrt (radiusSq y))
    · simpa [Pi.sub_def] using (hasDerivAt_const θ (1 : ℝ)).sub (hd.mul_const (radiusSq y))
  exact c.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hcoords
-- END READER hasDerivAt_evaluation

private theorem chord_to_pole (q : UnitSphere 4) :
    dist q (pole 3) ^ 2 = 2 * (1 - q.val 3) := by
  change dist q.val (pole 3).val ^ 2 = _
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  have hq := EuclideanSpace.real_norm_sq_eq q.val
  rw [mem_sphere_zero_iff_norm.mp q.property] at hq
  simp [Fin.sum_univ_succ, PiLp.sub_apply, pole_coord] at hq ⊢
  nlinarith only [hq]

/-- Exact squared chord length from the picture's north pole. -/
-- BEGIN READER dist_sq_evaluation_pole
theorem dist_sq_evaluation_pole (y : UnitSphere 3) (z : Circle) :
    dist (evaluation (y, z)) (pole 3) ^ 2 = 2 * (1 - (z : ℂ).re) * radiusSq y := by
  rw [chord_to_pole]
  simp [evaluation, coordinates]
  ring
-- END READER dist_sq_evaluation_pole

private theorem radiusSq_eq_zero (y : UnitSphere 3) : radiusSq y = 0 ↔ y = pole 2 := by
  constructor
  · intro h
    have hl : y.val 2 = 1 := by unfold radiusSq at h; linarith
    have hz := foot_unit y
    rw [hl] at hz
    have ha : y.val 0 = 0 := by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 0)]
    have hb : y.val 1 = 0 := by nlinarith [sq_nonneg (y.val 0), sq_nonneg (y.val 1)]
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [pole_coord, ha, hb, hl]
  · rintro rfl
    simp [radiusSq, pole_coord]

/-- Exactly the infinite foot and the marked times map to the north pole. -/
-- BEGIN READER evaluation_eq_pole_iff
theorem evaluation_eq_pole_iff (y : UnitSphere 3) (z : Circle) :
    evaluation (y, z) = pole 3 ↔ y = pole 2 ∨ z = 1 := by
  constructor
  · intro h
    have hd := dist_sq_evaluation_pole y z
    rw [h, dist_self] at hd
    have hp : (1 - (z : ℂ).re) * radiusSq y = 0 := by linarith
    rcases mul_eq_zero.mp hp with hr | hy
    · right
      have hr' : (z : ℂ).re = 1 := by linarith
      have hm := clock_unit z
      rw [hr'] at hm
      have hi : (z : ℂ).im = 0 := by nlinarith [sq_nonneg (z : ℂ).im]
      exact Circle.ext (Complex.ext (by simpa using hr') (by simpa using hi))
    · exact Or.inl ((radiusSq_eq_zero y).mp hy)
  · rintro (rfl | rfl)
    · exact evaluation_pole z
    · exact evaluation_one y
-- END READER evaluation_eq_pole_iff

private theorem sphere4_sq (q : UnitSphere 4) :
    q.val 0 ^ 2 + q.val 1 ^ 2 + q.val 2 ^ 2 + q.val 3 ^ 2 = 1 := by
  have hh := EuclideanSpace.real_norm_sq_eq q.val
  rw [mem_sphere_zero_iff_norm.mp q.property] at hh
  simpa [Fin.sum_univ_succ, add_assoc] using hh.symm

/-- Stereographic height below the north pole is positive at every other point. -/
private theorem gap_pos {q : UnitSphere 4} (hq : q ≠ pole 3) : 0 < 1 - q.val 3 := by
  have hp : 0 < dist q (pole 3) := dist_pos.mpr hq
  nlinarith [chord_to_pole q, sq_pos_of_pos hp]

/-- Recover the squared radius solely from the image away from the north pole. -/
private def recoverRadius (q : UnitSphere 4) : ℝ :=
  (1 - q.val 3)^2 / ((1 - q.val 3)^2 + q.val 0^2 + q.val 1^2)

private theorem recoverRadius_pos {q : UnitSphere 4} (hq : q ≠ pole 3) :
    0 < recoverRadius q := by
  have hg := gap_pos hq
  unfold recoverRadius
  positivity

private theorem recoverRadius_evaluation (y : UnitSphere 3) (z : Circle)
    (hq : evaluation (y, z) ≠ pole 3) : recoverRadius (evaluation (y, z)) = radiusSq y := by
  let t := 1 - (z : ℂ).re
  let d := radiusSq y
  have hg := gap_pos hq
  change 0 < 1 - (1 - t * d) at hg
  change (1 - (1 - t * d))^2 /
    ((1 - (1 - t * d))^2 + (t * (y.val 0 / 2))^2 + (t * (y.val 1 / 2))^2) = d
  have hh : (y.val 0 / 2)^2 + (y.val 1 / 2)^2 = d - d^2 := horizontal_sq y
  apply (div_eq_iff (by positivity : (1 - (1 - t * d))^2 + (t * (y.val 0 / 2))^2 +
    (t * (y.val 1 / 2))^2 ≠ 0)).mpr
  nlinarith only [congrArg (fun a : ℝ => t^2 * d * a) hh]

/-- A point distinct from the pole determines both the foot and the angle. -/
theorem parameters_of_equal_evaluation {y y' : UnitSphere 3} {z z' : Circle}
    (h : evaluation (y, z) = evaluation (y', z')) (hp : evaluation (y, z) ≠ pole 3) :
    y = y' ∧ z = z' := by
  have hp' : evaluation (y', z') ≠ pole 3 := h ▸ hp
  have hd : radiusSq y = radiusSq y' := calc
    radiusSq y = recoverRadius (evaluation (y, z)) := (recoverRadius_evaluation y z hp).symm
    _ = recoverRadius (evaluation (y', z')) := congrArg recoverRadius h
    _ = radiusSq y' := recoverRadius_evaluation y' z' hp'
  have hdpos : 0 < radiusSq y := (recoverRadius_evaluation y z hp) ▸ recoverRadius_pos hp
  have hc (i : Fin 4) := congrArg (fun q : UnitSphere 4 => q.val i) h
  have hlast := hc 3
  change 1 - (1 - (z : ℂ).re) * radiusSq y = 1 - (1 - (z' : ℂ).re) * radiusSq y' at hlast
  rw [← hd] at hlast
  have ht : 1 - (z : ℂ).re = 1 - (z' : ℂ).re :=
    mul_right_cancel₀ hdpos.ne' (by linarith only [hlast])
  have htn : 1 - (z : ℂ).re ≠ 0 := by
    intro hz
    have hk := gap_pos hp
    change 0 < 1 - (1 - (1 - (z : ℂ).re) * radiusSq y) at hk
    simp [hz] at hk
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  change (1 - (z : ℂ).re) * (y.val 0 / 2) = (1 - (z' : ℂ).re) * (y'.val 0 / 2) at h0
  change (1 - (z : ℂ).re) * (y.val 1 / 2) = (1 - (z' : ℂ).re) * (y'.val 1 / 2) at h1
  change -(z : ℂ).im * Real.sqrt (radiusSq y) = -(z' : ℂ).im * Real.sqrt (radiusSq y') at h2
  rw [← ht] at h0 h1
  rw [← hd] at h2
  constructor
  · apply Subtype.ext
    ext i
    fin_cases i
    · change y.val 0 = y'.val 0
      linarith only [mul_left_cancel₀ htn h0]
    · change y.val 1 = y'.val 1
      linarith only [mul_left_cancel₀ htn h1]
    · change y.val 2 = y'.val 2
      unfold radiusSq at hd
      linarith only [hd]
  · apply Circle.ext
    apply Complex.ext
    · linarith only [ht]
    · linarith only [mul_right_cancel₀ (Real.sqrt_pos.mpr hdpos).ne' h2]

/-- From a non-north image recover the parameter foot and construct its circle phase. -/
private theorem exists_parameters {q : UnitSphere 4} (hq : q ≠ pole 3) :
    ∃ y : UnitSphere 3, ∃ z : Circle, evaluation (y, z) = q := by
  let k := 1 - q.val 3
  let d := recoverRadius q
  have hk : 0 < k := gap_pos hq
  have hd : 0 < d := recoverRadius_pos hq
  have hs := Real.sq_sqrt hd.le
  have hrad : d * (k^2 + q.val 0^2 + q.val 1^2) = k^2 := by
    exact div_mul_cancel₀ _ (by positivity)
  have hull : k^2 + q.val 0^2 + q.val 1^2 + q.val 2^2 = 2*k := by
    dsimp [k]
    linarith only [sphere4_sq q]
  let v : E 3 := WithLp.toLp 2 ![(2*d*q.val 0)/k, (2*d*q.val 1)/k, 1-2*d]
  have hv : ‖v‖ = 1 := by
    have sqv : ‖v‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, Fin.sum_univ_succ]
      field_simp
      nlinarith only [congrArg (fun a : ℝ => d*a) hrad]
    nlinarith [norm_nonneg v]
  let y : UnitSphere 3 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  have hyr : radiusSq y = d := by simp [radiusSq, y, v]
  let a : ℂ := ⟨1-k/d, -(q.val 2) / Real.sqrt d⟩
  have ha : ‖a‖ = 1 := by
    have hsa : ‖a‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (1-k/d)*(1-k/d) + (-(q.val 2)/Real.sqrt d)*(-(q.val 2)/Real.sqrt d) = 1
      have hsq : (-(q.val 2) / Real.sqrt d)^2 = q.val 2^2 / d := by rw [div_pow, hs, neg_sq]
      calc
        _ = (1 - k/d)^2 + q.val 2^2 / d := by nlinarith only [hsq]
        _ = 1 := by
          field_simp
          nlinarith only [congrArg (fun x : ℝ => d*x) hull, hrad]
    nlinarith [norm_nonneg a]
  let z : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩
  refine ⟨y, z, ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [evaluation, coordinates, hyr, y, v, a, z] <;> field_simp
  dsimp [k]
  ring

/-- Every non-north point lies on exactly one parametrized vertical circle. -/
-- BEGIN READER unique_parameters_off_pole
theorem unique_parameters_off_pole (q : UnitSphere 4) (hq : q ≠ pole 3) :
    ∃! p : UnitSphere 3 × Circle, evaluation p = q := by
  obtain ⟨y, z, h⟩ := exists_parameters hq
  refine ⟨(y, z), h, ?_⟩
  rintro ⟨y', z'⟩ h'
  have hp : evaluation (y', z') ≠ pole 3 := h' ▸ hq
  exact Prod.ext (parameters_of_equal_evaluation (h'.trans h.symm) hp).1
    (parameters_of_equal_evaluation (h'.trans h.symm) hp).2
-- END READER unique_parameters_off_pole

/-- The marked orange point has finite horizontal foot (1,0) and phase π. -/
-- BEGIN READER marked_point
theorem marked_point : evaluation (pole (0 : Fin 3), -1) = pole (0 : Fin 4) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> norm_num [evaluation, coordinates, radiusSq, pole, EuclideanSpace.single,
    PiLp.single_apply]
-- END READER marked_point

/-- The parameter pairs belonging to the two coordinate axes of the smash product. -/
def onWedge (p : UnitSphere 3 × Circle) : Prop := p.1 = pole 2 ∨ p.2 = 1

/-- Collapse the wedge to one point and keep every other parameter distinct. -/
def wedgeSetoid : Setoid (UnitSphere 3 × Circle) where
  r p q := p = q ∨ onWedge p ∧ onWedge q
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr h'.symm)
    trans := by
      rintro p q s (rfl | hpq) hqs
      · exact hqs
      rcases hqs with rfl | hqs
      · exact Or.inr hpq
      · exact Or.inr ⟨hpq.1, hqs.2⟩ }

/-- The actual fibers of vertical-line evaluation give precisely the smash relation. -/
-- BEGIN READER evaluation_eq_iff
theorem evaluation_eq_iff (p q : UnitSphere 3 × Circle) :
    evaluation p = evaluation q ↔ wedgeSetoid.r p q := by
  obtain ⟨y, z⟩ := p
  obtain ⟨y', z'⟩ := q
  constructor
  · intro h
    by_cases hp : evaluation (y, z) = pole 3
    · exact Or.inr ⟨(evaluation_eq_pole_iff y z).mp hp,
        (evaluation_eq_pole_iff y' z').mp (h.symm.trans hp)⟩
    · obtain ⟨hy, hz⟩ := parameters_of_equal_evaluation h hp
      exact Or.inl (Prod.ext hy hz)
  · rintro (h | ⟨h₁, h₂⟩)
    · exact congrArg evaluation h
    · exact ((evaluation_eq_pole_iff _ _).mpr h₁).trans ((evaluation_eq_pole_iff _ _).mpr h₂).symm
-- END READER evaluation_eq_iff

abbrev Smash := Quotient wedgeSetoid

/-- Evaluation descends to the quotient by the two marked axes. -/
def descended : C(Smash, UnitSphere 4) where
  toFun := Quotient.lift evaluation (fun p q => (evaluation_eq_iff p q).mpr)
  continuous_toFun := evaluation.continuous.quotient_lift _

-- BEGIN READER descended_bijective
theorem descended_bijective : Function.Bijective descended := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ p =>
      induction b using Quotient.inductionOn with | _ q =>
        intro h
        exact Quotient.sound ((evaluation_eq_iff p q).mp h)
  · intro q
    by_cases hq : q = pole 3
    · exact ⟨Quotient.mk _ (pole 2, 1), (evaluation_one _).trans hq.symm⟩
    · obtain ⟨p, hp, _⟩ := unique_parameters_off_pole q hq
      exact ⟨Quotient.mk _ p, hp⟩
-- END READER descended_bijective

/-- The vertical-line family itself induces a homeomorphism from the smash product onto S³. -/
def verticalLineHomeomorph : Smash ≃ₜ UnitSphere 4 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective descended descended_bijective)
    descended.continuous

theorem verticalLineHomeomorph_mk (p : UnitSphere 3 × Circle) :
    verticalLineHomeomorph (Quotient.mk _ p) = evaluation p := rfl

/-- The homeomorphism furnished by the pictured family has its prescribed values
at every representative of the smash product. -/
-- BEGIN READER exists_verticalLineHomeomorph
theorem exists_verticalLineHomeomorph :
    ∃ F : Smash ≃ₜ UnitSphere 4, ∀ p, F (Quotient.mk _ p) = evaluation p := by
  exact ⟨verticalLineHomeomorph, verticalLineHomeomorph_mk⟩
-- END READER exists_verticalLineHomeomorph

/-- At the infinite foot, both position and angular derivative tend uniformly to the
constant loop and its zero derivative, in the surrounding Euclidean metric. -/
-- BEGIN READER uniform_c1_at_infinite_foot
theorem uniform_c1_at_infinite_foot {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (pole (2 : Fin 3)), (∀ z, dist (evaluation (y, z)) (pole 3) < ε) ∧
      ∀ θ, ‖velocity y θ‖ < ε := by
  have hcont : Continuous (fun y : UnitSphere 3 => 2 * Real.sqrt (radiusSq y)) := by
    unfold radiusSq
    fun_prop
  have hzero : radiusSq (pole (2 : Fin 3)) = 0 := (radiusSq_eq_zero _).mpr rfl
  have hsmall := hcont.continuousAt (x := pole (2 : Fin 3)) |>.tendsto.eventually
    (gt_mem_nhds (by simpa [hzero] using hε :
      2 * Real.sqrt (radiusSq (pole (2 : Fin 3))) < ε))
  filter_upwards [hsmall] with y hy
  change 2 * Real.sqrt (radiusSq y) < ε at hy
  constructor
  · intro z
    have hleft : -1 ≤ (z : ℂ).re := by
      nlinarith [clock_unit z, sq_nonneg ((z : ℂ).im), sq_nonneg ((z : ℂ).re + 1)]
    have hbound : dist (evaluation (y, z)) (pole 3) ^ 2 ≤ (2 * Real.sqrt (radiusSq y))^2 := by
      rw [dist_sq_evaluation_pole, mul_pow, Real.sq_sqrt (radiusSq_nonneg y)]
      nlinarith only [mul_nonneg (show 0 ≤ (z : ℂ).re + 1 by linarith) (radiusSq_nonneg y)]
    have hlt := Real.sqrt_nonneg (radiusSq y)
    nlinarith [dist_nonneg (x := evaluation (y, z)) (y := pole 3)]
  · intro θ
    rw [norm_velocity]
    linarith [Real.sqrt_nonneg (radiusSq y)]
-- END READER uniform_c1_at_infinite_foot

#print axioms hasDerivAt_evaluation
#print axioms norm_velocity
#print axioms dist_sq_evaluation_pole
#print axioms uniform_c1_at_infinite_foot
#print axioms marked_point
#print axioms unique_parameters_off_pole
#print axioms evaluation_eq_pole_iff
#print axioms evaluation_eq_iff
#print axioms descended_bijective
#print axioms exists_verticalLineHomeomorph

end RicciFlow.Geometrization.VerticalLineFamily
