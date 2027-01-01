import DifferentialGeometry.Topology.FixedPoint.PlanarDisk

/-!
# Every continuous tangent field on the two-sphere has a zero

We use three real coordinates grouped as ℂ × ℝ and identify tangent vectors by
the orthogonality equation. The proof of the obstruction on the disk adapts
Ziyang Qin's logarithm and planar disk arguments in DifferentialGeometry
10ddf1ae376ca4679fbeca5631e37de9f1a32342 to the square on the boundary.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Set Metric

namespace SphereFields

/-- The unit two-sphere in horizontal and vertical coordinates. -/
abbrev S := {p : ℂ × ℝ // Complex.normSq p.1 + p.2 ^ 2 = 1}

/-- An ambient vector is tangent when it is perpendicular to the radius. -/
def Tangent (p : S) (X : ℂ × ℝ) : Prop :=
  p.val.1.re * X.1.re + p.val.1.im * X.1.im + p.val.2 * X.2 = 0

theorem positive (u : ℂ) : 0 < 1 + Complex.normSq u :=
  add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)

variable {s : ℝ}

theorem on_sphere (hs : s ^ 2 = 1) (u : ℂ) :
    Complex.normSq (↑(2 / (1 + Complex.normSq u) : ℝ) * u) +
      (s * ((1 - Complex.normSq u) / (1 + Complex.normSq u))) ^ 2 = 1 := by
  rw [map_mul, Complex.normSq_ofReal, mul_pow, hs]
  have hd := (positive u).ne'
  field_simp
  ring

/-- The northern parametrization for s = 1 and the southern one for s = -1. -/
def cap (hs : s ^ 2 = 1) (u : ℂ) : S :=
  ⟨(↑(2 / (1 + Complex.normSq u) : ℝ) * u,
     s * ((1 - Complex.normSq u) / (1 + Complex.normSq u))), on_sphere hs u⟩

theorem continuous_cap (hs : s ^ 2 = 1) : Continuous (cap hs) := by
  apply Continuous.subtype_mk
  have h := Complex.continuous_normSq
  fun_prop (disch := exact fun u => (positive u).ne')

theorem equator (hs : s ^ 2 = 1) (u : ℂ) (hu : Complex.normSq u = 1) :
    (cap hs u).val = (u, 0) := by
  simp only [cap, hu]
  norm_num

/-- Plane coordinates for a vector above u in one of the two frames. -/
def read (s : ℝ) (u : ℂ) (X : ℂ × ℝ) : ℂ :=
  X.1 - ↑(s * X.2) * u

theorem detects_zero (hs : s ^ 2 = 1) (u : ℂ) (X : ℂ × ℝ)
    (ht : Tangent (cap hs u) X) (hz : read s u X = 0) : X = 0 := by
  rcases X with ⟨v, h⟩
  change v - ↑(s * h) * u = 0 at hz
  have hv := sub_eq_zero.mp hz
  subst v
  simp only [Tangent, cap, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, add_zero, sub_zero] at ht
  have hd := (positive u).ne'
  have he : s * h = 0 := by
    field_simp at ht
    simp only [Complex.normSq_apply] at ht hd
    apply (mul_eq_zero.mp (show (1 + (u.re * u.re + u.im * u.im)) * (s * h) = 0 by
      linear_combination ht)).resolve_left hd
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  have hh := (mul_eq_zero.mp he).resolve_left hn
  simp [hh]

/-- The coefficients of the field, pulled back to the parameter plane. -/
def coordinates (hs : s ^ 2 = 1) (X : S → ℂ × ℝ) (u : ℂ) : ℂ :=
  read s u (X (cap hs u))

theorem continuous_coordinates (hs : s ^ 2 = 1) {X : S → ℂ × ℝ} (hc : Continuous X) :
    Continuous (coordinates hs X) := by
  have hx := hc.comp (continuous_cap hs)
  unfold coordinates read
  exact hx.fst.sub ((Complex.continuous_ofReal.comp
    (continuous_const.mul hx.snd)).mul continuous_id)

theorem nonzero (hs : s ^ 2 = 1) {X : S → ℂ × ℝ} (ht : ∀ p, Tangent p (X p))
    (hn : ∀ p, X p ≠ 0) (u : ℂ) : coordinates hs X u ≠ 0 :=
  fun hz => hn _ (detects_zero hs u _ (ht _) hz)

theorem reflection (u v : ℂ) (hu : Complex.normSq u = 1)
    (ht : u.re * v.re + u.im * v.im = 0) :
    v = -(u ^ 2) * star v := by
  rw [Complex.normSq_apply] at hu
  rw [Complex.star_def]
  apply Complex.ext <;> simp only [sq, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  · linear_combination 2 * u.re * ht - v.re * hu
  · linear_combination 2 * u.im * ht - v.im * hu

theorem seam (u : ℂ) (hu : Complex.normSq u = 1) (X : ℂ × ℝ)
    (ht : u.re * X.1.re + u.im * X.1.im = 0) :
    read 1 u X = -(u ^ 2) * star (read (-1) u X) := by
  have hm : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hu, Complex.ofReal_one]
  have hv := reflection u X.1 hu ht
  simp only [read, one_mul, Complex.ofReal_neg, neg_mul, sub_neg_eq_add,
    star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [Complex.star_def] at hm hv
  linear_combination hv + (X.2 : ℂ) * u * hm

/-- The first sign used for the two parametrizations. -/
theorem north : (1 : ℝ) ^ 2 = 1 := one_pow _

/-- The second sign used for the two parametrizations. -/
theorem south : (-1 : ℝ) ^ 2 = 1 := by norm_num

theorem transition {X : S → ℂ × ℝ} (ht : ∀ p, Tangent p (X p))
    (u : ℂ) (hu : Complex.normSq u = 1) :
    coordinates north X u = -(u ^ 2) * star (coordinates south X u) := by
  have he : cap south u = cap north u :=
    Subtype.ext ((equator south u hu).trans (equator north u hu).symm)
  have h := ht (cap north u)
  unfold Tangent at h
  rw [equator north u hu] at h
  unfold coordinates
  rw [he]
  apply seam u hu
  simpa only [zero_mul, add_zero] using h


/-- The closed parameter disk, including its equator. -/
abbrev Disk := closedBall (0 : ℂ) 1

theorem disk_log (f : C(Disk, ℂ)) (hn : ∀ u, f u ≠ 0) :
    ∃ g : C(Disk, ℂ), ∀ u, Complex.exp (g u) = f u := by
  let : ContractibleSpace Disk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let : LocallyPathConnectedSpace Disk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let origin : Disk := ⟨0, by simp [Disk]⟩
  let F : C(Disk, {z : ℂ // z ≠ 0}) :=
    ⟨fun u => ⟨f u, hn u⟩, f.continuous.subtype_mk _⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
      F origin (Complex.log (f origin)) (Subtype.ext (Complex.exp_log (hn origin)))
  exact ⟨g, fun u => congrArg Subtype.val (congrFun hg u)⟩

theorem winding (g : Circle → ℂ) (hc : Continuous g)
    (hg : ∀ z, Complex.exp (g z) = (z : ℂ) ^ 2) : False := by
  let a : ℝ → ℂ := fun t => g (Circle.exp t) - g 1
  let b : ℝ → ℂ := fun t => (t : ℂ) * Complex.I + (t : ℂ) * Complex.I
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  let cover := fun w : ℂ => (⟨Complex.exp w, Complex.exp_ne_zero w⟩ : {z : ℂ // z ≠ 0})
  have he : cover ∘ a = cover ∘ b := by
    funext t
    apply Subtype.ext
    change Complex.exp (g (Circle.exp t) - g 1) =
      Complex.exp ((t : ℂ) * Complex.I + (t : ℂ) * Complex.I)
    rw [Complex.exp_sub, hg, hg, Circle.coe_one, one_pow, div_one, sq,
      Circle.coe_exp, Complex.exp_add]
  have hlift := Complex.isCoveringMap_exp.eq_of_comp_eq ha hb he 0 (by simp [a, b])
  have him := congrArg Complex.im (congrFun hlift (2 * Real.pi))
  simp [a, b, Circle.exp_two_pi] at him
  linarith [Real.pi_pos]

theorem disk_zero (f : C(Disk, ℂ))
    (hb : ∀ z : Disk, Complex.normSq z.val = 1 → f z = z.val ^ 2) :
    ∃ u, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨g, hg⟩ := disk_log f h
  have hm (z : Circle) : (z : ℂ) ∈ Disk := by
    simpa only [Disk, mem_closedBall, dist_zero_right] using z.norm_coe.le
  let i : Circle → Disk := fun z => ⟨z, hm z⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk hm
  apply winding (g ∘ i) (g.continuous.comp hi)
  intro z
  exact (hg _).trans (hb (i z) z.normSq_coe)

theorem hairy_ball (X : S → ℂ × ℝ) (hc : Continuous X) (ht : ∀ p, Tangent p (X p)) :
    ∃ p, X p = 0 := by
  by_contra hn
  push Not at hn
  have ha := nonzero north ht hn
  have hb (u : ℂ) : star (coordinates south X u) ≠ 0 :=
    star_ne_zero.mpr (nonzero south ht hn u)
  let f : ℂ → ℂ := fun u => -coordinates north X u / star (coordinates south X u)
  have hf : Continuous f :=
    (continuous_coordinates north hc).neg.div (continuous_coordinates south hc).star hb
  let F : C(Disk, ℂ) := ⟨fun z => f z, hf.comp continuous_subtype_val⟩
  have he (z : Disk) (hz : Complex.normSq z.val = 1) : F z = z.val ^ 2 := by
    change -coordinates north X z.val / star (coordinates south X z.val) = _
    rw [transition ht _ hz, neg_mul, neg_neg, mul_div_cancel_right₀ _ (hb _)]
  obtain ⟨z, hz⟩ := disk_zero F he
  exact div_ne_zero (neg_ne_zero.mpr (ha z)) (hb z) hz

theorem no_unit_field (X : S → ℂ × ℝ) (hc : Continuous X) (ht : ∀ p, Tangent p (X p))
    (hu : ∀ p, Complex.normSq (X p).1 + (X p).2 ^ 2 = 1) : False := by
  obtain ⟨p, hp⟩ := hairy_ball X hc ht
  have h := hu p
  simp [hp] at h

/-- A polynomial field with just one zero, at the north pole. -/
def single (p : S) : ℂ × ℝ :=
  (↑(1 - p.val.2 : ℝ) - (p.val.1.re : ℂ) * p.val.1, p.val.1.re * (1 - p.val.2))

theorem continuous_single : Continuous single := by
  unfold single
  fun_prop

theorem tangent_single (p : S) : Tangent p (single p) := by
  have h := p.property
  rw [Complex.normSq_apply] at h
  simp only [Tangent, single, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination -p.val.1.re * h

theorem length_single (p : S) :
    Complex.normSq (single p).1 + (single p).2 ^ 2 = (1 - p.val.2) ^ 2 := by
  have h := p.property
  rw [Complex.normSq_apply] at h
  simp only [single, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination p.val.1.re ^ 2 * h

theorem unique_zero : ∃! p, single p = 0 := by
  obtain ⟨p, hp⟩ := hairy_ball single continuous_single tangent_single
  have pole (q : S) (hq : single q = 0) : q.val = (0, 1) := by
    have h := length_single q
    rw [hq] at h
    have hv : q.val.2 = 1 := by
      change Complex.normSq 0 + (0 : ℝ) ^ 2 = _ at h
      rw [map_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h.symm)).symm
    have hs := q.property
    rw [hv, one_pow] at hs
    have hz : Complex.normSq q.val.1 = 0 := by linarith
    exact Prod.ext (Complex.normSq_eq_zero.mp hz) hv
  exact ⟨p, hp, fun q hq => Subtype.ext ((pole q hq).trans (pole p hp).symm)⟩

end SphereFields
