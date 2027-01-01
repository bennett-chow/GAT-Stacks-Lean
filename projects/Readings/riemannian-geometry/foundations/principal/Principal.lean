import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linter.Lint

/-!
# Principal directions and the signed normal form

Use the convention L = dN of Hicks, Notes on Differential Geometry, §2.2.
The sum-and-difference test includes the length condition needed for the
statement on page 44 of the TeXromancers edition.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace PrincipalDirections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : E →ₗ[ℝ] E} {x y : E} {a b : ℝ}

theorem orthogonal (h : L.IsSymmetric) (hx : L x = a • x) (hy : L y = b • y)
    (hne : a ≠ b) : ⟪x, y⟫ = 0 := by
  have e := h x y
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right] at e
  exact (mul_eq_zero.mp (by rw [sub_mul, e, sub_self] : (a - b) * ⟪x, y⟫ = 0)).resolve_left
    (sub_ne_zero.mpr hne)

theorem basis [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n)
    (h : L.IsSymmetric) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ E) (k : Fin n → ℝ), ∀ i, L (e i) = k i • e i :=
  ⟨h.eigenvectorBasis hn, h.eigenvalues hn, fun i => by
    simp⟩

variable {n : ℕ} {e : OrthonormalBasis (Fin n) ℝ E} {k : Fin n → ℝ}

theorem diagonal (h : L.IsSymmetric) (he : ∀ i, L (e i) = k i • e i) (v w : E) :
    ⟪L v, w⟫ = ∑ i, k i * ⟪e i, v⟫ * ⟪e i, w⟫ := by
  rw [← e.sum_inner_mul_inner (L v) w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h v, he, real_inner_smul_right, real_inner_comm (e i) v]

theorem normal_form (h : L.IsSymmetric) (he : ∀ i, L (e i) = k i • e i) (v : E) :
    ⟪L v, v⟫ = ∑ i, k i * ⟪e i, v⟫ ^ 2 := by
  rw [diagonal h he]
  simp_rw [sq, mul_assoc]

theorem bounds (h : L.IsSymmetric) (he : ∀ i, L (e i) = k i • e i)
    (ha : ∀ i, a ≤ k i) (hb : ∀ i, k i ≤ b) (v : E) (hv : ‖v‖ = 1) :
    a ≤ ⟪L v, v⟫ ∧ ⟪L v, v⟫ ≤ b := by
  have hw : ∑ i, ⟪e i, v⟫ ^ 2 = 1 := by rw [e.sum_sq_inner_right, hv, one_pow]
  rw [normal_form h he]
  constructor
  · calc
      a = ∑ i, a * ⟪e i, v⟫ ^ 2 := by rw [← Finset.mul_sum, hw, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
  · calc
      _ ≤ ∑ i, b * ⟪e i, v⟫ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
      _ = b := by rw [← Finset.mul_sum, hw, mul_one]

theorem euler (hx : L x = a • x) (hy : L y = b • y) (hxy : ⟪x, y⟫ = 0)
    (ux : ⟪x, x⟫ = 1) (uy : ⟪y, y⟫ = 1) (s t : ℝ) :
    ⟪L (s • x + t • y), s • x + t • y⟫ = a * s ^ 2 + b * t ^ 2 := by
  have hyx : ⟪y, x⟫ = 0 := (real_inner_comm x y).trans hxy
  simp only [map_add, map_smul, hx, hy, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hxy, hyx, ux, uy]
  ring

theorem angular (hx : L x = a • x) (hy : L y = b • y) (hxy : ⟪x, y⟫ = 0)
    (ux : ⟪x, x⟫ = 1) (uy : ⟪y, y⟫ = 1) (θ : ℝ) :
    let v := Real.cos θ • x + Real.sin θ • y
    ⟪v, v⟫ = 1 ∧ ⟪L v, v⟫ = a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 := by
  have h : ∀ z : E, (LinearMap.id : E →ₗ[ℝ] E) z = (1 : ℝ) • z :=
    fun z => (one_smul ℝ z).symm
  refine ⟨?_, euler hx hy hxy ux uy _ _⟩
  simpa only [LinearMap.id_apply, one_mul, Real.cos_sq_add_sin_sq] using
    euler (h x) (h y) hxy ux uy (Real.cos θ) (Real.sin θ)

theorem flat_direction (hp : L x = a • x) :
    ⟪L x, x⟫ = 0 ↔ L x = 0 := by
  rw [hp, real_inner_smul_left, mul_eq_zero, inner_self_eq_zero, smul_eq_zero]

theorem conjugate_all (L : E →ₗ[ℝ] E) (x : E) :
    (∀ y, ⟪L x, y⟫ = 0) ↔ L x = 0 := by
  refine ⟨fun h => inner_self_eq_zero.mp (h _), fun h y => ?_⟩
  rw [h, inner_zero_left]

theorem sum_dot (x y : E) :
    ⟪x + y, x - y⟫ = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm x y,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem opposite (hx : L x = a • x) (hy : L y = (-a) • y) :
    ⟪L (x + y), x + y⟫ = a * (‖x‖ ^ 2 - ‖y‖ ^ 2) ∧
    ⟪L (x - y), x - y⟫ = a * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  rw [map_add, map_sub, hx, hy, neg_smul, ← sub_eq_add_neg, ← smul_sub, sub_neg_eq_add,
    ← smul_add, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x + y) (x - y),
    sum_dot]
  exact ⟨rfl, rfl⟩

theorem correction (hx : L x = a • x) (hy : L y = (-a) • y) :
    (⟪x + y, x - y⟫ = 0 ∧ ⟪L (x + y), x + y⟫ = 0 ∧ ⟪L (x - y), x - y⟫ = 0) ↔
    ‖x‖ = ‖y‖ := by
  rw [sum_dot, (opposite hx hy).1, (opposite hx hy).2]
  constructor
  · rintro ⟨h, _⟩
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp h)
  · intro h
    simp [h]

theorem unequal_lengths (hx : L x = (1 : ℝ) • x) (hy : L y = (-(1 : ℝ)) • y)
    (ux : ‖x‖ = 2) (uy : ‖y‖ = 1) :
    ⟪x + y, x - y⟫ = 3 ∧ ⟪L (x + y), x + y⟫ = 3 ∧ ⟪L (x - y), x - y⟫ = 3 := by
  rw [sum_dot, (opposite hx hy).1, (opposite hx hy).2, ux, uy]
  norm_num

theorem three_forms (h : L.IsSymmetric) {f : OrthonormalBasis (Fin 2) ℝ E}
    (h0 : L (f 0) = a • f 0) (h1 : L (f 1) = b • f 1) (v w : E) :
    ⟪L v, L w⟫ - (a + b) * ⟪L v, w⟫ + (a * b) * ⟪v, w⟫ = 0 := by
  rw [← f.sum_inner_mul_inner (L v) (L w), ← f.sum_inner_mul_inner (L v) w,
    ← f.sum_inner_mul_inner v w]
  simp only [Fin.sum_univ_two, h v, ← h (f 0) w, ← h (f 1) w, h0, h1,
    real_inner_smul_left, real_inner_smul_right]
  ring

end PrincipalDirections
