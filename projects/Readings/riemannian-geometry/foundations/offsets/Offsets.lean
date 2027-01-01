import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Lint

/-!
# Moving along the normal

Use the Weingarten convention L = dN. The fourth section checks an injective
offset which loses rank at one point. Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Filter Function
open scoped Topology RealInnerProductSpace

namespace NormalOffsets

section Parameters

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P N : E → V} {p : E}

theorem differential (hp : DifferentiableAt ℝ P p) (hn : DifferentiableAt ℝ N p)
    (L : E →ₗ[ℝ] E) (h : ∀ v, fderiv ℝ N p v = fderiv ℝ P p (L v))
    (r : ℝ) (v : E) :
    fderiv ℝ (P + r • N) p v = fderiv ℝ P p (v + r • L v) := by
  rw [(hp.hasFDerivAt.add (hn.hasFDerivAt.const_smul r)).fderiv]
  simp [h]

end Parameters

section Shape

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V →ₗ[ℝ] V) (r : ℝ)

/-- Differential of the offset after identifying the two tangent hyperplanes. -/
def stretch : V →ₗ[ℝ] V := LinearMap.id + r • L

theorem apply_stretch (x : V) : stretch L r x = x + r • L x := rfl

theorem principal {x : V} {k : ℝ} (hx : L x = k • x) :
    stretch L r x = (1 + r*k) • x := by
  rw [apply_stretch, hx, smul_smul, add_smul, one_smul]

theorem collapse {x : V} {k : ℝ} (hx : L x = k • x) (hne : x ≠ 0) :
    stretch L r x = 0 ↔ 1 + r*k = 0 := by
  rw [principal L r hx, smul_eq_zero]
  simp [hne]

theorem focal (hr : r ≠ 0) (x : V) :
    stretch L r x = 0 ↔ L x = (-1/r) • x := by
  constructor
  · intro h
    have e : r • L x = -x := by
      rw [apply_stretch, add_comm] at h
      exact eq_neg_of_add_eq_zero_left h
    calc
      L x = r⁻¹ • (r • L x) := (inv_smul_smul₀ hr _).symm
      _ = (-1/r) • x := by rw [e, neg_div, one_div, neg_smul, smul_neg]
  · intro h
    rw [principal L r h, mul_div_cancel₀ _ hr, add_neg_cancel, zero_smul]

theorem regular (hr : r ≠ 0) :
    Injective (stretch L r) ↔ ∀ x, L x = (-1/r) • x → x = 0 := by
  constructor
  · intro hi x h
    exact hi (((focal L r hr x).mpr h).trans (map_zero _).symm)
  · intro h x y e
    have hz : stretch L r (x-y) = 0 := by rw [map_sub, e, sub_self]
    exact sub_eq_zero.mp (h _ ((focal L r hr _).mp hz))

theorem metric (hs : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫) (x y : V) :
    ⟪stretch L r x, stretch L r y⟫ =
      ⟪x,y⟫ + 2*r*⟪L x,y⟫ + r^2*⟪L x,L y⟫ := by
  simp only [apply_stretch, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hs x y]
  ring

variable (B : V →ₗ[ℝ] V) (hB : ∀ x, B (stretch L r x) = L x)

include hB

theorem backward (x : V) : stretch B (-r) (stretch L r x) = x := by
  rw [apply_stretch, hB, apply_stretch, neg_smul, add_neg_cancel_right]

theorem second_form (x y : V) :
    ⟪B (stretch L r x), stretch L r y⟫ = ⟪L x, y⟫ + r * ⟪L x, L y⟫ := by
  rw [hB, apply_stretch, inner_add_right, real_inner_smul_right]

theorem third_form (x y : V) :
    ⟪B (stretch L r x), B (stretch L r y)⟫ = ⟪L x, L y⟫ := by
  rw [hB, hB]

theorem new_curvature {x : V} {k : ℝ} (hx : L x = k • x) (h : 1 + r*k ≠ 0) :
    B (stretch L r x) = (k / (1+r*k)) • stretch L r x := by
  rw [hB, hx, principal L r hx, smul_smul, div_mul_cancel₀ _ h]

end Shape

section Surface

variable {r k l : ℝ}

theorem factor (r k l : ℝ) : (1 + r*k) * (1 + r*l) = 1 + r*(k+l) + r^2*(k*l) := by
  ring

theorem product (r k l : ℝ) :
    (k / (1+r*k)) * (l / (1+r*l)) = k*l / (1 + r*(k+l) + r^2*(k*l)) := by
  rw [← factor, div_mul_div_comm]

theorem trace (hk : 1 + r*k ≠ 0) (hl : 1 + r*l ≠ 0) :
    k / (1+r*k) + l / (1+r*l) = (k+l+2*r*(k*l)) / (1 + r*(k+l) + r^2*(k*l)) := by
  rw [← factor]
  rw [div_add_div _ _ hk hl]
  congr 1
  ring

theorem difference (hk : 1 + r*k ≠ 0) (hl : 1 + r*l ≠ 0) :
    k / (1+r*k) - l / (1+r*l) = (k-l) / ((1+r*k)*(1+r*l)) := by
  rw [div_sub_div _ _ hk hl]
  congr 1
  ring

theorem equality (hk : 1 + r*k ≠ 0) (hl : 1 + r*l ≠ 0) :
    k / (1+r*k) = l / (1+r*l) ↔ k = l := by
  rw [← sub_eq_zero, difference hk hl, div_eq_zero_iff, sub_eq_zero]
  simp [hk, hl]

end Surface

section Example

/-- Length of the vector (-t, 1). -/
def w (t : ℝ) : ℝ := Real.sqrt (1+t^2)

/-- The normal in Cartesian components. -/
def normal (t : ℝ) : ℝ × ℝ := (-t / w t, 1 / w t)

/-- Parametrization of the singular offset. -/
def edge (t : ℝ) : ℝ × ℝ := (t^3, (3/4 : ℝ)*t^4)

/-- Smooth starting curve, defined one unit back from the offset. -/
def curve (t : ℝ) : ℝ × ℝ := edge t - normal t

theorem positive (t : ℝ) : 0 < w t := Real.sqrt_pos.mpr (by positivity)

theorem square (t : ℝ) : w t ^ 2 = 1+t^2 := Real.sq_sqrt (by positivity)

theorem unit (t : ℝ) :
    (normal t).1 ^ 2 + (normal t).2 ^ 2 = 1 ∧ (normal t).1 + t*(normal t).2 = 0 := by
  have hw := (positive t).ne'
  change (-t / w t)^2 + (1 / w t)^2 = 1 ∧ -t / w t + t*(1 / w t) = 0
  constructor
  · rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hw), square]
    ring
  · rw [neg_div, ← mul_div_assoc, mul_one, neg_add_cancel]

theorem speed_w (t : ℝ) : HasDerivAt w (t / w t) t := by
  have h : HasDerivAt (fun x : ℝ => 1 + x^2) (2*t) t := by
    refine (HasDerivAt.add (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_pow 2 t)).congr_deriv ?_
    norm_num
  have hn : 1 + t^2 ≠ 0 := by positivity
  refine (h.sqrt hn).congr_deriv ?_
  change 2*t / (2*w t) = t / w t
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem normal_x (t : ℝ) : HasDerivAt (fun x => (normal x).1) (-1 / w t ^ 3) t := by
  have hw := (positive t).ne'
  refine (((hasDerivAt_id' t).neg).div (speed_w t) hw).congr_deriv ?_
  change (-1 * w t - -t * (t / w t)) / w t ^ 2 = -1 / w t ^ 3
  field_simp
  nlinarith only [square t]

theorem normal_y (t : ℝ) : HasDerivAt (fun x => (normal x).2) (-t / w t ^ 3) t := by
  have hw := (positive t).ne'
  refine ((hasDerivAt_const t (1 : ℝ)).div (speed_w t) hw).congr_deriv ?_
  change (0 * w t - 1 * (t / w t)) / w t ^ 2 = -t / w t ^ 3
  rw [zero_mul, one_mul, zero_sub, ← neg_div, div_div]
  ring

theorem edge_speed (t : ℝ) : HasDerivAt edge (3*t^2, 3*t^3) t := by
  have hx : HasDerivAt (fun x : ℝ => x^3) (3*t^2) t := by
    simpa using hasDerivAt_pow 3 t
  have hy : HasDerivAt (fun x : ℝ => (3/4 : ℝ)*x^4) (3*t^3) t := by
    refine ((hasDerivAt_pow 4 t).const_mul (3/4 : ℝ)).congr_deriv ?_
    norm_num
    ring
  exact hx.prodMk hy

theorem curve_speed (t : ℝ) :
    let d := 3*t^2 + 1 / w t ^ 3
    HasDerivAt curve (d, t*d) t := by
  refine ((edge_speed t).sub ((normal_x t).prodMk (normal_y t))).congr_deriv ?_
  ext <;> simp <;> ring

theorem increasing : StrictMono fun t => (curve t).1 := by
  apply strictMono_of_deriv_pos
  intro t
  have hx : HasDerivAt (fun x : ℝ => x^3) (3*t^2) t := by
    simpa using hasDerivAt_pow 3 t
  have h : HasDerivAt (fun x => (curve x).1) (3*t^2 - -1 / w t ^ 3) t :=
    hx.sub (normal_x t)
  rw [h.deriv, neg_div, sub_neg_eq_add]
  have hp := positive t
  positivity

theorem offset (t : ℝ) : curve t + normal t = edge t := sub_add_cancel _ _

theorem injective : Injective (fun t => curve t + normal t) := by
  intro x y e
  change curve x + normal x = curve y + normal y at e
  rw [offset, offset] at e
  exact ((show Odd 3 from ⟨1, rfl⟩).strictMono_pow (R := ℝ)).injective
    (congrArg Prod.fst e)

theorem rank_loss : HasDerivAt (fun t => curve t + normal t) 0 0 := by
  have h : (fun t => curve t + normal t) = edge := funext offset
  rw [h]
  change HasDerivAt edge (0, 0) 0
  simpa using edge_speed 0

theorem slope_obstruction {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) :
    ¬ (g ∘ (fun x : ℝ => x ^ 3)) =ᶠ[𝓝 0] id := by
  intro h
  have hx : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hc : HasDerivAt g (deriv g 0) ((0 : ℝ) ^ 3) := by simpa using hg.hasDerivAt
  have h0 : HasDerivAt (id : ℝ → ℝ) (deriv g 0 * 0) 0 :=
    (hc.comp (h := fun x : ℝ => x ^ 3) 0 hx).congr_of_eventuallyEq h.symm
  have h1 := h0.unique (hasDerivAt_id (0 : ℝ))
  simp at h1

end Example

end NormalOffsets
