import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The two trips on a flat Klein bottle

The horizontal translation is (1,0). A glide with linear part
diag(-1,1) differs from the displayed glide by a lattice translation
(m,2k). The formulas below concern the actual affine maps on the plane.
-/

noncomputable section
namespace AlmostFlat.Klein

/-- The representative in the other coset of the translation lattice. -/
def glide (m k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((m : ℝ) - p.1, p.2 + (2 * (k : ℝ) + 1))

/-- The transverse separation reverses on one trip. -/
theorem reversed_separation (m k : ℤ) (x y h : ℝ) :
    (glide m k (x + h, y)).1 - (glide m k (x, y)).1 = -h := by
  simp only [glide]
  ring

/-- Each glide squares to a vertical translation that moves every point. -/
theorem glide_square (m k : ℤ) (p : ℝ × ℝ) :
    glide m k (glide m k p) = (p.1, p.2 + 2 * (2 * (k : ℝ) + 1)) ∧
      glide m k (glide m k p) ≠ p := by
  have h : (2 * (k : ℝ) + 1) ≠ 0 := by
    exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  have sq : glide m k (glide m k p) = (p.1, p.2 + 2 * (2 * (k : ℝ) + 1)) := by
    ext <;> simp only [glide] <;> ring
  refine ⟨sq, fun he => ?_⟩
  rw [sq] at he
  have hy : p.2 + 2 * (2 * (k : ℝ) + 1) = p.2 := congrArg Prod.snd he
  exact (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) h) (add_left_cancel (hy.trans (add_zero _).symm))

end AlmostFlat.Klein
