import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

/-!
# Measuring a plane and reconstructing curvature

The standard four slots are ⟨R(x,y)z,w⟩, so the sectional numerator
has slots x,y,y,x. The reconstruction formula uses these same slots.
Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
with Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace MeasuringPlanes

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {B : V → V → V → V → ℝ}

theorem skew_first (h : IsAlgCurvForm B) (x y z w : V) :
    B x y z w = -B y x z w := h.anti_first x y z w

theorem skew_last (h : IsAlgCurvForm B) (x y z w : V) :
    B x y z w = -B x y w z := h.anti_last x y z w

theorem cyclic (h : IsAlgCurvForm B) (x y z w : V) :
    B x y z w + B y z x w + B z x y w = 0 := h.bianchi x y z w

theorem exchange (h : IsAlgCurvForm B) (x y z w : V) :
    B x y z w = B z w x y := h.pair_swap x y z w

theorem two_slots (h : IsAlgCurvForm B) (x y z w : V) (a b c d : ℝ) :
    B (a • x + b • y) (c • x + d • y) z w = (a*d-b*c) * B x y z w := by
  have hx : B x x z w = 0 := by linarith [h.anti_first x x z w]
  have hy : B y y z w = 0 := by linarith [h.anti_first y y z w]
  rw [h.add_left, h.smul_left, h.smul_left, h.anti_first x, h.anti_first y,
    h.add_left, h.add_left, h.smul_left, h.smul_left, h.smul_left, h.smul_left, hx, hy,
    h.anti_first y x]
  ring

theorem numerator (h : IsAlgCurvForm B) (x y : V) (a b c d : ℝ) :
    B (a • x + b • y) (c • x + d • y) (c • x + d • y) (a • x + b • y) =
      (a*d-b*c)^2 * B x y y x := by
  rw [two_slots h, h.pair_swap, two_slots h, h.anti_last x y x y]
  ring

/-- First difference, polarizing the two outside slots. -/
def first (Q : V → V → ℝ) (x z y : V) : ℝ :=
  Q (x + z) y - Q x y - Q z y

/-- Second difference, polarizing the two inside slots. -/
def second (Q : V → V → ℝ) (x z y w : V) : ℝ :=
  first Q x z (y + w) - first Q x z y - first Q x z w

theorem polarize (h : IsAlgCurvForm B) (x z y : V) :
    first (fun u v => B u v v u) x z y = 2 * B x y y z := by
  simp only [first]
  rw [h.add_left, h.add_four, h.add_four, h.pair_swap z y y x,
    h.anti_first y x z y, h.anti_last x y z y]
  ring

theorem polarize_again (h : IsAlgCurvForm B) (x z y w : V) :
    second (fun u v => B u v v u) x z y w = 2 * (B x y w z + B x w y z) := by
  unfold second
  rw [polarize h, polarize h, polarize h, h.add_two, h.add_three, h.add_three]
  ring

theorem reconstruct (h : IsAlgCurvForm B) (x y z w : V) :
    let Q := fun u v => B u v v u
    B x y z w = (second Q x w y z - second Q x z y w) / 6 := by
  dsimp only
  rw [polarize_again h, polarize_again h]
  linarith [h.bianchi x y z w, h.pair_swap y z x w, h.anti_first z x y w,
    h.anti_last x y w z]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M)

omit [FiniteDimensional ℝ E] in
theorem positive (x y : TangentSpace I p) (h : LinearIndependent ℝ ![x,y]) :
    0 < sectionalCurvatureDenominator g p x y :=
  sectionalCurvatureDenominator_pos_of_linearIndependent g p x y h

omit [FiniteDimensional ℝ E] in
theorem gram (x y : TangentSpace I p) (a b c d : ℝ) :
    sectionalCurvatureDenominator g p (a • x + b • y) (c • x + d • y) =
      (a*d-b*c)^2 * sectionalCurvatureDenominator g p x y := by
  simp only [sectionalCurvatureDenominator_def, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, g.symm p y x]
  ring

variable [T2Space M] [I.Boundaryless]

omit [I.Boundaryless] in
theorem metric_symmetries :
    IsAlgCurvForm (metricRm04StandardAt g p) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g p)

theorem quotient (x y : TangentSpace I p) :
    sectionalCurvature g p x y =
      metricRm04StandardAt g p x y y x / sectionalCurvatureDenominator g p x y :=
  sectionalCurvature_eq_metricRm04StandardAt_div g p x y

theorem orthonormal (x y : TangentSpace I p) (hx : g.inner p x x = 1)
    (hy : g.inner p y y = 1) (hxy : g.inner p x y = 0) :
    sectionalCurvature g p x y = metricRm04StandardAt g p x y y x :=
  sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g p x y hx hy hxy

theorem same_plane (x y : TangentSpace I p) (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    sectionalCurvature g p (a • x + b • y) (c • x + d • y) =
      sectionalCurvature g p x y := by
  rw [quotient, quotient, numerator (metric_symmetries g p), gram]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 h)

theorem recover_numerator (x y : TangentSpace I p) :
    sectionalCurvature g p x y * sectionalCurvatureDenominator g p x y =
      metricRm04StandardAt g p x y y x := by
  by_cases h : LinearIndependent ℝ ![x,y]
  · rw [quotient, div_mul_cancel₀ _ (positive g p x y h).ne']
  · let : CompleteSpace E := FiniteDimensional.complete ℝ E
    rw [quotient, metricRm04StandardAt_eq_zero_of_not_linearIndependent g p x y h,
      zero_div, zero_mul]

theorem all_planes (x y z w : TangentSpace I p) :
    let Q := fun u v => sectionalCurvature g p u v * sectionalCurvatureDenominator g p u v
    metricRm04StandardAt g p x y z w = (second Q x w y z - second Q x z y w) / 6 := by
  have e : (fun u v => sectionalCurvature g p u v * sectionalCurvatureDenominator g p u v) =
      fun u v => metricRm04StandardAt g p u v v u := funext fun u => funext fun v =>
    recover_numerator g p u v
  dsimp only
  rw [e]
  exact reconstruct (metric_symmetries g p) x y z w

end MeasuringPlanes
