import SlidePairs

/-! Move a whole pair while preserving the order of the other pairs. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}

def turn (j : ℕ) (h : 2*j+1 < d) : Perm (Fin d) :=
  slide 1 j (by omega) * slide 0 j (by omega)

theorem turn_sign (j : ℕ) (h : 2*j+1 < d) : sign (turn j h) = 1 := by
  simp [turn,slide_sign]

theorem turn_val (j : ℕ) (h : 2*j+1 < d) (i : Fin d) :
    (turn j h i).val = if i.val < 2*j then i.val+2 else
      if i.val = 2*j then 0 else if i.val = 2*j+1 then 1 else i.val := by
  simp only [turn,mul_apply,slide_val]
  split_ifs <;> omega

theorem turn_back (j : ℕ) (h : 2*j+1 < d) (i : Fin d) :
    ((turn j h).symm i).val = if i.val = 0 then 2*j else
      if i.val = 1 then 2*j+1 else if i.val ≤ 2*j+1 then i.val-2 else i.val := by
  have hv := turn_val j h ((turn j h).symm i)
  rw [Equiv.apply_symm_apply] at hv
  split_ifs at * <;> omega

theorem turn_fill {V : Type*} (j : ℕ) (h : 2*j+1 < d)
    (v : Fin d → V) (u w : V) :
    fillPair (v ∘ (turn j h).symm) 0 u w ∘ turn j h = fillPair v (2*j) u w := by
  funext t
  simp only [Function.comp_apply,fillPair,Equiv.symm_apply_apply,turn_val]
  split_ifs <;> first | rfl | contradiction | omega

variable [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem move_pair (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (k : ℕ) (h : 2*k+1 < d) (x : M) (v : Fin d → TangentSpace I x)
    (u w : TangentSpace I x) :
    pairedVolume g o 2 k x (fillPair (v ∘ (turn k h).symm) 0 u w) =
    pairedVolume g o 0 k x (fillPair v (2*k) u w) := by
  rw [move_free g o 1 k (by omega),move_free g o 0 k (by omega)]
  exact congrArg (pairedVolume g o 0 k x) (turn_fill k h v u w)
end IndexTheory.EvenRank
