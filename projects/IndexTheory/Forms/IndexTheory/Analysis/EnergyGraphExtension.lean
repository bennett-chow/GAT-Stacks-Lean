import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.Module.Basic

/-! # Extending an operator from an energy-controlled graph -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace

namespace LinearMap
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- An energy identity controls an algebraic operator by its graph norm. Its continuous extension
on the closure of that graph preserves the same energy identity. -/
theorem exists_graphClosure_extension_of_energy
    (A : Submodule ℝ E) (d : E →ₗ[ℝ] G) (a : E →ₗ[ℝ] F) (b c : F →L[ℝ] G)
    (henergy : ∀ x ∈ A, ‖d x‖ ^ 2 = ⟪b (a x), c (a x)⟫_ℝ) :
    ∃ D : (A.map a).topologicalClosure →L[ℝ] G,
      (∀ x : A, D ⟨a x, (A.map a).le_topologicalClosure ⟨x, x.property, rfl⟩⟩ = d x) ∧
      ∀ p, ‖D p‖ ^ 2 = ⟪b p, c p⟫_ℝ := by
  let e : A →ₗ[ℝ] (A.map a).topologicalClosure :=
    (a.comp A.subtype).codRestrict _ (fun x => (A.map a).le_topologicalClosure ⟨x, x.property, rfl⟩)
  let r : A → A.map a := fun x => ⟨a x, ⟨x, x.property, rfl⟩⟩
  have hr : Function.Surjective r := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hdense : DenseRange e := by
    change DenseRange ((Set.inclusion (A.map a).le_topologicalClosure) ∘ r)
    exact ((denseRange_inclusion_iff (A.map a).le_topologicalClosure).mpr subset_rfl).comp
      hr.denseRange (continuous_inclusion _)
  let C := ‖b‖ + ‖c‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ x : A, ‖d x‖ ≤ C * ‖e x‖ := by
    intro x
    have hb := b.le_opNorm (a x)
    have hc := c.le_opNorm (a x)
    have hi := real_inner_le_norm (b (a x)) (c (a x))
    have hprod : ‖b (a x)‖ * ‖c (a x)‖ ≤ (‖b‖ * ‖a x‖) * (‖c‖ * ‖a x‖) :=
      mul_le_mul hb hc (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsq : ‖d x‖ ^ 2 ≤ C ^ 2 * ‖a x‖ ^ 2 := by
      rw [henergy x x.property]
      calc
        _ ≤ ‖b (a x)‖ * ‖c (a x)‖ := hi
        _ ≤ (‖b‖ * ‖a x‖) * (‖c‖ * ‖a x‖) := hprod
        _ = (‖b‖ * ‖c‖) * ‖a x‖ ^ 2 := by ring
        _ ≤ C ^ 2 * ‖a x‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          dsimp [C]
          nlinarith [norm_nonneg b, norm_nonneg c, sq_nonneg ‖b‖, sq_nonneg ‖c‖]
    change ‖d x‖ ≤ C * ‖a x‖
    nlinarith [mul_nonneg hC (norm_nonneg (a x))]
  let D := (d.comp A.subtype).extendOfNorm e
  have hD : ∀ x : A, D (e x) = d x := LinearMap.extendOfNorm_eq hdense ⟨C, hbound⟩
  refine ⟨D, hD, ?_⟩
  intro p
  refine hdense.induction_on p
    (p := fun q => ‖D q‖ ^ 2 = ⟪b q, c q⟫_ℝ) ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    rw [hD]
    exact henergy x x.property

end LinearMap
