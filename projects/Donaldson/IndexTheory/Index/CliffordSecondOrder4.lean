import IndexTheory.Index.FiniteFirstOrderComposition
import IndexTheory.Index.SpinCBundleCliffordCompatibility4
import Mathlib.Tactic.Linter
import Mathlib.Tactic.Module
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.Spin4.CliffordSecondOrder4
open BundleCliffordCompatibility4 FiniteFirstOrderComposition FirstOrderGraphMollification
open scoped BigOperators ContDiff
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The actual opposite-chiral anticommutator has the negative metric convention. -/
theorem negative_positive_anticomm (p q : E4) (s : positiveSpinors) :
    negativeCliffordAction p (positiveCliffordAction q s) +
      negativeCliffordAction q (positiveCliffordAction p s) =
      (-2 * inner ℝ p q : ℝ) • s := by
  apply Subtype.ext
  change fiberSymbol p (fiberSymbol q (s : SpinorFiber)) +
    fiberSymbol q (fiberSymbol p (s : SpinorFiber)) = _
  have h := congrArg (fun A => fiberRepresentation A (s : SpinorFiber)) (cliffordSymbol_anticomm p q)
  simpa [fiberSymbol, map_smul] using h

/-- The actual opposite-chiral anticommutator, on the negative model fiber. -/
theorem positive_negative_anticomm (p q : E4) (s : negativeSpinors) :
    positiveCliffordAction p (negativeCliffordAction q s) +
      positiveCliffordAction q (negativeCliffordAction p s) =
      (-2 * inner ℝ p q : ℝ) • s := by
  apply Subtype.ext
  change fiberSymbol p (fiberSymbol q (s : SpinorFiber)) +
    fiberSymbol q (fiberSymbol p (s : SpinorFiber)) = _
  have h := congrArg (fun A => fiberRepresentation A (s : SpinorFiber)) (cliffordSymbol_anticomm p q)
  simpa [fiberSymbol, map_smul] using h

private theorem symmetric_double_sum {ι F G : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ι → F →L[ℝ] G) (A : ι → G →L[ℝ] F)
    (g : ι → ι → ℝ) (T : ι → ι → F)
    (hT : ∀ i j, T i j = T j i)
    (hA : ∀ i j s, A i (a j s) + A j (a i s) = (-2 * g i j : ℝ) • s) :
    (∑ i, ∑ j, A i (a j (T i j))) = -(∑ i, ∑ j, g i j • T i j) := by
  have hswap : (∑ i, ∑ j, A j (a i (T i j))) = ∑ i, ∑ j, A i (a j (T i j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hT j i]
  calc
    (∑ i, ∑ j, A i (a j (T i j))) =
        (1 / 2 : ℝ) • ((∑ i, ∑ j, A i (a j (T i j))) +
          (∑ i, ∑ j, A i (a j (T i j)))) := by module
    _ = (1 / 2 : ℝ) • ((∑ i, ∑ j, A i (a j (T i j))) +
          (∑ i, ∑ j, A j (a i (T i j)))) := by rw [hswap]
    _ = (1 / 2 : ℝ) • (∑ i, ∑ j, (A i (a j (T i j)) + A j (a i (T i j)))) := by
      simp only [Finset.sum_add_distrib]
    _ = (1 / 2 : ℝ) • (∑ i, ∑ j, (-2 * g i j : ℝ) • T i j) := by simp_rw [hA]
    _ = -(∑ i, ∑ j, g i j • T i j) := by
      simp only [Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The symmetric second-order part of the genuine cross-chiral composition
is minus the Gram contraction of the actual Hessian. Only C2 is used. -/
theorem positive_principal_hessian (c : ι → E4) (v : ι → E)
    {u : E → positiveSpinors} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    (∑ i, ∑ j, negativeCliffordAction (c i) (positiveCliffordAction (c j)
      (fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i)))) =
      -(∑ i, ∑ j, inner ℝ (c i) (c j) •
        fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i)) :=
  symmetric_double_sum (fun j => positiveCliffordAction (c j))
    (fun i => negativeCliffordAction (c i)) (fun i j => inner ℝ (c i) (c j))
    (fun i j => fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i))
    (fun i j => directional_second_comm hu (v j) (v i))
    (fun i j s => negative_positive_anticomm (c i) (c j) s)

/-- The same negative-Gram Hessian on the original negative chiral fiber. -/
theorem negative_principal_hessian (c : ι → E4) (v : ι → E)
    {u : E → negativeSpinors} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    (∑ i, ∑ j, positiveCliffordAction (c i) (negativeCliffordAction (c j)
      (fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i)))) =
      -(∑ i, ∑ j, inner ℝ (c i) (c j) •
        fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i)) :=
  symmetric_double_sum (fun j => negativeCliffordAction (c j))
    (fun i => positiveCliffordAction (c i)) (fun i j => inner ℝ (c i) (c j))
    (fun i j => fderiv ℝ (fun z => fderiv ℝ u z (v j)) x (v i))
    (fun i j => directional_second_comm hu (v j) (v i))
    (fun i j s => positive_negative_anticomm (c i) (c j) s)

end IndexTheory.Index.Spin4.CliffordSecondOrder4
