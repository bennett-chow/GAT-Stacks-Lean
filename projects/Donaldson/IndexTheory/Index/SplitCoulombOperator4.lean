import IndexTheory.Index.DirectionalCoulombCoercivity4
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.SplitCoulombOperator4
open CoulombPrincipalSymbol4 MetricComplexTwoForm4 FlatCoulombEnergy4
  DirectionalCoulombCoercivity4 FirstOrderGraphMollification
open scoped BigOperators

def scalarPart (P : R4 →L[ℝ] (ℝ × C6)) : R4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ C6).comp P

def twoFormPart (P : R4 →L[ℝ] (ℝ × C6)) : R4 →L[ℝ] C6 :=
  (ContinuousLinearMap.snd ℝ ℝ C6).comp P

theorem continuous_scalarPart : Continuous scalarPart :=
  continuous_const.clm_comp continuous_id

theorem continuous_twoFormPart : Continuous twoFormPart :=
  continuous_const.clm_comp continuous_id

theorem scalarPart_symbol (i : Fin 4) :
    scalarPart (coulombSymbol (coordinateDirection i)) = deltaCoefficient i := by
  ext v
  rfl

theorem twoFormPart_symbol (i : Fin 4) :
    twoFormPart (coulombSymbol (coordinateDirection i)) = plusCoefficient i := by
  ext v
  rfl

/-- Splitting and reassembling the actual two outputs preserves the full value
and hence the original max product norm exactly. -/
theorem split_firstOrder {d : ℕ}
    (dirs : Fin 4 → EuclideanSpace ℝ (Fin d))
    (P : Fin 4 → EuclideanSpace ℝ (Fin d) → R4 →L[ℝ] (ℝ × C6))
    (Z : EuclideanSpace ℝ (Fin d) → R4 →L[ℝ] (ℝ × C6))
    (u : EuclideanSpace ℝ (Fin d) → R4) (x : EuclideanSpace ℝ (Fin d)) :
    operator dirs (fun i y => scalarPart (P i y)) (fun i y => twoFormPart (P i y))
      (fun y => scalarPart (Z y)) (fun y => twoFormPart (Z y)) u x =
        firstOrder P Z dirs u x := by
  apply Prod.ext
  · simp only [operator,firstOrder,scalarPart,twoFormPart,ContinuousLinearMap.comp_apply,
      Prod.fst_add]
    rw [← map_sum (ContinuousLinearMap.fst ℝ ℝ C6)]
    rfl
  · simp only [operator,firstOrder,scalarPart,twoFormPart,ContinuousLinearMap.comp_apply,
      Prod.snd_add]
    rw [← map_sum (ContinuousLinearMap.snd ℝ ℝ C6)]
    rfl

end IndexTheory.Index.SplitCoulombOperator4
#print axioms IndexTheory.Index.SplitCoulombOperator4.split_firstOrder
#lint- only unusedArguments simpNF synTaut
