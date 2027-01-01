import IndexTheory.Index.OneTwoWedgeFlux4
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.CartanBracketTrace4
open scoped BigOperators
open ContinuousAlternatingMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def firstArgument (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 2 → V) : V →ₗ[ℝ] ℝ where
  toFun u := γ (Matrix.vecCons u v)
  map_add' u w := γ.toAlternatingMap.map_vecCons_add v u w
  map_smul' c u := γ.toAlternatingMap.map_vecCons_smul v c u

private theorem head_sum (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 4 → V)
    (c : Fin 4 → ℝ) (v : Fin 2 → V) :
    γ (Matrix.vecCons (∑ k, c k • e k) v) = ∑ k, c k * γ (Matrix.vecCons (e k) v) := by
  change firstArgument γ v (∑ k, c k • e k) = ∑ k, c k * firstArgument γ v (e k)
  simp only [_root_.map_sum, _root_.map_smul, smul_eq_mul]

private theorem swap01 (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) :
    γ ![v,u,w] = -γ ![u,v,w] := by
  have h := γ.toAlternatingMap.map_swap ![u,v,w] (show (0 : Fin 3) ≠ 1 by decide)
  have he : (![u,v,w] ∘ Equiv.swap (0 : Fin 3) 1) = ![v,u,w] := by
    ext i; fin_cases i <;> rfl
  exact he ▸ h

private theorem swap12 (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) :
    γ ![u,w,v] = -γ ![u,v,w] := by
  have h := γ.toAlternatingMap.map_swap ![u,v,w] (show (1 : Fin 3) ≠ 2 by decide)
  have he : (![u,v,w] ∘ Equiv.swap (1 : Fin 3) 2) = ![u,w,v] := by
    ext i; fin_cases i <;> rfl
  exact he ▸ h

private theorem repeat01 (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v : V) : γ ![u,u,v] = 0 := by
  exact γ.map_eq_zero_of_eq ![u,u,v] (i := 0) (j := 1) rfl (show (0 : Fin 3) ≠ 1 by decide)

private theorem repeat02 (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v : V) : γ ![u,v,u] = 0 := by
  exact γ.map_eq_zero_of_eq ![u,v,u] (i := 0) (j := 2) rfl (show (0 : Fin 3) ≠ 2 by decide)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem remove1of4 (a b c d : V) :
    Fin.removeNth (1 : Fin 4) ![a,b,c,d] = ![a,c,d] := by
  ext k; fin_cases k <;> rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem remove2of4 (a b c d : V) :
    Fin.removeNth (2 : Fin 4) ![a,b,c,d] = ![a,b,d] := by
  ext k; fin_cases k <;> rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem remove1of3 (a b c : V) :
    Fin.removeNth (1 : Fin 3) ![a,b,c] = ![a,c] := by
  ext k; fin_cases k <;> rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem remove2of3 (a b c : V) :
    Fin.removeNth (2 : Fin 3) ![a,b,c] = ![a,b] := by
  ext k; fin_cases k <;> rfl

/-- The precise Lie-bracket correction in the pinned degree-three Cartan
formula equals the connection trace term in divergence. No coordinate frame
or commuting-frame assumption is made. -/
theorem bracket_trace_of_diagonal_zero (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 4 → V)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (hΓ : ∀ i j, Γ i j j = 0) :
    -(∑ i : Fin 3, ∑ j ≥ i, (-1 : ℤ) ^ (i.val + j.val) •
      γ (Matrix.vecCons (∑ k, (Γ i.castSucc j.succ k - Γ j.succ i.castSucc k) • e k)
        (j.removeNth (i.castSucc.removeNth e)))) =
      ∑ i : Fin 4, ∑ k : Fin 4, Γ i k i * OneTwoWedgeFlux4.fluxCoordinates γ e k := by
  simp_rw [head_sum]
  simp_rw [← Finset.filter_le_eq_Ici, Finset.sum_filter]
  have he : e = ![e 0,e 1,e 2,e 3] := by ext i; fin_cases i <;> rfl
  rw [he]
  norm_num [Fin.sum_univ_succ, OneTwoWedgeFlux4.fluxCoordinates, hΓ, repeat01, repeat02,
    remove1of4, remove2of4, remove1of3, remove2of3, smul_eq_mul]
  rw [swap01 γ (e 0) (e 1) (e 3), swap01 γ (e 0) (e 2) (e 3),
    swap01 γ (e 0) (e 1) (e 2), swap01 γ (e 1) (e 2) (e 3),
    swap01 γ (e 0) (e 3) (e 2), swap01 γ (e 1) (e 3) (e 2),
    swap12 γ (e 0) (e 2) (e 3), swap12 γ (e 1) (e 2) (e 3),
    swap01 γ (e 0) (e 3) (e 1), swap12 γ (e 0) (e 1) (e 3),
    swap01 γ (e 0) (e 2) (e 1), swap12 γ (e 0) (e 1) (e 2)]
  ring

/-- Metric compatibility supplies exactly the diagonal cancellation used above. -/
theorem bracket_trace (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 4 → V)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (hΓ : ∀ i j k, Γ i j k = -Γ i k j) :
    -(∑ i : Fin 3, ∑ j ≥ i, (-1 : ℤ) ^ (i.val + j.val) •
      γ (Matrix.vecCons (∑ k, (Γ i.castSucc j.succ k - Γ j.succ i.castSucc k) • e k)
        (j.removeNth (i.castSucc.removeNth e)))) =
      ∑ i : Fin 4, ∑ k : Fin 4, Γ i k i * OneTwoWedgeFlux4.fluxCoordinates γ e k := by
  apply bracket_trace_of_diagonal_zero
  intro i j
  have h := hΓ i j j
  linarith
end IndexTheory.Index.CartanBracketTrace4
#lint- only unusedArguments simpNF synTaut
