import IndexTheory.Tensor.TopFormTransverseDecomposition
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! # Skew-endomorphism contraction of a four-dimensional volume form -/
noncomputable section
open Module
open scoped BigOperators
namespace ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Contracting the first two slots of a top four-form with a skew endomorphism
reduces to its action on the unit normal when the other two slots are tangent.
The metric is supplied as its bilinear form, independent of the auxiliary norm. -/
theorem sum_skew_contraction_four (hdim : finrank ℝ E = 4)
    (A : E [⋀^Fin 4]→L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ E)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (R : E →L[ℝ] E) (hR : ∀ v w, B (R v) w = -B v (R w))
    (u a b : E) (hu : B u u = 1) (ha : B u a = 0) (hb : B u b = 0) :
    (∑ j, ∑ i, A ![e i,e j,a,b] * B (R (e j)) (e i)) =
      -2 * A ![u,R u,a,b] := by
  have hexp (v : E) : ∑ i, B v (e i) • e i = v := by
    have hc (j : ι) : B v (e j) = e.repr v j := by
      have h := congrArg (B.flip (e j)) (e.sum_repr v)
      simpa only [_root_.map_sum,_root_.map_smul,ContinuousLinearMap.flip_apply,he,
        smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h.symm
    simpa only [hc] using e.sum_repr v
  have hsum (L : E →L[ℝ] ℝ) (v : E) :
      (∑ i, B v (e i) * L (e i)) = L v := by
    simpa only [_root_.map_sum,_root_.map_smul,smul_eq_mul] using congrArg L (hexp v)
  let L₁ : E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ E ℝ ![a,b]).comp (A.curryLeft u).curryLeft
  let L₂ : E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ E ℝ ![u,a,b]).comp A.curryLeft
  have hcollapse : (∑ j, ∑ i, A ![e i,e j,a,b] * B (R (e j)) (e i)) =
      ∑ j, A ![R (e j),e j,a,b] := by
    apply Finset.sum_congr rfl
    intro j _
    have h := hsum ((ContinuousAlternatingMap.apply ℝ E ℝ ![e j,a,b]).comp A.curryLeft) (R (e j))
    simpa only [ContinuousLinearMap.comp_apply,ContinuousAlternatingMap.apply_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply,mul_comm] using h
  rw [hcollapse]
  have hterm (j : ι) : A ![R (e j),e j,a,b] =
      -(B (R u) (e j) * L₁ (e j)) + B u (e j) * (L₂.comp R) (e j) := by
    rw [apply_four_eq_transverse hdim A (B u).toLinearMap u a b _ _ hu ha hb]
    have hskew : B u (R (e j)) = -B (R u) (e j) := by linarith [hR u (e j)]
    change B u (R (e j)) * L₁ (e j) + B u (e j) * L₂ (R (e j)) = _
    rw [hskew,neg_mul]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,hsum L₁ (R u),hsum (L₂.comp R) u]
  have hswap : A ![R u,u,a,b] = -A ![u,R u,a,b] := by
    have h := A.map_swap (v := ![u,R u,a,b]) (i := 0) (j := 1) (by decide)
    have hv : ![u,R u,a,b] ∘ Equiv.swap (0 : Fin 4) 1 = ![R u,u,a,b] := by
      funext i
      fin_cases i <;> rfl
    exact hv ▸ h
  change -A ![u,R u,a,b] + A ![R u,u,a,b] = _
  rw [hswap]
  ring

end ContinuousAlternatingMap
