import IndexTheory.Index.ActualExteriorSquarePrimitive4
import IndexTheory.Index.TwoFormWedge4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OneTwoWedgeFlux4
open ContinuousAlternatingMap
open scoped BigOperators
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem sum_perm_succ {A : Type*} [AddCommMonoid A] {n : ℕ}
    (f : Equiv.Perm (Fin (n + 1)) → A) :
    ∑ σ, f σ = ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i, τ)) := by
  calc
    _ = ∑ z : Fin (n + 1) × Equiv.Perm (Fin n),
        f (Equiv.Perm.decomposeFin.symm z) :=
      (Equiv.sum_comp Equiv.Perm.decomposeFin.symm f).symm
    _ = _ := Fintype.sum_prod_type _
private theorem twoForm_swap (θ : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    θ ![v,u] = -θ ![u,v] := by
  have h := θ.toAlternatingMap.map_swap ![u,v] (show (0 : Fin 2) ≠ 1 by decide)
  have he : (![u,v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
    ext i; fin_cases i <;> rfl
  exact he ▸ h
private theorem oneForm_castAdd (a : V [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 3 → V) :
    a (v ∘ Fin.castAdd 2) = a ![v 0] := by
  congr 1; ext i; fin_cases i; rfl
private theorem twoForm_natAdd (θ : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → V) :
    θ (v ∘ Fin.natAdd 1) = θ ![v 1,v 2] := by
  congr 1; ext i; fin_cases i <;> rfl
private theorem decomposeFin_apply_two (p : Fin 3) (σ : Equiv.Perm (Fin 2)) :
    Equiv.Perm.decomposeFin.symm (p,σ) 2 = Equiv.swap 0 p (σ 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ σ p 1

/-- The actual pinned one-form/two-form wedge has its three-term normalization. -/
theorem wedge_one_two_apply (a : V [⋀^Fin 1]→L[ℝ] ℝ)
    (θ : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → V) :
    wedgeProduct a θ (ContinuousLinearMap.mul ℝ ℝ) v =
      a ![v 0] * θ ![v 1,v 2] - a ![v 1] * θ ![v 0,v 2] +
        a ![v 2] * θ ![v 0,v 1] := by
  rw [wedge_product_eq_alternatization,MultilinearMap.alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply,ContinuousMultilinearMap.coe_coe,
    tensorProductMap_apply,ContinuousLinearMap.mul_apply']
  simp_rw [oneForm_castAdd a,twoForm_natAdd θ]
  simp [sum_perm_succ,Fin.sum_univ_succ,decomposeFin_apply_two,
    Equiv.swap_apply_def]
  rw [twoForm_swap θ (v 0) (v 1),twoForm_swap θ (v 0) (v 2),
    twoForm_swap θ (v 1) (v 2)]
  norm_num only [map_ofNat]
  ring

/-- Coefficients of the oriented vector whose contraction into the unit
four-volume is the given three-form, in an ordered frame. -/
def fluxCoordinates (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 4 → V) : Fin 4 → ℝ :=
  ![γ ![e 1,e 2,e 3],-γ ![e 0,e 2,e 3],γ ![e 0,e 1,e 3],-γ ![e 0,e 1,e 2]]

/-- Exact four-component flux polynomial for the actual α∧θ three-form. -/
theorem wedge_fluxCoordinates (a : V [⋀^Fin 1]→L[ℝ] ℝ)
    (θ : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) :
    fluxCoordinates (wedgeProduct a θ (ContinuousLinearMap.mul ℝ ℝ)) e =
      ![a ![e 1]*θ ![e 2,e 3]-a ![e 2]*θ ![e 1,e 3]+a ![e 3]*θ ![e 1,e 2],
        -(a ![e 0]*θ ![e 2,e 3]-a ![e 2]*θ ![e 0,e 3]+a ![e 3]*θ ![e 0,e 2]),
        a ![e 0]*θ ![e 1,e 3]-a ![e 1]*θ ![e 0,e 3]+a ![e 3]*θ ![e 0,e 1],
        -(a ![e 0]*θ ![e 1,e 2]-a ![e 1]*θ ![e 0,e 2]+a ![e 2]*θ ![e 0,e 1])] := by
  ext i; fin_cases i <;> simp [fluxCoordinates,wedge_one_two_apply]
end IndexTheory.Index.OneTwoWedgeFlux4
#print axioms IndexTheory.Index.OneTwoWedgeFlux4.wedge_fluxCoordinates
#lint- only unusedArguments simpNF synTaut
