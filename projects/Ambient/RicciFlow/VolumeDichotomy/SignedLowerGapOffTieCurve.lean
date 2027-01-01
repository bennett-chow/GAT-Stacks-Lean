/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerGapOffTieCoordinates
import RicciFlow.VolumeDichotomy.SignedTopCurveTrace

/-! # First and second curve derivatives of the actual simple lower gap -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def offTieEntry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The actual positive lower gap has the ordinary first derivative and the
signed second-variation formula. Smooth eigenbranches are constructed internally. -/
theorem lowerGap_offTie_curve_calculus
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ}
    (hA : ContDiffAt ℝ ∞ A t) (hsym : ∀ s, (A s)ᵀ = A s)
    (hdiag : A t = Matrix.diagonal μ) (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0) :
    let c := fun s => regularizedLowerBlockGap 0 (A s)
    ContDiffAt ℝ ∞ c t ∧
    deriv c t = deriv (fun s => A s 2 2) t - deriv (fun s => A s 1 1) t ∧
    iteratedDeriv 2 c t = iteratedDeriv 2 (fun s => A s 2 2) t -
      iteratedDeriv 2 (fun s => A s 1 1) t +
      2 * ((∑ j ∈ Finset.univ.erase (2 : Fin 3),
        (deriv (fun s => A s j 2) t) ^ 2 / (μ 2 - μ j)) -
        ∑ j ∈ Finset.univ.erase (1 : Fin 3),
        (deriv (fun s => A s j 1) t) ^ 2 / (μ 1 - μ j)) := by
  intro c
  obtain ⟨v,lam,hv,hlam,hv0,hlam0,he⟩ :=
    exists_smooth_lower_gap_eigenframe_germ hA hsym hdiag h12 h20
  have hentry (i j : Fin 3) : ContDiffAt ℝ ∞ (fun s => A s i j) t :=
    (offTieEntry i j).contDiff.contDiffAt.comp t hA
  have hdA (i j : Fin 3) : HasDerivAt (fun s => A s i j)
      (deriv (fun s => A s i j) t) t := ((hentry i j).differentiableAt (by simp)).hasDerivAt
  have hdv (k j : Fin 3) : HasDerivAt (fun s => v k s j)
      (deriv (fun s => v k s j) t) t := ((hv k j).differentiableAt (by simp)).hasDerivAt
  have hdl (k : Fin 3) : HasDerivAt (lam k) (deriv (lam k) t) t :=
    ((hlam k).differentiableAt (by simp)).hasDerivAt
  have hall (k : Fin 3) : ∀ᶠ s in 𝓝 t, ∀ i,
      ∑ j, A s i j * v k s j = lam k s * v k s i :=
    he.mono fun s hs i => congrFun ((hs.2.2.1 k).2) i
  have hfirst (k : Fin 3) : deriv (lam k) t = deriv (fun s => A s k k) t :=
    eigenvalue_derivative_at_principal_frame k hdA (hdv k) (hdl k) (hall k)
      hdiag (hv0 k) (hlam0 k)
  have hsecond (k : Fin 3) : iteratedDeriv 2 (lam k) t =
      iteratedDeriv 2 (fun s => A s k k) t +
        2 * ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A s j k) t) ^ 2 / (μ k - μ j) := by
    have hrot := eigenline_rotation_gap k hdA (hdv k) (hdl k) (hall k)
      hdiag (hv0 k) (hlam0 k)
    have hs := eigenvalue_second_derivative_at_principal_frame k
      (fun i j => (hentry i j).of_le (by simp))
      (fun j => (hv k j).of_le (by simp)) ((hlam k).of_le (by simp))
      (fun s i j => (congrFun (congrFun (hsym s) i) j).symm)
      (hall k) hdiag (hv0 k) (hlam0 k)
    have hsum : (∑ j ∈ Finset.univ.erase k,
        (μ k - μ j) * (deriv (fun s => v k s j) t) ^ 2) =
        ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A s j k) t) ^ 2 / (μ k - μ j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk := (Finset.mem_erase.mp hj).1
      have hne : μ k ≠ μ j := by
        fin_cases k <;> fin_cases j <;> simp_all <;> linarith
      rw [← hrot j hjk]
      field_simp [sub_ne_zero.mpr hne]
    rwa [hsum] at hs
  have heq : c =ᶠ[𝓝 t] (fun s => lam 2 s - lam 1 s) := he.mono fun _ hs => hs.2.2.2.2
  have hdiff := (hlam 2).sub (hlam 1)
  refine ⟨hdiff.congr_of_eventuallyEq heq, ?_, ?_⟩
  · have hd : deriv (fun s => lam 2 s - lam 1 s) t =
        deriv (lam 2) t - deriv (lam 1) t := ((hdl 2).fun_sub (hdl 1)).deriv
    rw [hfirst 2, hfirst 1] at hd
    exact heq.deriv_eq.trans hd
  · rw [heq.iteratedDeriv_eq 2, iteratedDeriv_fun_sub
      ((hlam 2).of_le (by simp)) ((hlam 1).of_le (by simp)), hsecond 2, hsecond 1]
    ring

end RicciFlow.VolumeDichotomy
