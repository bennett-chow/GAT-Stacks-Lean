/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EuclideanTransposition
import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn

/-! # Transposition of all lower-order terms of one component in a coupled system -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
open DeGiorgi

namespace BryantBlueprint

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Smoothness of an ordinary coordinate partial on an open Euclidean patch. -/
theorem componentPartial_smoothOn {Γ : Set E} (hΓ : IsOpen Γ) {b : E → ℝ}
    (h : ContDiffOn ℝ ∞ b Γ) (j : Fin d) : ContDiffOn ℝ ∞ (componentPartial j b) Γ :=
  (h.fderiv_of_isOpen hΓ (by simp)).clm_apply contDiffOn_const

/-- Transferring first derivatives of compact tests to the `H¹` component
and its smooth coefficients, retaining all zeroth-order contributions.
The integrability conclusions support summation across the bundle. -/
theorem transpose_component_lower_terms {Γ Ω : Set E} (hΓ : IsOpen Γ) (hΩ : IsOpen Ω)
    (hK : IsCompact (closure Ω)) (hsub : closure Ω ⊆ Γ)
    {u ψ C : E → ℝ} {B : Fin d → E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (hB : ∀ j, ContDiffOn ℝ ∞ (B j) Γ) (hC : ContDiffOn ℝ ∞ C Γ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    let v := fun x => (C x - ∑ j, componentPartial j (B j) x) * u x +
      ∑ j, (-B j x) * hu.weakGrad x j
    let l := fun x => u x * ((∑ j, B j x * componentPartial j ψ x) + C x * ψ x)
    MemLp v 2 (volume.restrict Ω) ∧ Integrable l (volume.restrict Ω) ∧
      (∫ x in Ω, l x) = ∫ x in Ω, v x * ψ x := by
  let ν := volume.restrict Ω
  have top {b : E → ℝ} (h : ContDiffOn ℝ ∞ b Γ) : MemLp b ⊤ ν :=
    (h.continuousOn.mono hsub).memLp_top_of_subset_isCompact hK hΩ.measurableSet subset_closure
  have hP : MemLp ψ 2 ν := hψ.continuous.memLp_of_hasCompactSupport hc
  have hD (j) : MemLp (componentPartial j ψ) 2 ν :=
    (componentPartial_smooth hψ j).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  let A := fun j x => B j x * u x * componentPartial j ψ x
  let T := fun j x => B j x * hu.weakGrad x j + componentPartial j (B j) x * u x
  let c := fun x => C x * u x
  have hA (j) : Integrable (A j) ν := by
    have hm : MemLp (fun x => B j x * u x) 2 ν := (top (hB j)).fun_mul hu.memLp
    exact hm.integrable_mul (hD j)
  have hT (j) : MemLp (T j) 2 ν :=
    ((top (hB j)).fun_mul (hu.weakGrad_component_memLp j)).add
      ((top (componentPartial_smoothOn hΓ (hB j) j)).fun_mul hu.memLp)
  have hcu : MemLp c 2 ν := (top hC).fun_mul hu.memLp
  have hci : Integrable (fun x => c x * ψ x) ν := hcu.integrable_mul hP
  have hTi (j) : Integrable (fun x => T j x * ψ x) ν := (hT j).integrable_mul hP
  have hL (x) : u x * ((∑ j, B j x * componentPartial j ψ x) + C x * ψ x) =
      (∑ j, A j x) + c x * ψ x := by
    rw [mul_add, Finset.mul_sum]
    dsimp only [A, c]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  let v := fun x => (C x - ∑ j, componentPartial j (B j) x) * u x +
    ∑ j, (-B j x) * hu.weakGrad x j
  have hv (x) : v x = c x - ∑ j, T j x := by
    simp only [v, T, c, sub_mul, Finset.sum_mul, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  have hvm : MemLp v 2 ν := by
    simp_rw [funext hv]
    exact hcu.sub (memLp_finsetSum _ fun j _ => hT j)
  refine ⟨hvm, ?_, ?_⟩
  · simpa only [hL] using! (integrable_finsetSum _ fun j _ => hA j).add hci
  · change (∫ x in Ω, u x * _) = ∫ x in Ω, v x * ψ x
    simp_rw [hL, hv, sub_mul, Finset.sum_mul]
    rw [integral_add (integrable_finsetSum _ fun j _ => hA j) hci,
      integral_sub hci (integrable_finsetSum _ fun j _ => hTi j),
      integral_finsetSum _ (fun j _ => hA j), integral_finsetSum _ (fun j _ => hTi j)]
    have he (j) : (∫ x in Ω, A j x) = -∫ x in Ω, T j x * ψ x :=
      integral_componentTest_firstOrder hΩ hu ((hB j).mono (subset_closure.trans hsub))
        j hψ hc hs
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
    rw [Finset.sum_neg_distrib] at hsum
    change (∑ j, ∫ x in Ω, A j x) + _ = _ - ∑ j, ∫ x in Ω, T j x * ψ x
    rw [hsum]
    ring

end BryantBlueprint
