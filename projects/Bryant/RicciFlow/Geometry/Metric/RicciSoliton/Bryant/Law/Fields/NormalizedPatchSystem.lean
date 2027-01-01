/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CoupledWeakForm

/-! # Scalar normalization and interior bootstrap of the Euclidean system -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
open DeGiorgi

namespace BryantBlueprint

variable {d : ℕ} [NeZero d] {J : Type*} [Fintype J]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A common positive ellipticity normalization does not change the regularity
of the distributional system. The equations admit arbitrary smooth coupling of
components through first and zeroth derivatives. -/
theorem smooth_components_of_adjoint {Γ Ω V : Set E}
    (hΓ : IsOpen Γ) (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (hsub : closure Ω ⊆ Γ)
    (hV : IsOpen V) (hKV : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (A₀ : E → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A₀ x i j) Γ)
    (hp : ∀ x ∈ Ω, (A₀ x).PosDef) (A : EllipticCoeff d Ω) {m : ℝ} (hm : 0 < m)
    (hscale : ∀ x ∈ Ω, ∀ i j, A.a x i j = m * A₀ x i j)
    {u : J → E → ℝ} (hu : ∀ t, MemW1pWitness 2 (u t) Ω)
    (H : J → E → ℝ) (B : J → J → Fin d → E → ℝ) (C : J → J → E → ℝ)
    (hH : ∀ t, ContDiffOn ℝ ∞ (H t) Γ) (hB : ∀ t i j, ContDiffOn ℝ ∞ (B t i j) Γ)
    (hC : ∀ t i, ContDiffOn ℝ ∞ (C t i) Γ)
    (hw : ∀ t ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x in Ω, u t x * (∑ i, componentPartial i (componentTestFlux A₀ ψ i) x) +
        ∑ i, u i x * ((∑ j, B t i j x * componentPartial j ψ x) + C t i x * ψ x)) =
        ∫ x in Ω, H t x * ψ x) :
    ∃ w : J → E → ℝ, ∀ t, ContDiffOn ℝ ∞ (w t) V ∧ u t =ᵐ[volume.restrict V] w t := by
  let Q := fun t x => m * (-H t x)
  let D := fun t i x => m * (C t i x - ∑ j, componentPartial j (B t i j) x)
  let D₁ := fun t i j x => m * (-B t i j x)
  have hΩΓ : Ω ⊆ Γ := subset_closure.trans hsub
  have hAs (i j) : ContDiffOn ℝ ∞ (fun x => A.a x i j) Ω :=
    (contDiffOn_const.mul ((hA i j).mono hΩΓ)).congr (fun x hx => hscale x hx i j)
  have hAm (x) (hx : x ∈ Ω) : A.a x = m • A₀ x := Matrix.ext (hscale x hx)
  have hQ (t) : ContDiffOn ℝ ∞ (Q t) Ω := contDiffOn_const.mul ((hH t).mono hΩΓ).neg
  have hD (t i) : ContDiffOn ℝ ∞ (D t i) Ω :=
    contDiffOn_const.mul (((hC t i).sub (ContDiffOn.sum
      fun j _ => componentPartial_smoothOn hΓ (hB t i j) j)).mono hΩΓ)
  have hD₁ (t i j) : ContDiffOn ℝ ∞ (D₁ t i j) Ω :=
    contDiffOn_const.mul ((hB t i j).mono hΩΓ).neg
  apply coupled_system_smooth_representative hΩ hV hKV hVΩ A hAs
    (fun x hx => (hAm x hx).symm ▸ (hp x hx).smul hm) hu Q D D₁ hQ hD hD₁
  intro t
  let raw := adjointComponentRhs hu (H t) (B t) (C t)
  let rhs := fun x => Q t x + ∑ i, (D t i x * u i x +
    ∑ j, D₁ t i j x * (hu i).weakGrad x j)
  have hr (x) : rhs x = m * raw x := by
    simp only [rhs, raw, adjointComponentRhs, Q, D, D₁, mul_add, Finset.mul_sum, mul_assoc]
  obtain ⟨hrm, hdiv⟩ := hasWeakDiv_of_component_adjoint hΓ hΩ hK hsub A₀
    (fun i j => (hA i j).mono hΩΓ) hu t (H t) (hH t) (B t) (C t) (hB t) (hC t) (hw t)
  have hRm : MemLp rhs 2 (volume.restrict Ω) := by
    rw [funext hr]
    exact hrm.const_mul m
  apply (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hΩ (A := A) (hu t) hRm).2
  intro ψ hψ hc hs
  have he := hdiv ψ hψ hc hs
  let g₀ := fun x => (hu t).weakGrad x
  have hM (x) (hx : x ∈ Ω) (i) : matMulE (A.a x) (g₀ x) i = m * matMulE (A₀ x) (g₀ x) i := by
    simp only [matMulE_apply, Matrix.mulVec, dotProduct, hscale x hx, Finset.mul_sum, mul_assoc]
  let l := fun x => ∑ i, matMulE (A₀ x) (g₀ x) i * componentPartial i ψ x
  change (∫ x in Ω, ∑ i, matMulE (A.a x) (g₀ x) i * componentPartial i ψ x) =
    -∫ x in Ω, -rhs x * ψ x
  calc (∫ x in Ω, ∑ i, matMulE (A.a x) (g₀ x) i * componentPartial i ψ x) =
        ∫ x in Ω, m * l x := by
          apply setIntegral_congr_fun hΩ.measurableSet
          intro x hx
          simp only [hM x hx, l, Finset.mul_sum, mul_assoc]
       _ = m * ∫ x in Ω, l x := integral_const_mul _ _
       _ = -∫ x in Ω, -rhs x * ψ x := by
          change (∫ x in Ω, l x) = -∫ x in Ω, -raw x * ψ x at he
          rw [he]
          simp_rw [hr, neg_mul, integral_neg, neg_neg, mul_assoc m _ _, integral_const_mul]

end BryantBlueprint
