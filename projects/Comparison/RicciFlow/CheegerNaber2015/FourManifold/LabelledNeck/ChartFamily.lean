/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckEnds.Exact

/-! Glue independently chosen normalized dyadic charts while prescribing the initial
model quotient of the exact global neck. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone VolumeScales
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "Forms" => V →L[ℝ] V →L[ℝ] ℝ

/-- Constant bounds on the two coefficient fields on one lifted shell give the sum of
their two supremum seminorms, including the natural scale factor. -/
theorem dyadicCartesianMetricError_le_of_bounds (G : V → Forms) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x : V, ‖x‖ ∈ Ioo (s/2) (2*s) → ‖G x-cartesianFlatMetric‖ ≤ a ∧
      s * ‖fderiv ℝ G x‖ ≤ b) : dyadicCartesianMetricError G s ≤ a+b := by
  let U := {x : V | ‖x‖ ∈ Ioo (s/2) (2*s)}
  have h₁ : sSup ((fun x => ‖G x-cartesianFlatMetric‖) '' U) ≤ a := by
    apply Real.sSup_le _ ha
    rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).1
  have h₂ : sSup ((fun x => ‖fderiv ℝ G x‖) '' U) ≤ b/s := by
    apply Real.sSup_le _ (div_nonneg hb hs.le)
    rintro _ ⟨x,hx,rfl⟩
    exact (le_div_iff₀ hs).mpr (by linarith [(h x hx).2])
  exact add_le_add h₁ ((mul_le_mul_of_nonneg_left h₂ hs.le).trans_eq (mul_div_cancel₀ _ hs.ne'))

/-- The exact output conventions in Lemma 8.39, with the original prescribed outer
quotient and open dyadic parameter annulus. -/
structure IsDyadicQuotientNeck {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (x : M)
    (Q : RoundSphereQuotient V 3) (α N : ℕ) (ε : ℝ)
    (P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) : Prop where
  source : P.source = (fun z => z.1.val) ⁻¹' Ioo (dyadicRadius (α+N)/2) (2*dyadicRadius α)
  capture : (fun y => (riemannianEDistOf g y x).toReal) ⁻¹'
    Ioo (dyadicRadius (α+N)/2) (2*dyadicRadius α) ⊆ P.target
  enclosure : P.target ⊆ (fun y => (riemannianEDistOf g y x).toReal) ⁻¹'
    Ioo ((1-ε)*(dyadicRadius (α+N)/2)) ((1+ε)*(2*dyadicRadius α))
  metric : ∀ i : Fin (N + 1), dyadicCartesianMetricError
    (pullbackMetricCoefficients g (P ∘ roundShellCover Q)) (dyadicRadius (α+i)) < ε

/-- For every finite list of possible local models there is one threshold before all
geometry and every number of scales. The global map uses exactly the first chosen
chart's spherical quotient. -/
theorem exists_exact_neck_of_marked_chart_family (models : Finset (RoundSphereQuotient.{0, 0} V 3))
    {ε : ℝ} (hε : 0 < ε) : ∃ γ > (0:ℝ), ∀ (M : Type) [TopologicalSpace M]
    [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
    (α N : ℕ) (Q : Fin (N + 1) → RoundSphereQuotient.{0, 0} V 3)
    (e : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × (Q i).Q) M ∞),
    (∀ i, Q i ∈ models) → (∀ i, IsMarkedC1RoundShellApproximation (Q i)
      (scaleMetric ((dyadicRadius (α+i))⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g)
      p (1/4) 3 γ (e i)) →
    ∃ P, IsDyadicQuotientNeck g p (Q 0) α N ε P := by
  obtain ⟨K,hK,hw⟩ := exists_exact_end_reparameterization
  obtain ⟨C,hC,hM⟩ := exists_metric_bound_on_corrected_dyadic_cores
  let D := 512 + 32*K*(C+1)
  let δ := min ε 1 / D
  have hKC : 0 < K*C := mul_pos (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hC)
  have hD : 0 < D := by dsimp [D]; linarith
  have hδ : 0 < δ := div_pos (lt_min hε zero_lt_one) hD
  have h₁ : δ*D ≤ 1 := (div_mul_cancel₀ _ hD.ne').le.trans (min_le_right ..)
  have h₂ : δ*D ≤ ε := (div_mul_cancel₀ _ hD.ne').le.trans (min_le_left ..)
  have hk := mul_le_mul_of_nonneg_right hK hδ.le
  have hc := mul_le_mul_of_nonneg_right hC hδ.le
  have hkc := mul_le_mul_of_nonneg_right hk (show 0 ≤ C by linarith)
  have hδ' : δ ≤ 1/512 := by dsimp only [D] at h₁; linarith
  have hδ₁ : 12*δ ≤ ε := by dsimp only [D] at h₂; linarith
  let τ := 7*C*δ
  have hτ : 0 ≤ τ := by dsimp [τ]; linarith
  have hsmall : τ+K*(3*δ) ≤ 1 := by dsimp only [D] at h₁; dsimp [τ]; linarith
  have hend : K*(τ+3*δ) + K*(τ+3*δ) < ε := by dsimp only [D] at h₂; dsimp [τ]; linarith
  obtain ⟨γ,hγ,hγδ,hg⟩ := exists_neck_of_original_dyadic_shells models hδ hδ'
  refine ⟨γ,hγ,?_⟩
  intro M top ch sm g p α N Q e hQ he
  obtain ⟨H,P,hs,hin,hout,hP⟩ := hg M g p α N Q e hQ he
  have hm := hM M g p α N Q e δ hδ.le hδ' (fun i => (he i).mono hγδ) H
  let a := dyadicRadius (α+N)/2
  let b := 2*dyadicRadius α
  let w := 3*δ
  have ha : 0 < a := half_pos (dyadicRadius_pos _)
  have hab : 4*a ≤ b := by dsimp [a,b]; linarith [dyadicRadius_antitone (Nat.le_add_right α N)]
  have hl : (1-2*w)*a = (1/2-3*δ)*dyadicRadius (α+N) := by dsimp [w,a]; ring
  have hu : (1+w/2)*b = (2+3*δ)*dyadicRadius α := by dsimp [w,b]; ring
  have hmetric (x : V) (hx : ‖x‖ ∈ Ioo ((1-2*w)*a) ((1+w/2)*b)) :
      let B := pullbackMetricCoefficients g (P ∘ roundShellCover (Q 0))
      ‖B x - cartesianFlatMetric‖ + 2*‖x‖*‖fderiv ℝ B x‖ ≤ τ := by
    obtain ⟨h₃,h₄⟩ := cartesian_metric_bound_on_glued_neck (Q 0) g α N (show 0 ≤ 3*δ by linarith)
      (by linarith) _ P hP hm x (hl ▸ hx.1) (hu ▸ hx.2)
    have h₅ := h₄.trans (mul_le_mul_of_nonneg_right (show 2+3*δ ≤ 3 by linarith)
      (mul_nonneg (by linarith) hδ.le))
    dsimp only [τ]; linarith
  obtain ⟨E,hE,hT,hbound⟩ := hw M g (Q 0) P a b w τ ha hab (by dsimp [w]; linarith)
    (by dsimp [w]; linarith) hτ hsmall (by simpa only [hl,hu,Nat.add_zero] using hs) hmetric
  refine ⟨E,hE,?_,?_,?_⟩
  · rw [hT]
    simpa only [one_div,div_eq_inv_mul,mul_one,Nat.add_zero] using hin
  · rw [hT]
    intro y hy
    obtain ⟨hy₀,hy₁⟩ := hout hy
    have hL := mul_le_mul_of_nonneg_right hδ₁ (dyadicRadius_pos (α+N)).le
    have hU := mul_le_mul_of_nonneg_right (show 3*δ ≤ ε by linarith) (dyadicRadius_pos α).le
    change (1-ε)*(dyadicRadius (α+N)/2) < _ ∧ _ < (1+ε)*(2*dyadicRadius α)
    simp only [Nat.add_zero] at hy₁
    constructor <;> linarith
  · intro i
    apply lt_of_le_of_lt _ hend
    have hW : 0 ≤ K*(τ+3*δ) := mul_nonneg (by linarith) (by linarith)
    apply dyadicCartesianMetricError_le_of_bounds _ (dyadicRadius_pos _) hW hW
    intro x hx
    have h₀ := dyadicRadius_antitone (show α+i ≤ α+N by omega)
    have h₁' := dyadicRadius_antitone (Nat.le_add_right α i)
    have hx' : ‖x‖ ∈ Ioo a b := ⟨by dsimp [a]; linarith [hx.1],by dsimp [b]; linarith [hx.2]⟩
    have h := hbound x hx'
    let A := pullbackMetricCoefficients g (E ∘ roundShellCover (Q 0))
    change ‖A x-cartesianFlatMetric‖ + 2*‖x‖*‖fderiv ℝ A x‖ ≤ K*(τ+3*δ) at h
    have hle := mul_le_mul_of_nonneg_right (show dyadicRadius (α+i) ≤ 2*‖x‖ by linarith [hx.1])
      (norm_nonneg (fderiv ℝ A x))
    exact ⟨by linarith [mul_nonneg (norm_nonneg x) (norm_nonneg (fderiv ℝ A x))],
      by linarith [norm_nonneg (A x-cartesianFlatMetric)]⟩

end DifferentialGeometry.FourManifold
