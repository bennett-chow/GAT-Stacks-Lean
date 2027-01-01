/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqLocal
import RicciFlow.Analysis.Manifold.CenterOfMassParamIsometryBridge

/-! # Local isometric transport of the confined length distance and the centre energy

Hamilton 1995, *A compactness property for solutions of the Ricci flow*, §4 (the centre of
mass is intrinsic); used for the chart consistency of the centres of mass in the gluing of
Bamler II, arXiv v2, Theorem 9.31 (`LimitRowGlueCenterChartConsistencyStatement`).

* `lrgccCoordEDist_transport`: for radii `r` and metric bounds `m ‖v‖² ≤ g ≤ L ‖v‖²` there is
  `ρ > 0`, depending only on `(r, m, L)`, such that a `C¹` isometry `χ` between open sets
  `U' ⊇ B(x₀, r)` and `V' ⊇ B(z₀, r)`, with a `C¹` isometric left inverse, preserves the confined
  length distances on any `U ⊇ B(x₀, r)` and `V ⊇ B(z₀, r)` between points of `B(x₀, ρ)` whose
  images lie in `B(z₀, ρ)`. Proof: the locality of the length distance (the argument of
  `coordEDistLocal`, with the radius chosen before the centre) and
  `coordEDist_eq_of_isometricOn`.
* `lrgccCenterEnergy_congr`: two centre energies agree when the distances of all terms of
  nonzero weight agree.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open RicciFlow.Analysis.Manifold
open scoped ContDiff Topology ENNReal Manifold

namespace RicciFlow.Bamler.Structure

/-- **Uniform locality of the confined length distance.** The radius of `coordEDistLocal`
depends only on `(R, c, C)`, not on the centre. (The proof of `coordEDistLocal`, with `ρ` fixed
before `x₀`.) -/
private theorem lrgcc_coordEDist_local_uniform (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R c C : ℝ} (hR : 0 < R) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∀ (x₀ : E) (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ),
      Metric.ball x₀ R ⊆ U →
      (∀ x ∈ Metric.ball x₀ R, ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v ∧ g x v v ≤ C * ‖v‖ ^ 2) →
      ∀ y ∈ Metric.ball x₀ ρ, ∀ p ∈ Metric.ball x₀ ρ,
        coordEDist U g y p = coordEDist (Metric.ball x₀ R) g y p := by
  obtain ⟨L₀, hL₀, hexit⟩ := exists_le_length_of_coercive (E := E) hc (by positivity : 0 < R / 4)
  set ρ := min (R / 4) (L₀ / (2 * (Real.sqrt C + 1))) with hρdef
  have hsC : 0 < Real.sqrt C + 1 := by positivity
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρR : ρ ≤ R / 4 := min_le_left _ _
  have hρL : ρ ≤ L₀ / (2 * (Real.sqrt C + 1)) := min_le_right _ _
  refine ⟨ρ, hρ, by linarith, fun x₀ U g hBU hg y hy p hp => le_antisymm ?_ ?_⟩
  · unfold coordEDist
    exact iInf_mono fun γ => iInf_mono fun _ => iInf_mono' fun hB =>
      ⟨fun t => hBU (hB t), le_rfl⟩
  · have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hy
    have hpR : p ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hp
    have hseg : coordEDist (Metric.ball x₀ R) g y p ≤ ENNReal.ofReal L₀ := by
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (p - y) ∈ Metric.ball x₀ R :=
        fun t ht => (convex_ball x₀ R).add_smul_sub_mem hyR hpR ht
      refine (coordEDist_le_of_segment (C := C) hmem
        (fun t ht => (hg _ (hmem t ht) (p - y)).2)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : ‖p - y‖ < 2 * ρ := by
        rw [← dist_eq_norm]
        have := dist_triangle p x₀ y
        rw [Metric.mem_ball] at hy hp
        rw [dist_comm x₀ y] at this
        linarith
      have h2 : (Real.sqrt C + 1) * (2 * ρ) ≤ L₀ := by
        rw [le_div_iff₀ (by positivity)] at hρL
        linarith
      have h3 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
      nlinarith [norm_nonneg (p - y)]
    refine le_iInf fun η => le_iInf fun hη => le_iInf fun _ => ?_
    by_cases hin : ∀ t, η t ∈ Metric.ball x₀ R
    · exact iInf_le_of_le η (iInf_le_of_le hη (iInf_le _ hin))
    · push Not at hin
      obtain ⟨t, ht⟩ := hin
      have ht' : R ≤ dist (η t) x₀ := not_lt.1 ht
      have hd : R / 4 ≤ dist (η t) p := by
        have := dist_triangle (η t) p x₀
        rw [Metric.mem_ball] at hp
        linarith
      have hcoer : ∀ x ∈ Metric.ball p (2 * (R / 4)), ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v := by
        intro x hx v
        refine (hg x ?_ v).1
        rw [Metric.mem_ball] at hx hp ⊢
        have := dist_triangle x p x₀
        linarith
      exact hseg.trans (hexit g p y η hη hcoer ⟨t, hd⟩)

/-- **Local isometric transport of the confined length distance.** For `r, m > 0` and `L` there
is `ρ > 0` such that: if `B(x₀, r) ⊆ U ∩ U'` and `B(z₀, r) ⊆ V ∩ V'`, with `U', V'` open and
`m ‖v‖² ≤ g ≤ L ‖v‖²` on `B(x₀, r)`, `m ‖v‖² ≤ h ≤ L ‖v‖²` on `B(z₀, r)`, and `χ : U' → V'`,
`χ' : V' → U'` are `C¹`, `χ' ∘ χ = id` on `U'`, and both are isometric, then
`coordEDist V h (χ y) (χ p) = coordEDist U g y p` for `y, p ∈ B(x₀, ρ)` with
`χ y, χ p ∈ B(z₀, ρ)`. -/
theorem lrgccCoordEDist_transport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r m L : ℝ} (hr : 0 < r) (hm : 0 < m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (U U' : Set E) (V V' : Set F) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
      (h : F → F →L[ℝ] F →L[ℝ] ℝ) (x₀ : E) (z₀ : F) (χ : E → F) (χ' : F → E),
      IsOpen U' → IsOpen V' → Metric.ball x₀ r ⊆ U → Metric.ball x₀ r ⊆ U' →
      Metric.ball z₀ r ⊆ V → Metric.ball z₀ r ⊆ V' →
      (∀ x ∈ Metric.ball x₀ r, ∀ v : E, m * ‖v‖ ^ 2 ≤ g x v v ∧ g x v v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z₀ r, ∀ v : F, m * ‖v‖ ^ 2 ≤ h x v v ∧ h x v v ≤ L * ‖v‖ ^ 2) →
      ContDiffOn ℝ 1 χ U' → ContDiffOn ℝ 1 χ' V' → MapsTo χ U' V' → MapsTo χ' V' U' →
      (∀ z ∈ U', χ' (χ z) = z) →
      (∀ z ∈ U', ∀ v : E, h (χ z) (fderiv ℝ χ z v) (fderiv ℝ χ z v) = g z v v) →
      (∀ w ∈ V', ∀ v : F, g (χ' w) (fderiv ℝ χ' w v) (fderiv ℝ χ' w v) = h w v v) →
      ∀ y ∈ Metric.ball x₀ ρ, ∀ p ∈ Metric.ball x₀ ρ, χ y ∈ Metric.ball z₀ ρ →
        χ p ∈ Metric.ball z₀ ρ → coordEDist V h (χ y) (χ p) = coordEDist U g y p := by
  obtain ⟨ρE, hρE, hρEr, hE⟩ := lrgcc_coordEDist_local_uniform E (C := L) hr hm
  obtain ⟨ρF, hρF, hρFr, hF⟩ := lrgcc_coordEDist_local_uniform F (C := L) hr hm
  refine ⟨min ρE ρF, lt_min hρE hρF, ?_⟩
  intro U U' V V' g h x₀ z₀ χ χ' hU' hV' hU hU'r hV hV'r hg hh hχ hχ' hmaps hmaps' hleft
    hiso hiso' y hy p hp hχy hχp
  have hyE : y ∈ Metric.ball x₀ ρE := Metric.ball_subset_ball (min_le_left _ _) hy
  have hpE : p ∈ Metric.ball x₀ ρE := Metric.ball_subset_ball (min_le_left _ _) hp
  have hχyF : χ y ∈ Metric.ball z₀ ρF := Metric.ball_subset_ball (min_le_right _ _) hχy
  have hχpF : χ p ∈ Metric.ball z₀ ρF := Metric.ball_subset_ball (min_le_right _ _) hχp
  have hyU' : y ∈ U' := hU'r (Metric.ball_subset_ball hρEr hyE)
  have hpU' : p ∈ U' := hU'r (Metric.ball_subset_ball hρEr hpE)
  rw [hF z₀ V h hV hh _ hχyF _ hχpF, ← hF z₀ V' h hV'r hh _ hχyF _ hχpF,
    hE x₀ U g hU hg _ hyE _ hpE, ← hE x₀ U' g hU'r hg _ hyE _ hpE]
  exact coordEDist_eq_of_isometricOn hU' hV' hχ hχ' hmaps hmaps' hleft hiso hiso' hyU' hpU'

/-- **Centre energies agree when the relevant distances agree.** If every term of nonzero weight
has the same distance, the two centre energies are equal. -/
theorem lrgccCenterEnergy_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {U : Set E} {V : Set F}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {h : F → F →L[ℝ] F →L[ℝ] ℝ} (w : ι → ℝ) {P : ι → E}
    {P₂ : ι → F} {y : E} {z : F}
    (hd : ∀ i, w i ≠ 0 → coordEDist V h z (P₂ i) = coordEDist U g y (P i)) :
    coordCenterEnergy V h w P₂ z = coordCenterEnergy U g w P y := by
  unfold coordCenterEnergy
  congr 1
  refine finsum_congr fun i => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · rw [hd i hi]

end RicciFlow.Bamler.Structure
