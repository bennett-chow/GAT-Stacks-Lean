/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularFamily
import HarmonicMaps.QuantitativeStratification.SymmetryAffineCenter
import HarmonicMaps.Analysis.Sobolev.ScaledWeakEnergy
import HarmonicMaps.Geometry.Reifenberg.LimitAffineOffset

/-!
# Positive symmetry on the actual annular candidate

The original chosen planes, normalized family and actual cutoff limit are
retained. Both fine and fallback certificates bound the actual assigned direction
and yield positive symmetry
on the original strict cutoff window. Higher nonsymmetry, energy pinching
and the full annular conclusion remain separate obligations.

Source: Chow--Jiang--Naber, working v48, Chapter9.tex,
`e:annular_decomp:positive_symmetry_budget`.
The shared normal-shift endpoint and joint Gram parameters correspond to
working v87, Chapter9, `p:annular_decomp:gram_window_joint`. They retain
the original Good deficit, selected fine score and normal shift separately.

-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem affine_center_coefficient_le {r R K : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hRK : R / r ≤ K) :
    ((r / R) ^ 2 + 2) * (R / r) ^ d ≤ 3 * K ^ d := by
  have hR : 0 < R := hr.trans_le hrR
  have hratio0 : 0 ≤ r / R := div_nonneg hr.le hR.le
  have hratio1 : r / R ≤ 1 := (div_le_one hR).mpr hrR
  have hsq := pow_le_pow_left₀ hratio0 hratio1 2
  have hp := pow_le_pow_left₀ (div_nonneg hR.le hr.le) hRK d
  apply mul_le_mul (by nlinarith only [hsq]) hp
    (pow_nonneg (div_nonneg hR.le hr.le) d) (by norm_num)

/-- The actual assigned affine-plane direction has rank k and a quantitative
score bound on every strict cutoff query. The original fine score center and
normal displacement remain separate inputs. The estimate retains the SAME
L,hF,D and requires no requested output tolerance. -/
theorem weakSymmetryEnergy_direction_le_on_actual_annular_limit_of_normal_shifts
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    {k : ℕ} (P₀ : Submodule ℝ E) (hP₀ : Module.finrank ℝ P₀ = k)
    {δ Λ ξ : ℝ} (hξ : 0 ≤ ξ) (h4 : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {c : E → ℝ} {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
    (L : E → ℝ → AffineSubspace ℝ E)
    (hF : IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))))
    (D : Reifenberg.CutoffData (fun x => c ((2 : ℝ) • x) / 2) M₁ M₂)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (hfallback : ∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace)
    (hfine : ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E) (w : E), z ∈ ball (0 : E) 3 ∧
        dist z x < 3 * r / 4 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
        w - z ∈ Pᗮ ∧ ‖w - z‖ ≤ ξ * r ∧ L x r = AffineSubspace.mk' w P)
    {x : E} {r : ℝ}
    (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hr : 0 < r) (hr2 : r ≤ 2) (hcr : c x < r) :
    Module.finrank ℝ (L x r).direction = k ∧
      weakSymmetryEnergy hu (L x r).direction x r ≤
        3 * (4 * (10 : ℝ) ^ 16) ^ d * δ +
          2 * ((((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) ^ 2) *
            ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : E) 1))) * Λ) := by
  let H : ℝ := (10 : ℝ) ^ 16
  let α : ℝ := (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)
  let η : ℝ := α + ξ
  let Ebound : ℝ := (4 / ((2 : ℝ) ^ d * volume.real (ball (0 : E) 1))) * Λ
  have hδ : 0 < δ := (weakSymmetryEnergy_nonneg hu P₀ 0 4).trans_lt hglobal
  have hoff : infDist x (L x r : Set E) ≤ α * r :=
    D.infDist_physical_plane_le_of_mem_normalized_limit hF hsmall hx hx2 hcr
      (by linarith only [hr2])
  have hoffFallback : infDist x (L x r : Set E) ≤ η * r :=
    hoff.trans (by dsimp only [η]; nlinarith only [hξ, hr])
  have hscaled : r ^ 2 * (⨍ y in ball x r, weakEnergyDensity hu y) ≤ Ebound :=
    h.scaled_average_weakEnergyDensity_le_on_ball_two hΩ h4 hx2 hr hr2 henergy
  by_cases hrfine : r < 1 / H
  · obtain ⟨z, P, w, hz3, hzx, hP, hs, hn, hshift, hL⟩ := hfine x r hr hrfine hcr.le
    have hH : 2 ≤ H := by norm_num [H]
    have hHr : H * r < 1 := by
      simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < H)).mp hrfine
    have houter : ball z (H * r) ⊆ Ω := by
      apply Set.Subset.trans ?_ h4
      apply ball_subset_ball'
      have hz : dist z 0 < 3 := hz3
      linarith only [hz, hHr]
    have hcontain : ball x r ⊆ ball z (H * r) := by
      apply ball_subset_ball'
      rw [dist_comm]
      have h2r : 2 * r ≤ H * r := mul_le_mul_of_nonneg_right hH hr.le
      linarith only [hzx, h2r, hr]
    have hnormal : infDist x (AffineSubspace.mk' z P : Set E) ≤ η * r := by
      have hnear : infDist x (AffineSubspace.mk' w P : Set E) ≤ α * r := by
        simpa only [hL] using hoff
      rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal] at hnear ⊢
      have hxz : x - z = (x - w) + (w - z) := by abel
      rw [hxz, map_add, Submodule.starProjection_eq_self_iff.mpr hn]
      exact (norm_add_le _ _).trans ((add_le_add hnear hshift).trans_eq (by dsimp [η]; ring))
    have hco := affine_center_coefficient_le (d := d) hr
      (R := H * r) (by nlinarith only [hH, hr]) (K := 4 * H) ?_
    · have hscore := weakSymmetryEnergy_le_of_affine_offset_and_scaled_energy hu P hr
        houter hcontain hs.le hnormal hscaled
      have hcoδ := mul_le_mul_of_nonneg_right hco hδ.le
      rw [hL, AffineSubspace.direction_mk']
      exact ⟨hP, hscore.trans (add_le_add hcoδ le_rfl)⟩
    · have heq : (H * r) / r = H := by field_simp
      rw [heq]
      linarith only [hH]
  · have hrfallback : 1 / H ≤ r := le_of_not_gt hrfine
    have hL := hfallback x r hrfallback
    have hPzero : P₀.toAffineSubspace = AffineSubspace.mk' (0 : E) P₀ := by
      ext y
      simp [AffineSubspace.mem_mk', vsub_eq_sub]
    have hcontain : ball x r ⊆ ball (0 : E) 4 := by
      apply ball_subset_ball'
      have hdist : dist x 0 < 2 := hx2
      linarith only [hdist, hr2]
    have hco := affine_center_coefficient_le (d := d) hr
      (R := 4) (by linarith only [hr2]) (K := 4 * H) ?_
    · have hscore := weakSymmetryEnergy_le_of_affine_offset_and_scaled_energy hu P₀ hr
        h4 hcontain hglobal.le (by simpa only [hL, hPzero] using hoffFallback) hscaled
      have hcoδ := mul_le_mul_of_nonneg_right hco hδ.le
      rw [hL, Submodule.toAffineSubspace_direction]
      exact ⟨hP₀, hscore.trans (add_le_add hcoδ le_rfl)⟩
    · apply (div_le_iff₀ hr).mpr
      have hHr : 1 ≤ r * H := (div_le_iff₀ (by positivity : 0 < H)).mp hrfallback
      nlinarith only [hHr]


/-- Actual-limit positive symmetry with independent retained normal displacement.
This is the strict-tolerance specialization of the assigned-direction estimate. -/
theorem isQuantitativelySymmetric_on_actual_annular_limit_of_normal_shifts
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    {k : ℕ} (P₀ : Submodule ℝ E) (hP₀ : Module.finrank ℝ P₀ = k)
    {δ Λ β ξ : ℝ} (hξ : 0 ≤ ξ) (h4 : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {c : E → ℝ} {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
    (L : E → ℝ → AffineSubspace ℝ E)
    (hF : IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))))
    (D : Reifenberg.CutoffData (fun x => c ((2 : ℝ) • x) / 2) M₁ M₂)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (hfallback : ∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace)
    (hfine : ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E) (w : E), z ∈ ball (0 : E) 3 ∧
        dist z x < 3 * r / 4 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
        w - z ∈ Pᗮ ∧ ‖w - z‖ ≤ ξ * r ∧ L x r = AffineSubspace.mk' w P)
    {x : E} {r : ℝ}
    (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hr : 0 < r) (hr2 : r ≤ 2) (hcr : c x < r)
    (htolerance :
      3 * (4 * (10 : ℝ) ^ 16) ^ d * δ +
        2 * ((((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : E) 1))) * Λ) < β) :
    IsQuantitativelySymmetric hu k β x r := by
  obtain ⟨hP, hscore⟩ :=
    weakSymmetryEnergy_direction_le_on_actual_annular_limit_of_normal_shifts
      h hΩ P₀ hP₀ hξ h4 hglobal henergy L hF D hsmall hfallback hfine hx hx2 hr hr2 hcr
  have hinner : ball x r ⊆ Ω := by
    apply Set.Subset.trans ?_ h4
    apply ball_subset_ball'
    have hdist : dist x 0 < 2 := hx2
    linarith only [hdist, hr2]
  exact ⟨hr, hinner, (L x r).direction, hP, hscore.trans_lt htolerance⟩


/-- Thin actual-limit bridge for the exact chosen physical planes. The family
constructor supplies its two plane certificates; the existing cutoff producer
supplies D. All remaining smallness is shown explicitly in the output budget. -/
theorem isQuantitativelySymmetric_on_actual_annular_limit
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    {k : ℕ} (P₀ : Submodule ℝ E) (hP₀ : Module.finrank ℝ P₀ = k)
    {δ Λ β : ℝ} (h4 : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {c : E → ℝ} {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
    (L : E → ℝ → AffineSubspace ℝ E)
    (hF : IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))))
    (D : Reifenberg.CutoffData (fun x => c ((2 : ℝ) • x) / 2) M₁ M₂)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (hfallback : ∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace)
    (hfine : ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E), z ∈ ball (0 : E) 3 ∧
        dist z x < 3 * r / 4 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
        L x r = AffineSubspace.mk' z P)
    {x : E} {r : ℝ}
    (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hr : 0 < r) (hr2 : r ≤ 2) (hcr : c x < r)
    (htolerance :
      3 * (4 * (10 : ℝ) ^ 16) ^ d * δ +
        2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : E) 1))) * Λ) < β) :
    IsQuantitativelySymmetric hu k β x r := by
  simpa only [add_zero] using
    isQuantitativelySymmetric_on_actual_annular_limit_of_normal_shifts
      h hΩ P₀ hP₀ (ξ := 0) (by norm_num) h4 hglobal henergy L hF D hsmall hfallback
      (fun x r hr hrcap hcr => by
        obtain ⟨z, P, hz, hdist, hP, hs, hL⟩ := hfine x r hr hrcap hcr
        exact ⟨z, P, z, hz, hdist, hP, hs, by simp, by simp, hL⟩)
      hx hx2 hr hr2 hcr (by simpa only [add_zero] using htolerance)

end DeGiorgi
