/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarDerivative
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarConnection

/-! # The polar diagonal metric is the actual pullback of the global Cartesian metric -/

noncomputable section

open Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild.Polar

private theorem orthogonal_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E} (h₁ : ⟪p, p⟫ = 1) (h₂ : ⟪p, q⟫ = 0) (h₃ : ⟪q, q⟫ = 1)
    (a b c d : ℝ) : ⟪a • p + b • q,c • p + d • q⟫ = a * c + b * d := by
  have h := (real_inner_comm p q).trans h₂
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h₁,h₂,h₃,h]; ring

private theorem orthogonal_triple {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q s : E} (h₁ : ⟪p, p⟫ = 1) (h₂ : ⟪p, q⟫ = 0) (h₃ : ⟪p, s⟫ = 0)
    (h₄ : ⟪q, q⟫ = 1) (h₅ : ⟪q, s⟫ = 0) (h₆ : ⟪s, s⟫ = 1) (a b c d e f : ℝ) :
    ⟪a • p + (b • q + c • s),d • p + (e • q + f • s)⟫ = a * d + b * e + c * f := by
  have h₂' := (real_inner_comm p q).trans h₂
  have h₃' := (real_inner_comm p s).trans h₃
  have h₅' := (real_inner_comm q s).trans h₅
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h₁,h₂,h₃,h₄,h₅,h₆,h₂',h₃',h₅']; ring

private theorem plane_scalar {m r ρ : ℝ} (hm : 0 < m) (hr : m < r)
    (hρsq : ρ ^ 2 = 4 * m * (r - m)) (a b c d : ℝ) :
    m / r * ((2 * m / ρ * a) * (2 * m / ρ * c) + (ρ / (2 * m) * b) * (ρ / (2 * m) * d)) +
      (r + m) / (4 * m ^ 2 * r) * ((ρ * (2 * m / ρ * a)) * (ρ * (2 * m / ρ * c))) =
        r / (r - m) * a * c + (r - m) / r * b * d := by
  have hr₀ := (hm.trans hr).ne'
  let A := 2 * m / ρ
  let B := ρ / (2 * m)
  have h₁ : m / r + (r + m) / (4 * m ^ 2 * r) * ρ ^ 2 = r / m := by
    rw [hρsq]; field_simp [hr₀]; ring
  have h₂ : r / m * A ^ 2 = r / (r - m) := by
    dsimp [A]; rw [div_pow,hρsq]; field_simp; ring
  have h₃ : m / r * B ^ 2 = (r - m) / r := by
    dsimp [B]; rw [div_pow,hρsq]; field_simp; ring
  calc
    _ = (m / r + (r + m) / (4 * m ^ 2 * r) * ρ ^ 2) * A ^ 2 * a * c +
          (m / r * B ^ 2) * b * d := by dsimp [A,B]; ring
    _ = _ := by rw [h₁,h₂,h₃]

private theorem polar_scalar {r s a z : ℝ} (hs : 0 < s) (ha : 0 < a)
    (haz : a ^ 2 = 1 - z ^ 2) (u v t U V T : ℝ) :
    r ^ 2 / s ^ 2 * (s * (s * (t * T + (u/a) * (U/a) + (a*v) * (a*V)))) +
      (1 - r ^ 2) / (s ^ 2) ^ 2 * ((s * (s * t)) * (s * (s * T))) =
      r ^ 2 / (1 - z ^ 2) * u * U + r ^ 2 * (1 - z ^ 2) * v * V + t * T := by
  rw [← haz]
  field_simp; ring

/-- Pullback of the global metric along the smooth polar parametrization. -/
theorem metric_inner_chartMap {m : ℝ} (hm : 0 < m) (w : regular m) (v u : Coordinates) :
    (metric m hm).inner (chartMap m w) (mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) (chartMap m) w v)
        (mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) (chartMap m) w u) =
      ∑ i, diag m i (w.val 0) (w.val 2) * v i * u i := by
  let r := w.val 0
  let z := w.val 2
  let ρ := rho m r
  let α := latitudeFactor z
  let s := Real.exp (w.val 4)
  let θ := w.val 1 / (2 * m)
  let φ := w.val 3
  have hr : m < r := w.property.1
  have hz : 0 < 1 - z ^ 2 := w.property.2
  have hα := latitudeFactor_pos hz
  have hs : 0 < s := Real.exp_pos _
  obtain ⟨hc,hct,ht⟩ := circle_frame θ
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := spherical_frame hz φ
  have hP (v u : Coordinates) : ⟪planeVelocity m w.val v,planeVelocity m w.val u⟫ =
      (2 * m / ρ * v 0) * (2 * m / ρ * u 0) + (ρ / (2 * m) * v 1) * (ρ / (2 * m) * u 1) :=
    orthogonal_pair hc hct ht _ _ _ _
  have hP' (v : Coordinates) : ⟪planeMap m w.val,planeVelocity m w.val v⟫ =
      ρ * (2 * m / ρ * v 0) := by
    change ⟪ρ • circle θ,_ • circle θ + _ • circleTangent θ⟫ = _
    simp only [inner_add_right,real_inner_smul_left,real_inner_smul_right,hc,hct]; ring
  have hY (v u : Coordinates) : ⟪polarVelocity w.val v,polarVelocity w.val u⟫ =
      s * (s * (v 4 * u 4 + (v 2 / α) * (u 2 / α) + (α * v 3) * (α * u 3))) := by
    unfold polarVelocity
    rw [real_inner_smul_left,real_inner_smul_right]
    exact congrArg (fun b => s * (s * b)) (orthogonal_triple h₁ h₂ h₃ h₄ h₅ h₆ _ _ _ _ _ _)
  have hY' (v : Coordinates) : ⟪polarMap w.val,polarVelocity w.val v⟫ = s * (s * v 4) := by
    change ⟪s • spherical z φ,s • (_ • spherical z φ + (_ • meridian z φ + _ • azimuth φ))⟫ = _
    simp only [real_inner_smul_left,real_inner_smul_right,inner_add_right,h₁,h₂,h₃]; ring
  have hss : polarSq (chartMap m w).val = s ^ 2 := by
    change ⟪s • spherical z φ,s • spherical z φ⟫ = _
    rw [real_inner_smul_left,real_inner_smul_right,h₁]; ring
  rw [mfderiv_chartMap hm w v,mfderiv_chartMap hm w u,metric_inner,cartMetricField_apply,
    polar_radius hm,hss]
  change m / r * ⟪planeVelocity m w.val v,planeVelocity m w.val u⟫ +
    (r + m) / (4 * m ^ 2 * r) * (⟪planeMap m w.val,planeVelocity m w.val v⟫ *
      ⟪planeMap m w.val,planeVelocity m w.val u⟫) +
    r ^ 2 / s ^ 2 * ⟪polarVelocity w.val v,polarVelocity w.val u⟫ +
    (1 - r ^ 2) / (s ^ 2) ^ 2 * (⟪polarMap w.val,polarVelocity w.val v⟫ *
      ⟪polarMap w.val,polarVelocity w.val u⟫) = _
  rw [hP,hP',hP',hY,hY',hY', plane_scalar hm hr (rho_sq hm hr),add_assoc _ (_ * _),
    polar_scalar hs hα (Real.sq_sqrt hz.le)]
  norm_num [diag,sum_coordinates,r,z]; ring

end DifferentialGeometry.Schwarzschild.Polar
