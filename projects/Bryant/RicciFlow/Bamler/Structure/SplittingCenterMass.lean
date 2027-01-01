/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.CenterBallConcentration
import RicciFlow.Analysis.Heat.Evolving.TwoPoleWasserstein

/-! # Center-ball mass from the original earlier Wasserstein separation

This supplies `eq_dtstart_12_D_0` and `eq_nu_Bi` in Bamler III,
`Cl_nabzizj_geq_la2`, whenever both terminal gaps are at most twice
the squared separation scale.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Earlier Wasserstein separation constructs actual centers whose first
ball has mass at least one half for its own pole and at most `32 Hn / D²`
for the other pole. No centers or concentration estimates are supplied as
premises. The result only requires super-Ricci evolution. -/
theorem exists_centers_mass_bounds_of_wasserstein_separation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b v s U V ℓ D : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (ξ : TangentSpace I x),
      -2 * ricciTensor (g t) x ξ ξ ≤ deriv (fun u => (g u).inner x ξ ξ) t)
    (hav : a ≤ v) (hvs : v ≤ s) (hsU : s ≤ U) (hsV : s ≤ V)
    (hUb : U ≤ b) (hVb : V ≤ b) (hℓ : 0 < ℓ)
    (hD : 8 * Real.sqrt (2 * Hn (Module.finrank ℝ E)) ≤ D)
    (hτU : U - s ≤ 2 * ℓ ^ 2) (hτV : V - s ≤ 2 * ℓ ^ 2) (p q : M)
    (hsep : D * ℓ ≤ (riemannianWassersteinOne (g v)
      (conjugateKernelProbability g K hK hav (hvs.trans hsU) hUb p)
      (conjugateKernelProbability g K hK hav (hvs.trans hsV) hVb q)).toReal) :
    ∃ z w : M, IsHnCenter g K p U s z ∧ IsHnCenter g K q V s w ∧
      D * ℓ / 2 ≤ (riemannianEDistOf (g s) z w).toReal ∧
      (1 / 2 : ℝ) ≤ (conjugateKernelMeasure g K U p s).real
        (riemannianBallOf (g s) z (2 * Real.sqrt (Hn (Module.finrank ℝ E)) * ℓ)) ∧
      (conjugateKernelMeasure g K V q s).real
        (riemannianBallOf (g s) z (2 * Real.sqrt (Hn (Module.finrank ℝ E)) * ℓ)) ≤
          32 * Hn (Module.finrank ℝ E) / D ^ 2 := by
  let H := Hn (Module.finrank ℝ E)
  have hH : 0 < H := Hn_pos _
  have hD0 : 0 < D := (mul_pos (by norm_num : (0 : ℝ) < 8)
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) hH))).trans_le hD
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR (hav.trans hvs) hsU hUb p
  obtain ⟨w, hw⟩ := hK.exists_isHnCenter hg hSR (hav.trans hvs) hsV hVb q
  have hm := hK.wassersteinOne_two_poles_toReal_mono hg hav hvs hsU hUb hsV hVb
    (fun t ht => hSR t ⟨hav.trans_lt ht.1, ht.2.trans_le (hsU.trans hUb)⟩) p q
  have hc := hz.wassersteinOne_le_dist_add hK (hav.trans hvs) hUb hVb hw
  have hroot (τ : ℝ) (hτ : τ ≤ 2 * ℓ ^ 2) :
      Real.sqrt (H * τ) ≤ Real.sqrt (2 * H) * ℓ := by
    have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ hH.le)
    rw [show H * (2 * ℓ ^ 2) = (2 * H) * ℓ ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * H), Real.sqrt_sq hℓ.le] at hh
    exact hh
  have hDℓ := mul_le_mul_of_nonneg_right hD hℓ.le
  have hrootℓ : 0 ≤ Real.sqrt (2 * H) * ℓ :=
    mul_nonneg (Real.sqrt_nonneg _) hℓ.le
  have hdist : D * ℓ / 2 ≤ (riemannianEDistOf (g s) z w).toReal := by
    have hi := hroot (U - s) hτU
    have hj := hroot (V - s) hτV
    change _ ≤ Real.sqrt (H * (U - s)) + _ + Real.sqrt (H * (V - s)) at hc
    change 8 * Real.sqrt (2 * H) * ℓ ≤ D * ℓ at hDℓ
    linarith only [hsep, hm, hc, hi, hj, hDℓ, hrootℓ]
  have hr : 0 < 2 * Real.sqrt H * ℓ := by positivity
  have hR : 0 < D * ℓ / 4 := by positivity
  have hr2 : (2 * Real.sqrt H * ℓ) ^ 2 = 4 * H * ℓ ^ 2 := by
    calc
      _ = 4 * (Real.sqrt H) ^ 2 * ℓ ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hH.le]
  have hsmall : H * (U - s) / (2 * Real.sqrt H * ℓ) ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    rw [hr2]
    nlinarith only [mul_le_mul_of_nonneg_left hτU hH.le]
  have hown := hz.one_sub_variance_div_le_ball_mass hK (hav.trans hvs) hUb hr
  have hhalf : (1 / 2 : ℝ) ≤ (conjugateKernelMeasure g K U p s).real
      (riemannianBallOf (g s) z (2 * Real.sqrt H * ℓ)) := by
    linarith only [hown, hsmall]
  have hrad : 2 * Real.sqrt H * ℓ + D * ℓ / 4 ≤
      (riemannianEDistOf (g s) z w).toReal := by
    have hsqrt := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (show H ≤ 2 * H by linarith only [hH])) hℓ.le
    change 8 * Real.sqrt (2 * H) * ℓ ≤ D * ℓ at hDℓ
    linarith only [hsqrt, hDℓ, hdist]
  have hother := hw.separated_ball_mass_le hK (hav.trans hvs) hVb hR hrad
  have htail : H * (V - s) / (D * ℓ / 4) ^ 2 ≤ 32 * H / D ^ 2 := by
    calc
      _ ≤ H * (2 * ℓ ^ 2) / (D * ℓ / 4) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτV hH.le) (sq_nonneg _)
      _ = _ := by field_simp [hD0.ne', hℓ.ne']; ring
  exact ⟨z, w, hz, hw, hdist, hhalf, hother.trans htail⟩

end RicciFlow.Bamler.Structure
