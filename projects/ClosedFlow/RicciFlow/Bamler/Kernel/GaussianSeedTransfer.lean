/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.CompactCenterLocation
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.MeasureTheory.Information.GaussianTail

/-!
# Transfer a pole Gaussian seed to actual kernel centers

A supplied rough Gaussian bound about the terminal pole transfers to every
actual `Hn`-center with one uniform coefficient and width. Compact Ricci
geometry supplies the center-location estimate, and actual Nash entropy
nonpositivity supplies the original-reference entropy normalization.

The pole Gaussian seed remains an explicit premise. This is a conditional
bootstrap dependency, not an unconditional Gaussian theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- A genuine pole-centered rough Gaussian seed for the same actual kernel
gives a uniform original-entropy Gaussian seed about every actual center.
The center-location estimate is produced from the compact Ricci geometry. -/
theorem exists_center_entropy_gaussian_seed_of_pole_gaussian_seed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hseed : ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (s t : ℝ), a ≤ s → s < t → t ≤ b → ∀ x y : M,
        K x t y s ≤ A * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) x y).toReal ^ 2 /
            (B * (t - s)))) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q : ℝ, 0 < Q ∧
      ∀ (s t : ℝ), a ≤ s → s < t → t ≤ b → ∀ x z : M,
        IsHnCenter S.family.metric K x t s z → ∀ y : M,
          K x t y s ≤ C * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
            Real.exp (-pointedNashEntropy S.family.metric K s t x) *
            Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 /
              (Q * (t - s))) := by
  obtain ⟨A, hA, B, hB, hpole⟩ := hseed
  obtain ⟨L, hL, hlocation⟩ :=
    exists_uniform_hnCenter_location_bound S hS hab.le hcarrier hflow hg
  refine ⟨A * Real.exp (L ^ 2 / B), mul_pos hA (Real.exp_pos _),
    2 * B, mul_pos (by norm_num) hB, ?_⟩
  intro s t has hst htb x z hz y
  let Δ := t - s
  let d := (riemannianEDistOf (S.family.metric s) z y).toReal
  let ρ := L * Real.sqrt Δ
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hρ : 0 ≤ ρ := mul_nonneg hL.le (Real.sqrt_nonneg _)
  have hloc : (riemannianEDistOf (S.family.metric s) x z).toReal ≤
      L * Real.sqrt (t - s) := hlocation K hK s t has hst.le htb x z hz
  have htri := riemannianEDistOf_toReal_triangle (S.family.metric s) z x y
    (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
  rw [riemannianEDistOf_comm (S.family.metric s) z x] at htri
  have hdist : max (d - ρ) 0 ≤ (riemannianEDistOf (S.family.metric s) x y).toReal :=
    max_le (by dsimp only [d, ρ, Δ]; linarith only [htri, hloc]) ENNReal.toReal_nonneg
  have hsq := pow_le_pow_left₀ (le_max_right (d - ρ) 0) hdist 2
  have hshift := ProbabilityTheory.gaussian_shift_exp_le
    (r := d) (d := ρ) (c := B * Δ / 4) (ε := 4)
    ENNReal.toReal_nonneg hρ (by positivity) (by norm_num)
  have hden : 4 * (B * Δ / 4) = B * Δ := by ring
  have hwide : (4 + 4) * (B * Δ / 4) = (2 * B) * Δ := by ring
  have hcost : ρ ^ 2 / (B * Δ) = L ^ 2 / B := by
    dsimp only [ρ]
    rw [mul_pow, Real.sq_sqrt hΔ.le]
    field_simp [hB.ne', hΔ.ne']
  rw [hden, hwide, hcost] at hshift
  have hgaussian :
      Real.exp (-(riemannianEDistOf (S.family.metric s) x y).toReal ^ 2 / (B * Δ)) ≤
        Real.exp (L ^ 2 / B) * Real.exp (-d ^ 2 / ((2 * B) * Δ)) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq)
      (mul_pos hB hΔ).le)).trans hshift
  have hN := pointedNashEntropy_nonpos S hS hK hg htb
    (fun q hq => hflow ⟨hq.1, hq.2.trans_le htb⟩)
    (fun q hq => hcarrier ⟨hq.1, hq.2.trans htb⟩)
    (τ := t - s) ⟨sub_pos.mpr hst, by linarith only [has]⟩ x
  rw [sub_sub_cancel] at hN
  have hEntropy : 1 ≤ Real.exp (-pointedNashEntropy S.family.metric K s t x) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonneg.mpr hN)
  have hpower : 0 ≤ A * Δ ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by positivity
  have hprefix : 0 ≤ A * Real.exp (L ^ 2 / B) *
      Δ ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by positivity
  calc
    K x t y s ≤ A * Δ ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) x y).toReal ^ 2 / (B * Δ)) :=
      hpole s t has hst htb x y
    _ ≤ A * Δ ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        (Real.exp (L ^ 2 / B) * Real.exp (-d ^ 2 / ((2 * B) * Δ))) :=
      mul_le_mul_of_nonneg_left hgaussian hpower
    _ = A * Real.exp (L ^ 2 / B) * Δ ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-d ^ 2 / ((2 * B) * Δ)) := by ring
    _ ≤ A * Real.exp (L ^ 2 / B) * Δ ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-d ^ 2 / ((2 * B) * Δ)) := by
      exact mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hEntropy hprefix)
        (Real.exp_pos _).le

end RicciFlow.Bamler.Entropy
