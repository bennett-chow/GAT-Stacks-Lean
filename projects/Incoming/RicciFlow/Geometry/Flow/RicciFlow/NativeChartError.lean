/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBandLaw

/-! # Gluing local squared errors on the actual background volume -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The weights may depend on the point. Only the weighted local
squared errors are required to be integrable. -/
def nativeChartErrorContract : Prop :=
  ∀ {G : Type*} [MeasurableSpace G] (ρ : Measure G) (f g : G → ℝ)
    (n : ℕ) (w u : Fin n → G → ℝ) (D : ℝ), Measurable f → Measurable g →
    (∀ᵐ x ∂ρ, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1 ∧ g x = ∑ i, w i x * u i x) →
    (∀ i, Integrable (fun x => w i x * (f x - u i x) ^ 2) ρ) →
    (∑ i, ∫ x, w i x * (f x - u i x) ^ 2 ∂ρ) ≤ D →
    Integrable (fun x => (f x - g x) ^ 2) ρ ∧ (∫ x, (f x - g x) ^ 2 ∂ρ) ≤ D

/-- Apply the finite weighted square inequality at each point before
integrating. The background measure need not be the terminal volume. -/
theorem native_chart_error : nativeChartErrorContract := by
  intro G _ ρ f g n w u D hf hg hav hi hD
  let E := fun i x => w i x * (f x - u i x) ^ 2
  have hle : (fun x => (f x - g x) ^ 2) ≤ᵐ[ρ] fun x => ∑ i, E i x := by
    filter_upwards [hav] with x hx
    obtain ⟨hw, hs, he⟩ := hx
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun i => w i x * (f x - u i x)) (f := fun i => w i x) (g := fun i => E i x)
      (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      (fun i _ => by apply le_of_eq; unfold E; ring)
    have heq : (∑ i, w i x * (f x - u i x)) = f x - g x := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, he]
    rw [heq, hs, one_mul] at h
    exact h
  have hint : Integrable (fun x => ∑ i, E i x) ρ :=
    integrable_finsetSum Finset.univ (f := E) (fun i _ => hi i)
  have hg' : Integrable (fun x => (f x - g x) ^ 2) ρ := by
    apply hint.mono' ((hf.sub hg).pow_const 2).aestronglyMeasurable
    filter_upwards [hle] with x hx
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x - g x))] using hx
  refine ⟨hg', (integral_mono_ae hg' hint hle).trans ?_⟩
  rw [integral_finsetSum Finset.univ (f := E) (fun i _ => hi i)]
  exact hD

end DifferentialGeometry.PDE.RicciFlow
end
