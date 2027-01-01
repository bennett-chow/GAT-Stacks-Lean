/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.CommonDensitySublevel
import RicciFlow.Bamler.Entropy.PointedPerelman

/-! # Common potential sublevels for actual heat kernels -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    IsFiniteMeasure (sliceVolume g t) :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (g t)

/-- Actual heat-kernel overlap yields common bounds for the original potentials
and positive Riemannian volume at the same strict earlier time. -/
theorem common_kernel_potential_sublevel
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b t T₀ T₁ U V c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t)
    (ht₀ : t < T₀) (h₀b : T₀ ≤ b) (ht₁ : t < T₁) (h₁b : T₁ ≤ b)
    (hU : 0 < U) (hV : 0 < V) (hc : 0 < c) (p q : M)
    (huU : ∀ x, K p T₀ x t ≤ U) (hvV : ∀ x, K q T₁ x t ≤ V)
    (hlower : c ≤ ∫ x, K p T₀ x t * K q T₁ x t ∂sliceVolume g t) :
    let n := Module.finrank ℝ E
    let C := max (Real.log (perelmanDensityPrefactor n (T₀ - t) / (c / 4)))
      (Real.log (perelmanDensityPrefactor n (T₁ - t) / (c / 4)))
    ∃ A : Set M, MeasurableSet A ∧
      (∀ x ∈ A, kernelPotential g K t T₀ p x ≤ C ∧ kernelPotential g K t T₁ q x ≤ C) ∧
      0 < c / (2 * U * V) ∧ c / (2 * U * V) ≤ (sliceVolume g t).real A := by
  intro n C
  have hu : Continuous (fun x => K p T₀ x t) :=
    (hK.smooth.contMDiff_spatial hat ht₀ h₀b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hv : Continuous (fun x => K q T₁ x t) :=
    (hK.smooth.contMDiff_spatial hat ht₁ h₁b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f (sliceVolume g t) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply common_potential_sublevel_volume (sliceVolume g t) hu.measurable hv.measurable
    (hi hu) (hi hv) (hK.mass t T₀ hat ht₀ h₀b p) (hK.mass t T₁ hat ht₁ h₁b q)
    hU hV hc (prefactor_pos n (sub_pos.mpr ht₀)) (prefactor_pos n (sub_pos.mpr ht₁))
    (fun x => (hK.positive t T₀ hat ht₀ h₀b p x).le)
    (fun x => (hK.positive t T₁ hat ht₁ h₁b q x).le) huU hvV _ _ hlower
  · intro x
    have hd := density_potential n (fun y => K p T₀ y t) (sub_pos.mpr ht₀)
      (hK.positive t T₀ hat ht₀ h₀b p)
    rw [perelmanPotential_eq_kernelPotential hK hat ht₀ h₀b p] at hd
    exact (congrFun hd x).symm
  · intro x
    have hd := density_potential n (fun y => K q T₁ y t) (sub_pos.mpr ht₁)
      (hK.positive t T₁ hat ht₁ h₁b q)
    rw [perelmanPotential_eq_kernelPotential hK hat ht₁ h₁b q] at hd
    exact (congrFun hd x).symm
private theorem prefactor_le_scaled_one (n : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) :
    perelmanDensityPrefactor n τ ≤ perelmanDensityPrefactor n 1 / σ ^ ((n : ℝ) / 2) := by
  have hp : 0 < (4 : ℝ) * Real.pi := by positivity
  calc
    perelmanDensityPrefactor n τ ≤ perelmanDensityPrefactor n σ :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hp hσ) (mul_le_mul_of_nonneg_left hστ hp.le)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
    _ = _ := by
      unfold perelmanDensityPrefactor
      change (4 * Real.pi * σ) ^ (-(n : ℝ) / 2) =
        (4 * Real.pi * 1) ^ (-(n : ℝ) / 2) / σ ^ ((n : ℝ) / 2)
      rw [Real.mul_rpow hp.le hσ.le, mul_one, neg_div,
        Real.rpow_neg hσ.le]
      simp only [div_eq_mul_inv]
/-- A common lower age scale cancels from the potential bound and appears with
the correct positive dimensional power in the volume lower bound. -/
theorem common_kernel_potential_sublevel_scaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b t T₀ T₁ U V c σ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t)
    (h₀b : T₀ ≤ b) (h₁b : T₁ ≤ b)
    (hσ : 0 < σ) (hgap₀ : σ ≤ T₀ - t) (hgap₁ : σ ≤ T₁ - t)
    (hU : 0 < U) (hV : 0 < V) (hc : 0 < c) (p q : M)
    (huU : ∀ x, K p T₀ x t ≤ U / σ ^ ((Module.finrank ℝ E : ℝ) / 2))
    (hvV : ∀ x, K q T₁ x t ≤ V / σ ^ ((Module.finrank ℝ E : ℝ) / 2))
    (hlower : c / σ ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
      ∫ x, K p T₀ x t * K q T₁ x t ∂sliceVolume g t) :
    let n := Module.finrank ℝ E
    let C := Real.log (perelmanDensityPrefactor n 1 / (c / 4))
    let d := σ ^ ((n : ℝ) / 2)
    ∃ A : Set M, MeasurableSet A ∧
      (∀ x ∈ A, kernelPotential g K t T₀ p x ≤ C ∧ kernelPotential g K t T₁ q x ≤ C) ∧
      0 < c * d / (2 * U * V) ∧ c * d / (2 * U * V) ≤ (sliceVolume g t).real A := by
  intro n C d
  have hd : 0 < d := Real.rpow_pos_of_pos hσ _
  have ht₀ : t < T₀ := sub_pos.mp (hσ.trans_le hgap₀)
  have ht₁ : t < T₁ := sub_pos.mp (hσ.trans_le hgap₁)
  obtain ⟨A, hA, hf, hvolpos, hvol⟩ := common_kernel_potential_sublevel hK hat ht₀ h₀b ht₁ h₁b
    (div_pos hU hd) (div_pos hV hd) (div_pos hc hd) p q huU hvV hlower
  have he : (c / d) / (2 * (U / d) * (V / d)) = c * d / (2 * U * V) := by
    field_simp [hd.ne', hU.ne', hV.ne']
  rw [he] at hvolpos hvol
  have hbound {τ : ℝ} (hτ : σ ≤ τ) :
      Real.log (perelmanDensityPrefactor n τ / (c / d / 4)) ≤ C := by
    have hp := prefactor_le_scaled_one n hσ hτ
    have hden : 0 < c / d / 4 := by positivity
    have hh := Real.log_le_log (div_pos (prefactor_pos n (hσ.trans_le hτ)) hden)
      (div_le_div_of_nonneg_right hp hden.le)
    have heq : (perelmanDensityPrefactor n 1 / d) / (c / d / 4) =
        perelmanDensityPrefactor n 1 / (c / 4) := by
      field_simp [hd.ne', hc.ne']
    change Real.log (perelmanDensityPrefactor n τ / (c / d / 4)) ≤ _ at hh
    rw [heq] at hh
    exact hh
  refine ⟨A, hA, ?_, hvolpos, hvol⟩
  intro x hx
  have hmax := max_le (hbound hgap₀) (hbound hgap₁)
  exact ⟨(hf x hx).1.trans hmax, (hf x hx).2.trans hmax⟩

end RicciFlow.Bamler.Entropy
