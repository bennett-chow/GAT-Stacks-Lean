/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the potentials for two volume normalizations.
-/
import VolumeConstant
import GaugeSpeed

/-! # The potential after a constant change of the adapted volume

Multiplication of the measure by `a > 0` requires the time correction
`-2s log a`. Its spatial derivatives vanish. The initial current is
tested on the same family of fundamental forms in both normalizations.
-/

noncomputable section
open Set Manifold ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "II" => 𝓘(ℝ, F)

/-- Change only the spatially constant part of each potential. -/
def normalizedPotential (a : ℝ) (φ : ℝ → C^∞⟮II, V; ℝ⟯) : ℝ → C^∞⟮II, V; ℝ⟯ :=
  gaugePotential 0 ⟨fun _ => 2 * Real.log a, contMDiff_const⟩ φ

/-- The correction vanishes at time zero. -/
theorem normalizedPotential_apply (a : ℝ) (φ : ℝ → C^∞⟮II, V; ℝ⟯) (s : ℝ) (v : V) :
    normalizedPotential a φ s v = φ s v - 2 * s * Real.log a := by
  change φ s v - 0 - s * (2 * Real.log a) = _
  ring

/-- Joint smoothness gives the actual time derivative at each interior time. -/
theorem normalizedPotential_deriv (a : ℝ) (φ : ℝ → C^∞⟮II, V; ℝ⟯)
    {T s : ℝ} (hs : s ∈ Ioo 0 T)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ)) (v : V) :
    deriv (fun t => normalizedPotential a φ t v) s =
      deriv (fun t => φ t v) s - 2 * Real.log a :=
  gauge_deriv 0 ⟨fun _ => 2 * Real.log a, contMDiff_const⟩ φ hs hφ v

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]

/-- The spatial complex Hessian is unchanged on every slice. -/
theorem normalizedPotential_ddc (a : ℝ) (φ : ℝ → C^∞⟮II, V; ℝ⟯) (s : ℝ) :
    manifoldDdc J (normalizedPotential a φ s) (normalizedPotential a φ s).contMDiff =
      manifoldDdc J (φ s) (φ s).contMDiff := by
  let b : C^∞⟮II, V; ℝ⟯ := ⟨fun _ => 2 * Real.log a, contMDiff_const⟩
  let u := normalizedPotential a φ s
  have he : u + s • b = φ s := by
    change φ s - 0 - s • b + s • b = φ s
    rw [sub_zero, sub_add_cancel]
  have hf : manifoldDdc J (u + s • b) (u + s • b).contMDiff =
      manifoldDdc J u u.contMDiff + manifoldDdc J (s • b) (s • b).contMDiff :=
    manifoldDdc_add J u.contMDiff (s • b).contMDiff (u + s • b).contMDiff
  have hc : manifoldDdc J (s • b) (s • b).contMDiff = 0 :=
    manifoldDdc_const J (s * (2 * Real.log a)) (s • b).contMDiff
  rw [he, hc, add_zero] at hf
  exact hf.symm

variable [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The same metric family satisfies the scalar equation in either
normalization. All time regularity and bounds are on proper subintervals. -/
theorem normalized_potential {a : ℝ} (ha : 0 < a)
    (φ : ℝ → C^∞⟮II, V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II V)
    (μ : Measure V) {T : ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hslab : ∀ l r : ℝ, 0 < l → l ≤ r → r < T → ∃ K : ℝ, ∀ s ∈ Icc l r, ∀ v, |φ s v| ≤ K) :
    let Φ := normalizedPotential a φ
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
    (∀ l r : ℝ, 0 < l → l ≤ r → r < T → ∃ K : ℝ, ∀ s ∈ Icc l r, ∀ v, |Φ s v| ≤ K) ∧
    (∀ s : ℝ, manifoldDdc J (Φ s) (Φ s).contMDiff = manifoldDdc J (φ s) (φ s).contMDiff) ∧
    (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = (ENNReal.ofReal a • μ).withDensity
      (fun v => ENNReal.ofReal (Real.exp (deriv (fun t => Φ t v) s / 2))) ↔
      kahlerVolume (g s) = μ.withDensity
        (fun v => ENNReal.ofReal (Real.exp (deriv (fun t => φ t v) s / 2)))) := by
  let b : C^∞⟮II, V; ℝ⟯ := ⟨fun _ => 2 * Real.log a, contMDiff_const⟩
  refine ⟨gauge_smooth 0 b φ hφ, gauge_slab 0 b φ ?_ ?_ hslab, normalizedPotential_ddc a φ, ?_⟩
  · exact ⟨|0|, fun _ => le_rfl⟩
  · exact ⟨|2 * Real.log a|, fun _ => le_rfl⟩
  intro s hs
  simp only [normalizedPotential_deriv a φ hs hφ]
  exact kahler_volume_scale_iff (g s) μ (fun v => deriv (fun t => φ t v) s) ha

end MMPCheck
end
