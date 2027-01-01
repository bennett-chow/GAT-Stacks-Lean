/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of constant normalizations of the adapted volume.
-/
import CanonicalMeasure
import ScalarMeasure

/-! # A constant change of the adapted volume

Keeping the Cartier metric fixed, a factor `a > 0` in the chart density
multiplies the prescribed measure by `a`. Subtracting `2 log a` from the
speed then leaves the Monge–Ampère measure unchanged.
-/

noncomputable section
open Manifold ComplexManifold CategoryTheory AlgebraicGeometry MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace MMPCheck

variable {a : ℝ}

/-- The density factor cancels the change of measure. Finiteness of the
scalar suffices even if the speed is an arbitrary function. -/
theorem volume_constant_speed {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (u : A → ℝ) (ha : 0 < a) :
    (ENNReal.ofReal a • μ).withDensity
      (fun v => ENNReal.ofReal (Real.exp ((u v - 2 * Real.log a) / 2))) =
    μ.withDensity (fun v => ENNReal.ofReal (Real.exp (u v / 2))) := by
  rw [withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext v
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul ha.le,
    show (u v - 2 * Real.log a) / 2 = u v / 2 - Real.log a by ring,
    Real.exp_sub, Real.exp_log ha, mul_div_cancel₀ _ ha.ne']

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

variable {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {μ : Measure V}

/-- A change of scale preserves the same open set in the chart law. -/
theorem HasVolumeGerm.scale {v : V} {D : F → ℝ} (ha : 0 < a)
    (h : HasVolumeGerm μ E v D) :
    HasVolumeGerm (ENNReal.ofReal a • μ) E v (fun z => a * D z) := by
  obtain ⟨s, ho, hv, he⟩ := h
  refine ⟨s, ho, hv, ?_⟩
  let b := chartAt F v
  have hb : AEMeasurable b (μ.restrict b.source) :=
    b.continuousOn.aemeasurable b.open_source.measurableSet
  rw [Measure.restrict_smul, Measure.map_smul _ hb, Measure.restrict_smul, he,
    ← Measure.restrict_smul, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul ha.le, Pi.smul_def, smul_eq_mul]

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {r : V → (Sℂ ⟶ X)}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {ℓ : ℕ} {U : X → X.Opens} {d : X → X.functionField}
    {S : X → (Sℂ ⟶ X) → ℝ} {C : ℝ}

/-- Keep the same tuples, Cartier patches and local representatives. -/
theorem IsCanonicalVolume.scale (ha : 0 < a) (h : IsCanonicalVolume r Q E ℓ U d S C μ) :
    IsCanonicalVolume r Q E ℓ U d S (a * C) (ENNReal.ofReal a • μ) := by
  intro v
  obtain ⟨c, j, f, hj, hf, hg⟩ := h v
  refine ⟨c, j, f, hj, hf, ?_⟩
  have he : canonicalDensity c ℓ (S j) (a * C) f =
      fun z => a * canonicalDensity c ℓ (S j) C f z := by
    funext z
    exact mul_assoc a C _
  rw [he]
  exact hg.scale ha

/-- The local characterization is equivalent in both normalizations. -/
theorem canonical_volume_scale_iff (ha : 0 < a) :
    IsCanonicalVolume r Q E ℓ U d S (a * C) (ENNReal.ofReal a • μ) ↔
    IsCanonicalVolume r Q E ℓ U d S C μ := by
  refine ⟨fun h => ?_, fun h => h.scale ha⟩
  have hs := h.scale (inv_pos.mpr ha)
  rw [inv_mul_cancel_left₀ ha.ne', smul_smul, ← ENNReal.ofReal_mul (inv_pos.mpr ha).le,
    inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_smul] at hs
  exact hs

attribute [local instance] ComplexManifold.realIsManifold

/-- The same Kähler metric satisfies the scalar measure law after shifting
the speed and multiplying the adapted volume by the corresponding factor. -/
theorem kahler_volume_scale_iff [IsManifold 𝓘(ℂ, F) ∞ V] [FiniteDimensional ℂ F]
    [T2Space V] [SigmaCompactSpace V] (g : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (μ : Measure V) (u : V → ℝ) (ha : 0 < a) :
    kahlerVolume g = (ENNReal.ofReal a • μ).withDensity
      (fun v => ENNReal.ofReal (Real.exp ((u v - 2 * Real.log a) / 2))) ↔
    kahlerVolume g = μ.withDensity (fun v => ENNReal.ofReal (Real.exp (u v / 2))) := by
  rw [volume_constant_speed μ u ha]

end MMPCheck
end
