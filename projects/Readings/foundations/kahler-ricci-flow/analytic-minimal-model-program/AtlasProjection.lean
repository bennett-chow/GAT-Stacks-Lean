/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.JacobianReverse
import RicciFlow.Analysis.Elliptic.DensityProjection

/-! # Projecting the two volumes from a common atlas

Only the reference volume needs a mass bound in the projection
argument. The reversed argument uses the mass of the adapted volume.
Both follow from the local normal crossing calculations.
-/

open Filter

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {d N : ℕ} {V : Measure X} {f J : X → ℝ} {q : X → Y}
  {φ : Fin N → (Fin d → ℂ) → X} {a b : Fin N → Fin d → ℝ}

/-- Pass a mixed power through a measurable map, without choosing
representatives on fibers. The exponent is unchanged. -/
theorem HasKltCharts.project (atlas : HasKltCharts V f J φ a b)
    (mq : Measurable q) (mass : Integrable J V) {p : ℝ} (hp : 1 < p)
    (mix : ∀ k i, -1 < p * a k i + (1 - p) * b k i) :
    let σ := (V.withDensity (fun x => ENNReal.ofReal (f x))).map q
    let θ := (V.withDensity (fun x => ENNReal.ofReal (J x))).map q
    ∃ r : Y → ℝ, Measurable r ∧ (∀ y, 0 ≤ r y) ∧
      σ = θ.withDensity (fun y => ENNReal.ofReal (r y)) ∧
      Integrable (fun y => r y ^ p) θ := by
  let W := V.withDensity (fun x => ENNReal.ofReal (J x))
  have : IsFiniteMeasure W := isFiniteMeasure_withDensity_ofReal mass.hasFiniteIntegral
  have pos : ∀ᵐ x ∂W, 0 ≤ f x / J x := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact atlas.positive.mono fun _ h => (div_pos h.1 h.2).le
  have eq : V.withDensity (fun x => ENNReal.ofReal (f x)) =
      W.withDensity (fun x => ENNReal.ofReal (f x / J x)) := by
    simpa only [W, Measure.map_id, Pi.div_apply] using weighted_ratio_map (f := f)
      measurable_id atlas.ambient (atlas.adapted.div atlas.ambient)
      (atlas.positive.mono fun _ h => h.2) (Eventually.of_forall fun _ => rfl)
  obtain ⟨r, mr, hr, same, int, _⟩ := project_density mq
    (atlas.adapted.div atlas.ambient) pos hp.le (atlas.moment hp mix)
  dsimp only
  rw [eq]
  exact ⟨r, mr, hr, same, int⟩

private theorem project_power (atlas : HasKltCharts V f J φ a b)
    (mq : Measurable q) (mass : Integrable J V) :
    HasHigherDensity ((V.withDensity (fun x => ENNReal.ofReal (f x))).map q)
      ((V.withDensity (fun x => ENNReal.ofReal (J x))).map q) := by
  obtain ⟨p, hp, mix⟩ := Real.exists_klt_exponent (fun z : Fin N × Fin d => b z.1 z.2)
    (a := fun z => a z.1 z.2) (fun z => atlas.discrepancy z.1 z.2)
  obtain ⟨r, mr, hr, eq, int⟩ := atlas.project mq mass hp (fun k i => mix (k, i))
  exact ⟨r, p, mr, hr, hp, int, eq⟩

/-- Both projected volumes are finite, and each has a density in a
power greater than one with respect to the other. The exponents may differ. -/
theorem HasKltCharts.project_both (atlas : HasKltCharts V f J φ a b)
    (mq : Measurable q) (hb : ∀ k i, -1 < b k i) :
    let σ := (V.withDensity (fun x => ENNReal.ofReal (f x))).map q
    let θ := (V.withDensity (fun x => ENNReal.ofReal (J x))).map q
    IsFiniteMeasure σ ∧ IsFiniteMeasure θ ∧ HasHigherDensity σ θ ∧ HasHigherDensity θ σ := by
  have rev := atlas.swap hb
  have := isFiniteMeasure_withDensity_ofReal atlas.integrable.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal rev.integrable.hasFiniteIntegral
  exact ⟨inferInstance, inferInstance, project_power atlas mq rev.integrable,
    project_power rev mq atlas.integrable⟩

end MeasureTheory
