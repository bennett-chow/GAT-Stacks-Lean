/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.KltAtlas
import RicciFlow.Analysis.Elliptic.ResolutionRatio

/-! # Descending the volume ratio across the singular set -/

open Filter

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {V σ : Measure X} {θ : Measure Y} {ι : X → Y} {d N : ℕ} {f J : X → ℝ}
  {φ : Fin N → (Fin d → ℂ) → X} {a b : Fin N → Fin d → ℝ}

/-- Identify the resolution with the regular locus off the exceptional set.
Both global volume formulas extend by zero measure on the omitted set.
No measurable representative of the quotient downstairs is part of the data. -/
def HasKltVolume (ι : X → Y) (σ : Measure X) (θ : Measure Y) : Prop :=
  MeasurableEmbedding ι ∧ ∃ (d N : ℕ) (V : Measure X) (f J : X → ℝ)
    (φ : Fin N → (Fin d → ℂ) → X) (a b : Fin N → Fin d → ℝ),
    HasKltCharts V f J φ a b ∧ σ = V.withDensity (fun x => ENNReal.ofReal (f x)) ∧
    θ = (V.withDensity (fun x => ENNReal.ofReal (J x))).map ι

/-- The same exponent as in the chart calculation reaches the
compact space, with no loss in the pushforward. -/
theorem HasKltCharts.descend (atlas : HasKltCharts V f J φ a b) (emb : MeasurableEmbedding ι)
    (adapted : σ = V.withDensity (fun x => ENNReal.ofReal (f x)))
    (ambient : θ = (V.withDensity (fun x => ENNReal.ofReal (J x))).map ι)
    {p : ℝ} (hp : 1 < p) (ha : ∀ k i, -1 < p * a k i + (1 - p) * b k i) :
    ∃ r : Y → ℝ, Measurable r ∧ (∀ y, 0 ≤ r y) ∧ (∀ᵐ x ∂V, r (ι x) = f x / J x) ∧
      Integrable (fun y => r y ^ p) θ ∧
      σ.map ι = θ.withDensity (fun y => ENNReal.ofReal (r y)) := by
  obtain ⟨s, ms, ext⟩ := emb.exists_measurable_extend (atlas.adapted.div atlas.ambient)
    (fun _ => ⟨0⟩)
  let r := fun y => max (s y) 0
  have mr : Measurable r := ms.max measurable_const
  have pull : ∀ᵐ x ∂V, r (ι x) = f x / J x := by
    filter_upwards [atlas.positive] with x hx
    change max ((s ∘ ι) x) 0 = _
    rw [ext, Pi.div_apply, max_eq_left (div_pos hx.1 hx.2).le]
  rw [adapted, ambient]
  refine ⟨r, mr, fun _ => le_max_right _ _, pull, ?_,
    weighted_ratio_map emb.measurable atlas.ambient mr
      (atlas.positive.mono fun _ h => h.2) pull⟩
  rw [integrable_map_measure (mr.pow_const _).aestronglyMeasurable emb.measurable.aemeasurable]
  apply (atlas.moment hp ha).congr
  filter_upwards [(withDensity_absolutelyContinuous V
    (fun x => ENNReal.ofReal (J x))).ae_le pull] with x h
  simp only [Function.comp_apply, h]

/-- The geometric volume hypothesis supplies the analytic one in
the continuity theorem, including a power strictly above one. -/
theorem HasKltVolume.higher (data : HasKltVolume ι σ θ) :
    HasHigherDensity (σ.map ι) θ := by
  obtain ⟨emb, d, N, V, f, J, φ, a, b, atlas, ad, am⟩ := data
  obtain ⟨p, hp, exp⟩ := Real.exists_klt_exponent (fun z : Fin N × Fin d => b z.1 z.2)
    (a := fun z => a z.1 z.2) (fun z => atlas.discrepancy z.1 z.2)
  obtain ⟨r, mr, pos, _, int, eq⟩ := atlas.descend emb ad am hp (fun k i => exp (k, i))
  exact ⟨r, p, mr, pos, hp, int, eq⟩

end MeasureTheory
