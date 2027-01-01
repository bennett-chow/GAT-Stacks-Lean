/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldEntropyWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldEntropyGap

/-! # Strict separation from cylindrical entropy on a physical singular window -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold Bamler Real
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow.Entropy
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- At a pole of nontrivial effective isotropy, a fixed true spatial ball violates
the lower cylindrical entropy test for every sufficiently short positive waiting time.
The same ball and constants work for every terminal time. -/
theorem CylindricalModel.exists_singular_entropy_test (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    {μ : Measure X} (hμ : g.HasVolume μ) (p : X) (hp : ¬ A.Regular p)
    {V : ℝ} (hV : 0 ≤ V) :
    ∃ R > 0, ∃ c > 0, ∃ δ > 0, ∀ (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)),
      (t : ℝ) - s < δ →
      let τ := (t : ℝ) - s
      let ν := (backwardProbabilityIn e t p s : Measure X)
      let m := ν.real (ball p R)
      let h (y : X) := (dist y p)^2 / (4*τ)
      0 < m ∧ perelmanDensityPrefactor 4 τ * (∫ y in ball p R, exp (-h y) ∂μ) ≤ c ∧
        (∫ y in ball p R, h y ∂ν) / m + log (c/m) + sqrt ((1-m)/m*V) <
          2 + (log 2 + log π / 2 - 3 / 2) := by
  let Γ := (A.chart p).group
  let : Finite Γ := (A.chart p).finite
  have hm : 2 ≤ Nat.card Γ := by
    have hn : ¬ Nat.card Γ ≤ 1 := fun h => hp (Finite.card_le_one_iff_subsingleton.mp h)
    omega
  obtain ⟨k,hk,c,hc,hgap⟩ := exists_strict_orbifold_window_constants (Nat.card Γ) hm
  have hc₀ : 0 < c := (div_nonneg zero_le_one (Nat.cast_nonneg _)).trans_lt hc
  obtain ⟨R,hR,B,C,hwin⟩ := H.exists_entropy_window he p hμ hk hc
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_localized_entropy_lt hc₀ hgap B C V hV)
  refine ⟨R,hR,c,hc₀,δ,hδ,?_⟩
  intro t s hτ
  let ν := (backwardProbabilityIn e t p s : Measure X)
  let m := ν.real (ball p R)
  obtain ⟨hprob,hM,hZ⟩ := hwin t s
  have hm₁ : m ≤ 1 := by
    simp [m, ν]
  obtain ⟨hm₀, htest⟩ := hsmall ⟨sub_pos.mpr s.2, hτ⟩ m hprob hm₁
  exact ⟨hm₀,hZ,(add_le_add (add_le_add
    (div_le_div_of_nonneg_right hM hm₀.le) le_rfl) le_rfl).trans_lt htest⟩

end BryantOrbifold
