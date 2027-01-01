/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CommonTangentEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedBasepointTangent

/-! # A physical Nash floor at every point of the marked seed time

The fixed-time change of basepoint costs the original distance multiplied by the
second length dilation. The rescaled cost tends to zero, so the very same measured
seed arises at the new pole. The first-scale physical approximation records that pole. -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped ENNReal NNReal Topology
universe u
namespace BryantBlueprint
variable {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (hP : P.flow.IsHConcentrated (bamlerHn 4)) {s : P.times} {q₀ : P.flow.Slice s}
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (h₀ : P.IsTangentFlowAtInfinity s q₀ Q₀)

include hc hP h₀ in
/-- At every other spatial point of the same slice, keep the physical poles approximating
that point, the first-scale entropy lower bounds, and the fixed entropy of every second
blowdown. The common number is realized by the *same* original measured seed. -/
theorem exists_seed_entropy_profile_at_every_point (q : P.flow.Slice s) :
    ∃ E₀ : EntropyFlatTangent S Q₀, Nonempty (FirstScaleNashProfile S P s q t p l E₀.entropy) ∧
      ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity s q Q →
        ∃ E : EntropyFlatTangent S Q, E.entropy = E₀.entropy := by
  obtain ⟨W,hprofile,hW⟩ := exists_firstScaleNashProfile_and_common_tangents S hc hP s q
  obtain ⟨E₀, hE₀⟩ := hW Q₀ ((P.isTangentFlowAtInfinity_iff_of_same_time s q₀ q Q₀).mp h₀)
  exact ⟨E₀, hE₀.symm ▸ hprofile, hE₀.symm ▸ hW⟩

include hc hP h₀ in
/-- A numerical identification of the entropy on the chosen seed gives the same
number at every spatial pole, both as a lower bound on its actual first-scale profiles
and as a realized constant on every second blowdown. -/
theorem physical_entropy_floor_at_every_point {W : ℝ}
    (hseed : ∀ E : EntropyFlatTangent S Q₀, E.entropy = W) (q : P.flow.Slice s) :
    Nonempty (FirstScaleNashProfile S P s q t p l W) ∧
      ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity s q Q →
        ∃ E : EntropyFlatTangent S Q, E.entropy = W := by
  obtain ⟨E,hprofile,hE⟩ := exists_seed_entropy_profile_at_every_point hc hP h₀ q
  simpa only [hseed E] using And.intro hprofile hE

end BryantBlueprint
