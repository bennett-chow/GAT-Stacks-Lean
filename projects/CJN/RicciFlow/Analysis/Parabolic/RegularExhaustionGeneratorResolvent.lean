/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionGenerator

/-!
# Resolvents and heat evolution on the actual generator domain

Every positive-parameter canonical resolvent inverts `1 - τ A` for the already
identified strong generator. Heat evolution preserves its graph and commutes
with its action, on every nonnegative time.
-/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open _root_.MeasureTheory
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- Every canonical resolvent value belongs to the generator graph with its expected value. -/
theorem regularExhaustionResolvent_mem_generator_graph
    (τ : ℝ) (hτ : 0 < τ) (F : L2) :
    (regularExhaustionResolvent I g τ hτ F,
      τ⁻¹ • (regularExhaustionResolvent I g τ hτ F - F)) ∈
      (regularExhaustionGenerator I g).graph := by
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  let T := regularExhaustionResolvent I g τ hτ
  apply (R.mem_oneSubInverse_graph (regularExhaustionResolvent_injective I g 1 zero_lt_one) _).mpr
  change R (T F - τ⁻¹ • (T F - F)) = T F
  rw [map_sub, map_smul, map_sub]
  apply smul_right_injective L2 hτ.ne'
  have h := congrArg (fun L => L F)
    (regularExhaustionResolvent_resolventIdentity I g 1 zero_lt_one τ hτ)
  change (1 : ℝ) • R F - τ • T F = (1 - τ) • R (T F) at h
  rw [one_smul] at h
  calc
    τ • (R (T F) - τ⁻¹ • (R (T F) - R F)) =
        R F - (1 - τ) • R (T F) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
      module
    _ = τ • T F := by rw [← h]; abel

/-- The canonical resolvent inverts `1 - τ A` on the full generator domain. -/
theorem regularExhaustionResolvent_oneSub_generator
    (τ : ℝ) (hτ : 0 < τ) (u : (regularExhaustionGenerator I g).domain) :
    regularExhaustionResolvent I g τ hτ ((u : L2) - τ • regularExhaustionGenerator I g u) = u := by
  obtain ⟨F, hF⟩ := u.property
  have hu : u = (⟨regularExhaustionResolvent I g 1 zero_lt_one F, ⟨F, rfl⟩⟩ :
      (regularExhaustionGenerator I g).domain) := Subtype.ext hF.symm
  rw [hu, regularExhaustionGenerator_apply]
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  let T := regularExhaustionResolvent I g τ hτ
  change T (R F - τ • (R F - F)) = R F
  rw [map_sub, map_smul, map_sub]
  have h := congrArg (fun L => L F)
    (regularExhaustionResolvent_resolventIdentity I g τ hτ 1 zero_lt_one)
  change τ • T F - (1 : ℝ) • R F = (τ - 1) • T (R F) at h
  rw [one_smul] at h
  calc
    T (R F) - τ • (T (R F) - T F) = τ • T F - (τ - 1) • T (R F) := by module
    _ = R F := by rw [← h]; abel

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- Heat evolution preserves the generator domain and commutes with the generator. -/
theorem regularExhaustionHeat_generator_graph
    (u : (regularExhaustionGenerator I g).domain) (s : ℝ) (hs : 0 ≤ s) :
    (regularExhaustionHeatSemigroup I g s (u : L2),
      regularExhaustionHeatSemigroup I g s (regularExhaustionGenerator I g u)) ∈
      (regularExhaustionGenerator I g).graph := by
  let S := regularExhaustionHeatSemigroup I g
  have hd := regularExhaustionHeat_generator_hasDerivWithinAt I g u 0 le_rfl
  rw [S.apply_zero] at hd
  have hd' := (S s).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  apply (regularExhaustionGenerator_graph_iff I g _ _).mpr
  apply hd'.congr_of_mem
  · intro t ht
    change S t (S s (u : L2)) = S s (S t (u : L2))
    calc
      _ = S (t + s) (u : L2) := congrArg (fun L => L (u : L2)) (S.apply_add t s ht hs).symm
      _ = S (s + t) (u : L2) := by rw [add_comm t s]
      _ = _ := congrArg (fun L => L (u : L2)) (S.apply_add s t hs ht)
  · exact (show (0 : ℝ) ≤ 0 from le_rfl)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
