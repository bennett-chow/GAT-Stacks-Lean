/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionGeneratorSmoothing
import RicciFlow.Analysis.FunctionalAnalysis.OneSubInverseDomainPowers
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Positive-time smoothness of actual L2 heat orbits

Every orbit of the canonical exhaustion semigroup is smooth as an L2-valued function
on positive time. Iteration of the actual generator on resolvent power ranges supplies
all time derivatives.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

private theorem smoothDomain_time_contDiff (k : ℕ) (u : L2)
    (hu : ∀ j : ℕ, u ∈ (regularExhaustionResolvent I g 1 zero_lt_one ^ j).range) :
    ContDiffOn ℝ k (fun t => regularExhaustionHeatSemigroup I g t u) (Ioi 0) := by
  let S := regularExhaustionHeatSemigroup I g
  induction k generalizing u with
  | zero => exact contDiffOn_zero.mpr ((S.continuousOn_apply u).mono Ioi_subset_Ici_self)
  | succ k ih =>
    let R := regularExhaustionResolvent I g 1 zero_lt_one
    have hud : u ∈ (regularExhaustionGenerator I g).domain := by
      change u ∈ R.range
      simpa only [pow_one] using hu 1
    let uD : (regularExhaustionGenerator I g).domain := ⟨u, hud⟩
    have hAu : ∀ j : ℕ, regularExhaustionGenerator I g uD ∈ (R ^ j).range :=
      ContinuousLinearMap.oneSubInverse_mem_all_power_ranges R
        (regularExhaustionResolvent_injective I g 1 zero_lt_one) uD hu
    have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => S s u)
        (S t (regularExhaustionGenerator I g uD)) t :=
      (regularExhaustionHeat_generator_hasDerivWithinAt I g uD t ht.le).hasDerivAt
        (Ici_mem_nhds ht)
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · exact (ih (regularExhaustionGenerator I g uD) hAu).congr fun t ht => (hd t ht).deriv

theorem regularExhaustionHeat_time_smooth (F : L2) :
    ContDiffOn ℝ ∞ (fun t => regularExhaustionHeatSemigroup I g t F) (Ioi 0) := by
  let S := regularExhaustionHeatSemigroup I g
  intro t ht
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hreg : ContDiffOn ℝ ∞ (fun s => S s (S a F)) (Ioi 0) := by
    apply contDiffOn_infty.mpr
    intro k
    exact smoothDomain_time_contDiff I g k (S a F)
      (fun j => regularExhaustionHeat_mem_all_resolvent_ranges I g j a ha F)
  have hsub : ContDiffAt ℝ ∞ (fun s : ℝ => s - a) t := contDiffAt_id.sub contDiffAt_const
  have hlocal := (hreg.contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hat))).comp t hsub
  have heq : (fun s => S s F) =ᶠ[𝓝 t] (fun s => S (s - a) (S a F)) := by
    filter_upwards [show ∀ᶠ s in 𝓝 t, a < s from lt_mem_nhds hat] with s hs
    have h := congrArg (fun T => T F) (S.apply_add (s - a) a (sub_pos.mpr hs).le ha.le)
    change S (s - a + a) F = S (s - a) (S a F) at h
    simpa only [sub_add_cancel] using h
  exact (hlocal.congr_of_eventuallyEq heq).contDiffWithinAt
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
