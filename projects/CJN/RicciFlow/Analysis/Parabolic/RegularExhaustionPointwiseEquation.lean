/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionSmoothLaplacian
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernel

/-!
# The pointwise heat equation for the actual exhaustion semigroup

Positive-time smooth representatives satisfy the ordinary pointwise time derivative
equation with the geometric Laplacian. The unbundled-time family is set to zero at
nonpositive times only to provide a total function; no initial-value assertion is made.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem regularExhaustionSmoothHeat_generator_laplacian
    (a : ℝ) (ha : 0 < a) (u : (regularExhaustionGenerator I g).domain) :
    ΔG g (regularExhaustionSmoothHeat I g a ha (u : L2)) =
      regularExhaustionSmoothHeat I g a ha (regularExhaustionGenerator I g u) := by
  obtain ⟨v, hv, hAv⟩ := (regularExhaustionGenerator I g).mem_graph_iff.mp
    (regularExhaustionHeat_generator_graph I g u a ha.le)
  apply regularExhaustionGenerator_smooth_laplacian I g v
  · rw [hv]
    exact (regularExhaustionSmoothHeat_ae I g a ha (u : L2)).symm
  · rw [hAv]
    exact (regularExhaustionSmoothHeat_ae I g a ha (regularExhaustionGenerator I g u)).symm

def regularExhaustionHeatFunction (t : ℝ) (F : L2) : C^∞⟮I, M; ℝ⟯ :=
  if ht : 0 < t then regularExhaustionSmoothHeat I g t ht F else 0

theorem regularExhaustionHeatFunction_pos (t : ℝ) (ht : 0 < t) (F : L2) :
    regularExhaustionHeatFunction I g t F = regularExhaustionSmoothHeat I g t ht F := by
  simp only [regularExhaustionHeatFunction, dite_eq_left ht]

theorem regularExhaustionHeatFunction_hasDerivAt
    (t : ℝ) (ht : 0 < t) (F : L2) (x : M) :
    HasDerivAt (fun s => regularExhaustionHeatFunction I g s F x)
      (ΔG g (regularExhaustionHeatFunction I g t F) x) t := by
  let S := regularExhaustionHeatSemigroup I g
  let a := t / 3
  have ha : 0 < a := div_pos ht (by norm_num)
  have hta : 0 < t - 2 * a := by dsimp [a]; linarith
  obtain ⟨u, hu, _⟩ := regularExhaustionHeat_generator_regularization I g a ha F
  have hd := (regularExhaustionHeat_generator_hasDerivWithinAt I g u (t - 2 * a)
    hta.le).hasDerivAt (Ici_mem_nhds hta)
  have hsub : HasDerivAt (fun s : ℝ => s - 2 * a) 1 t :=
    (hasDerivAt_id t).sub_const (2 * a)
  have hd' := hd.scomp t hsub
  simp only [one_smul] at hd'
  have hd'' := (regularExhaustionHeatPointEvaluation I g a ha x).hasFDerivAt.comp_hasDerivAt t hd'
  change HasDerivAt
    (fun s => regularExhaustionSmoothHeat I g a ha (S (s - 2 * a) (u : L2)) x)
    (regularExhaustionSmoothHeat I g a ha
      (S (t - 2 * a) (regularExhaustionGenerator I g u)) x) t at hd''
  have horbit : ∀ s, 0 < s - 2 * a →
      regularExhaustionHeatFunction I g s F =
        regularExhaustionSmoothHeat I g a ha (S (s - 2 * a) (u : L2)) := by
    intro s hs
    have hspos : 0 < s := by linarith
    rw [hu, regularExhaustionHeatFunction_pos I g s hspos]
    have hsem : S (s - 2 * a) (S a F) = S (s - a) F := by
      have heq := congrArg (fun T => T F) (S.apply_add (s - 2 * a) a hs.le ha.le)
      have he : s - 2 * a + a = s - a := by ring
      change S (s - 2 * a + a) F = S (s - 2 * a) (S a F) at heq
      rw [he] at heq
      exact heq.symm
    rw [hsem]
    have heq := regularExhaustionSmoothHeat_add I g a (s - a) ha (by linarith) F
    simpa only [add_sub_cancel] using heq
  have hevent : (fun s => regularExhaustionHeatFunction I g s F x) =ᶠ[𝓝 t]
      (fun s => regularExhaustionSmoothHeat I g a ha (S (s - 2 * a) (u : L2)) x) := by
    have hnear : ∀ᶠ s in 𝓝 t, 2 * a < s := lt_mem_nhds (by linarith)
    filter_upwards [hnear] with s hs
    exact congrArg (fun v : C^∞⟮I, M; ℝ⟯ => v x) (horbit s (by linarith))
  have hgraph := regularExhaustionHeat_generator_graph I g u (t - 2 * a) hta.le
  obtain ⟨v, hv, hAv⟩ := (regularExhaustionGenerator I g).mem_graph_iff.mp hgraph
  have hlap := regularExhaustionSmoothHeat_generator_laplacian I g a ha v
  rw [hv, hAv, ← horbit t hta] at hlap
  rw [hlap]
  exact hd''.congr_of_eventuallyEq hevent
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
