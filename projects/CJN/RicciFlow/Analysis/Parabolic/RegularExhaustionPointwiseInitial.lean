/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionResolventEvaluation
import RicciFlow.Analysis.Elliptic.RegularExhaustionSmoothResolventPowers
import RicciFlow.Analysis.Parabolic.RegularExhaustionPointwiseEquation

/-!
# Pointwise initial convergence for compact smooth heat data

The actual heat operators commute with every unit-resolvent power. Bounded point
evaluation on a finite power range converts the strong L2 initial limit into
pointwise initial convergence for every compactly supported smooth function.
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

theorem regularExhaustionHeat_commutes_resolventPower (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (F : L2) :
    regularExhaustionHeatSemigroup I g t ((regularExhaustionResolvent I g 1 zero_lt_one ^ k) F) =
      (regularExhaustionResolvent I g 1 zero_lt_one ^ k)
        (regularExhaustionHeatSemigroup I g t F) := by
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  let S := regularExhaustionHeatSemigroup I g
  induction k with
  | zero => simp
  | succ k ih =>
    change S t ((R ^ (k + 1)) F) = (R ^ (k + 1)) (S t F)
    rw [pow_succ', mul_apply_eq_comp,
      regularExhaustionHeat_commutes_unitResolvent I g t ht, ih]
    rfl

theorem regularExhaustionHeat_smooth_pointwise_initial
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) (U : L2)
    (hU : (U : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] (φ : M → ℝ)) (x : M) :
    Tendsto (fun t => regularExhaustionHeatFunction I g t U x) (𝓝[>] 0) (𝓝 (φ x)) := by
  let S := regularExhaustionHeatSemigroup I g
  obtain ⟨k, B, hB⟩ := regularExhaustionResolventPower_pointEvaluation I g x
  obtain ⟨F, hF⟩ := regularExhaustionSmoothCompact_resolventPower I g k φ hc
  have hUF : U = (regularExhaustionResolvent I g 1 zero_lt_one ^ k) F := Lp.ext (hU.trans hF)
  have hlim : Tendsto (fun t => S t F) (𝓝[>] 0) (𝓝 F) := by
    have h := ((S.continuousOn_apply F) 0 (by simp)).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa only [S.apply_zero, ContinuousLinearMap.id_apply] using h
  have hb := B.continuous.tendsto F |>.comp hlim
  rw [hB F φ φ.contMDiff.continuous hF] at hb
  apply hb.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [regularExhaustionHeatFunction_pos I g t ht]
  apply hB (S t F) (regularExhaustionSmoothHeat I g t ht U)
    (regularExhaustionSmoothHeat I g t ht U).contMDiff.continuous
  have hae := regularExhaustionSmoothHeat_ae I g t ht U
  rw [hUF, regularExhaustionHeat_commutes_resolventPower I g k t ht.le F] at hae
  simpa only [hUF] using hae
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
