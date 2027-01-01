/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.DirichletResolventEvolution
import RicciFlow.Analysis.FunctionalAnalysis.StrongOperatorIntegration
import RicciFlow.Analysis.Parabolic.RegularExhaustionHeatSemigroup

/-!
# Resolvent evolution under regular domain exhaustion

The actual zero-extension maps transport the compact Dirichlet integral equation.
Uniform contraction bounds and strong convergence then give the integral equation
for the canonical ambient resolvent and heat semigroup.
-/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open _root_.MeasureTheory
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
variable (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- Every zero-extended domain heat orbit is continuous on nonnegative times. -/
theorem sublevelAmbientHeat_continuousOn (F : L2) :
    ContinuousOn (fun t => sublevelAmbientHeat I f a hf hreg g hD t F) (Ici 0) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let S := dirichletHeatSemigroup (sublevelMetric I g f a hf hreg)
  exact E.continuous.comp_continuousOn (S.continuousOn_apply (E.toContinuousLinearMap.adjoint F))

/-- The zero-extended Dirichlet integral equation retains the domain projection at zero. -/
theorem sublevelAmbientHeat_resolvent_integral (F : L2) (t : ℝ) (ht : 0 ≤ t) :
    sublevelAmbientHeat I f a hf hreg g hD t
        (sublevelAmbientResolvent I f a hf hreg g hD 1 zero_lt_one F) -
      sublevelAmbientResolvent I f a hf hreg g hD 1 zero_lt_one F =
      ∫ s in (0 : ℝ)..t, sublevelAmbientHeat I f a hf hreg g hD s
        (sublevelAmbientResolvent I f a hf hreg g hD 1 zero_lt_one F -
          sublevelAmbientHeat I f a hf hreg g hD 0 F) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let S := dirichletHeatSemigroup (sublevelMetric I g f a hf hreg)
  let R := weightedResolventDirichletL2 (sublevelMetric I g f a hf hreg) 1 zero_lt_one
  let V := E.toContinuousLinearMap.adjoint F
  have hAE (x) : E.toContinuousLinearMap.adjoint (E x) = x :=
    congrArg (fun L => L x) E.adjoint_comp_self
  have hzero : E (S 0 V) = E V := congrArg E (congrArg (fun T => T V) S.apply_zero)
  have h := congrArg E (dirichletHeat_resolvent_integral
    (sublevelMetric I g f a hf hreg) V t ht)
  change E (S t (R V) - R V) = E (∫ s in (0 : ℝ)..t, S s (R V - V)) at h
  rw [map_sub, ← E.intervalIntegral_comp_comm] at h
  change E (S t (E.toContinuousLinearMap.adjoint (E (R V)))) - E (R V) =
    ∫ s in (0 : ℝ)..t, E (S s (E.toContinuousLinearMap.adjoint (E (R V) - E (S 0 V))))
  rw [hAE, hzero]
  have hsub : E (R V) - E V = E (R V - V) := (map_sub E (R V) V).symm
  simp_rw [hsub, hAE]
  exact h

omit f a hf hreg hD in
/-- The canonical ambient heat semigroup satisfies the resolvent integral equation. -/
theorem regularExhaustionHeat_resolvent_integral
    (F : L2) (t : ℝ) (ht : 0 ≤ t) :
    regularExhaustionHeatSemigroup I g t (regularExhaustionResolvent I g 1 zero_lt_one F) -
      regularExhaustionResolvent I g 1 zero_lt_one F =
      ∫ s in (0 : ℝ)..t, regularExhaustionHeatSemigroup I g s
        (regularExhaustionResolvent I g 1 zero_lt_one F - F) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  let H := fun n => sublevelAmbientHeat I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n)
  let R := fun n => sublevelAmbientResolvent I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n) 1 zero_lt_one
  let S := regularExhaustionHeatSemigroup I g
  let r := regularExhaustionResolvent I g 1 zero_lt_one
  have hR : Filter.Tendsto (fun n => R n F) Filter.atTop (𝓝 (r F)) :=
    tendsto_regularExhaustionResolvent I g D 1 zero_lt_one F
  have hH (s : ℝ) (hs : 0 ≤ s) (V : L2) :
      Filter.Tendsto (fun n => H n s V) Filter.atTop (𝓝 (S s V)) :=
    tendsto_regularExhaustionHeatSemigroup I g D s hs V
  have hbound (n : ℕ) (s : ℝ) : ‖H n s‖ ≤ 1 :=
    sublevelAmbientHeat_norm_le I (D.function n) (D.level n) (D.smooth n) (D.regular n)
      g (D.compact n) s
  have hv : Filter.Tendsto (fun n => R n F - H n 0 F) Filter.atTop (𝓝 (r F - F)) := by
    have h0 := hH 0 le_rfl F
    rw [S.apply_zero] at h0
    exact hR.sub h0
  have hleft := (ContinuousLinearMap.tendsto_apply_of_uniform_bound (fun n => H n t)
    (S t) 1 (fun n => hbound n t) (hH t ht) hR).sub hR
  have hright := ContinuousLinearMap.tendsto_intervalIntegral_apply_of_uniform_bound
    H (fun s => S s) 0 t 1 (fun n s _ => hbound n s)
    (fun n V => (sublevelAmbientHeat_continuousOn I
      (D.function n) (D.level n) (D.smooth n) (D.regular n) g (D.compact n) V).mono
        (by intro s hs; rw [uIcc_of_le ht] at hs; exact hs.1))
    (fun s hs => hH s (by rw [uIcc_of_le ht] at hs; exact hs.1)) hv
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Filter.Eventually.of_forall (fun n =>
    (sublevelAmbientHeat_resolvent_integral I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) F t ht).symm)
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
