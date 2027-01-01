/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionGeneratorSmoothing
import RicciFlow.Analysis.Elliptic.RegularExhaustionSmoothDomain

/-!
# The actual exhaustion heat operator has a unique smooth representative

At every positive time the canonical heat operator sends every actual L² class
to a unique global smooth function. The representative is linear in the initial
data and agrees almost everywhere with the same exhaustion semigroup.
-/
noncomputable section
open Manifold Set Filter MeasureTheory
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

theorem regularExhaustionHeat_unique_smooth (t : ℝ) (ht : 0 < t) (F : L2) :
    ∃! v : C^∞⟮I, M; ℝ⟯,
      (v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] regularExhaustionHeatSemigroup I g t F :=
  regularExhaustionGenerator_unique_smooth_representative I g _
    (fun k => regularExhaustionHeat_mem_all_resolvent_ranges I g k t ht F)

def regularExhaustionSmoothHeat (t : ℝ) (ht : 0 < t) (F : L2) : C^∞⟮I, M; ℝ⟯ :=
  (regularExhaustionHeat_unique_smooth I g t ht F).choose

theorem regularExhaustionSmoothHeat_ae (t : ℝ) (ht : 0 < t) (F : L2) :
    (regularExhaustionSmoothHeat I g t ht F : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      regularExhaustionHeatSemigroup I g t F :=
  (regularExhaustionHeat_unique_smooth I g t ht F).choose_spec.1

def regularExhaustionSmoothHeatLinear (t : ℝ) (ht : 0 < t) : L2 →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun := regularExhaustionSmoothHeat I g t ht
  map_add' F G := by
    let μ := riemannianVolumeMeasure I M g
    let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
    apply DFunLike.ext
    intro x
    have hae : (regularExhaustionSmoothHeat I g t ht (F + G) : M → ℝ) =ᵐ[μ]
        (regularExhaustionSmoothHeat I g t ht F + regularExhaustionSmoothHeat I g t ht G) := by
      have hh := regularExhaustionSmoothHeat_ae I g t ht (F + G)
      rw [map_add] at hh
      filter_upwards [hh, regularExhaustionSmoothHeat_ae I g t ht F,
        regularExhaustionSmoothHeat_ae I g t ht G,
        Lp.coeFn_add (regularExhaustionHeatSemigroup I g t F)
          (regularExhaustionHeatSemigroup I g t G)] with z hz hF hG hadd
      exact hz.trans (hadd.trans (congrArg₂ (· + ·) hF.symm hG.symm))
    exact congrFun (Measure.eq_of_ae_eq hae
      (regularExhaustionSmoothHeat I g t ht (F + G)).contMDiff.continuous
      (regularExhaustionSmoothHeat I g t ht F +
        regularExhaustionSmoothHeat I g t ht G).contMDiff.continuous) x
  map_smul' c F := by
    let μ := riemannianVolumeMeasure I M g
    let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
    apply DFunLike.ext
    intro x
    have hae : (regularExhaustionSmoothHeat I g t ht (c • F) : M → ℝ) =ᵐ[μ]
        (c • regularExhaustionSmoothHeat I g t ht F) := by
      have hh := regularExhaustionSmoothHeat_ae I g t ht (c • F)
      rw [map_smul] at hh
      filter_upwards [hh, regularExhaustionSmoothHeat_ae I g t ht F,
        Lp.coeFn_smul c (regularExhaustionHeatSemigroup I g t F)] with z hz hF hsmul
      exact hz.trans (hsmul.trans (congrArg (c • ·) hF.symm))
    exact congrFun (Measure.eq_of_ae_eq hae
      (regularExhaustionSmoothHeat I g t ht (c • F)).contMDiff.continuous
      (c • regularExhaustionSmoothHeat I g t ht F).contMDiff.continuous) x
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
