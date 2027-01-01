/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the incoming heat rows.
-/
import SourceDense
import RowDistance

/-! # One system of rows and one labelled distance for all terminal opens -/

noncomputable section

open Metric GromovHausdorff
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]
    [ChartedSpace F V] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ Z]
    [T2Space V] [T2Space Z] [SigmaCompactSpace V] [SigmaCompactSpace Z]
    [ConnectedSpace V] [ConnectedSpace Z]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, F)

local notation "vol" => riemannianVolumeMeasure II Z

variable {Y N W : Type} [TopologicalSpace Y] [TopologicalSpace N]

/-- A common heat formula on the target labels. Proper kernel witnesses
and probability row witnesses are quantified separately. Both give
the indicated probability measures on the regular locus. -/
def CommonHeat {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric II Z)
    (p : Z → Y) (πC : Y → N) (ρ : ℝ → N → Measure Z) (D : N → N → ℝ) : Prop :=
  let I := RealTimeInterval.openInterval 0 T τ hτ
  let A : SolutionOn (I := II) (M := Z) I := { base := { metric := g } }
  RowDistance hτ g (πC ∘ p) ρ D ∧
  (∀ σ, TerminalRows hτ g (πC ∘ p) σ → ∀ s ∈ Ioo 0 T, ρ s = σ s) ∧
  (∀ {W : Type} (q : W → N) (j : W → Z) (k : ∀ s, N → Lp ℝ 2 (vol (g s))),
    ProperHeatRows A T q j (πC ∘ p) k →
      ∀ s ∈ Ioo 0 T, ∀ y, ρ s y = nativeRowMeasure (vol (g s)) (k s y)) ∧
  (∀ {S X : Type} [MetricSpace X] (i : S → X) (l : S → N),
    PrescribedHeat hτ g p πC i l → MarkedTarget T g p πC i l D)

/-- Choose the rows once. Any second completion satisfying the prescribed
heat conclusion realizes the same distance and retains its marked bounds. -/
theorem common_heat {T τ : ℝ} {hτ : τ ∈ Ioo 0 T} {g : ℝ → SmoothRiemannianMetric II Z}
    {p : Z → Y} {πC : Y → N} {S X : Type} [MetricSpace X] {i : S → X} {l : S → N}
    (hsrc : nativeDiscPointSource g T p πC) (h : PrescribedHeat hτ g p πC i l) :
    ∃ ρ D, CommonHeat hτ g p πC ρ D := by
  have hd := source_dense (lt_trans hτ.1 hτ.2) hsrc
  obtain ⟨ρ, D, hr, _⟩ := split_prescribed_heat h
  refine ⟨ρ, D, hr, fun _ hσ => terminal_rows_unique hd hr.1 hσ, ?_, ?_⟩
  · intro W q j k hk s hs y
    have hl := rows_of_kernel (hτ := hτ) g (πC ∘ p) k hr.1.1 hk
    exact congrFun (terminal_rows_unique hd hr.1 hl s hs) y
  intro S' X' _ i' l' h'
  obtain ⟨σ, D', hs, hm⟩ := split_prescribed_heat h'
  rwa [row_distance_unique hd hr hs]

end MMPCheck
end
