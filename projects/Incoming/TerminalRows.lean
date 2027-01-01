/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the incoming heat rows.
-/
import PrescribedHeat

/-! # The proper-time terminal trace determines each probability row -/

noncomputable section

open Metric GromovHausdorff
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction

open private trace_probability from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue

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

/-- Only proper times enter the trace condition. It uses the prescribed
metrics and the contraction on the regular source. -/
def TerminalRows {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric II Z)
    (P : Z → N) (ρ : ℝ → N → Measure Z) : Prop :=
  let I := RealTimeInterval.openInterval 0 T τ hτ
  let A : SolutionOn (I := II) (M := Z) I := { base := { metric := g } }
  (∃ Q, nativeDiscHeatEvolution A T Q) ∧
    (∀ s ∈ Ioo 0 T, ∀ y, IsProbabilityMeasure (ρ s y)) ∧
    (∀ s ∈ Ioo 0 T, ∀ f : Z →ᵇ ℝ, Continuous (fun y => ∫ x, f x ∂ρ s y)) ∧
    (∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T, ∀ f : Z →ᵇ ℝ,
      TendstoUniformly (fun t y => Q s t f y)
        (fun y => ∫ x, f x ∂ρ s (P y)) (𝓝[<] T))

/-- Compare the terminal limits of each bounded continuous test first on
the dense marked image and then at every target point. -/
theorem terminal_rows_unique {T τ : ℝ} {hτ : τ ∈ Ioo 0 T}
    {g : ℝ → SmoothRiemannianMetric II Z} {P : Z → N} (hd : DenseRange P)
    {ρ σ : ℝ → N → Measure Z} (hr : TerminalRows hτ g P ρ) (hs : TerminalRows hτ g P σ)
    (s : ℝ) (ht : s ∈ Ioo 0 T) : ρ s = σ s := by
  obtain ⟨⟨Q, hQ⟩, hp, hc, hl⟩ := hr
  obtain ⟨_, hp', hc', hl'⟩ := hs
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
  funext y
  have := hp s ht y
  have := hp' s ht y
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact congrFun (hd.equalizer (hc s ht f) (hc' s ht f) (funext fun z =>
    tendsto_nhds_unique ((hl Q hQ s ht f).tendsto_at z) ((hl' Q hQ s ht f).tendsto_at z))) y

/-- The probability measures given by any proper heat kernel have this
same trace. The auxiliary testing set need not be chosen in advance. -/
theorem rows_of_kernel {T τ : ℝ} {hτ : τ ∈ Ioo 0 T}
    (g : ℝ → SmoothRiemannianMetric II Z) (P : Z → N)
    {q : W → N} {j : W → Z} (k : ∀ s, N → Lp ℝ 2 (vol (g s))) :
    let I := RealTimeInterval.openInterval 0 T τ hτ
    let A : SolutionOn (I := II) (M := Z) I := { base := { metric := g } }
    (∃ Q, nativeDiscHeatEvolution A T Q) → ProperHeatRows A T q j P k →
      TerminalRows hτ g P (fun s y => nativeRowMeasure (vol (g s)) (k s y)) := by
  intro I A he hk
  obtain ⟨Q, hQ⟩ := he
  have ht := fun s hs => (hk.2.2 Q hQ s hs).1.1.1
  refine ⟨⟨Q, hQ⟩, ?_, ?_, ?_⟩
  · intro s hs y
    exact trace_probability _ _ ((ht s hs).1 y).1 ((ht s hs).1 y).2
  · intro s hs f
    exact ((ht s hs).2 f).1
  intro R hR s hs
  exact (hk.2.2 R hR s hs).1.1.2

end MMPCheck
end
