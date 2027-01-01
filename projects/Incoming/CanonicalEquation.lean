/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the prescribed measure and the scalar equation.
-/
import ScalarDensity
import RegularMeasureSolution
import ClassCurvature
import MeasureCurvature
import TimeMeasure
import VolumeSpeed

/-! # The prescribed scalar equation in a fixed chart

Use the same chart density for the curvature of the background and the
logarithmic speed. The affine expression for the background and the
restriction of the initial tests leave the time-dependent potential unchanged.
-/

noncomputable section
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := V)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Recover the eight scalar hypotheses of the incoming application from
the regular measure equation, its density slope and the global initial tests. -/
theorem canonical_equation (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (h : SmoothRiemannianMetric II V) {R : V → ℝ}
    (hcont : Continuous R) (hpos : ∀ v, 0 < R v)
    {μ : Measure V} (hμ : μ = adaptedVolume h R)
    {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) {AV BV : DifferentialForm II V 2}
    (hχ : DensitySlope μ B (T⁻¹ • (BV - AV)))
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V} {u : V → ℝ}
    (sol : RegularMeasureSolution T AV BV μ φ g u) :
    (∀ v, ∀ a b : TangentSpace II v, (T⁻¹ • (BV - AV)) v ![a, b] =
      2 * modelDdc (Real.log ∘ adaptedDensity B h R v) (chartAt E v v) a b) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ x, |φ s x| ≤ L) ∧
    (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
      canonicalFundamentalForm (g s) =
        AV + s • (T⁻¹ • (BV - AV)) + manifoldDdc J (φ s) (φ s).contMDiff) ∧
    (∀ s ∈ Ioo 0 T, ∀ v, HasDerivAt (fun a => φ a v)
      (2 * Real.log ((((Module.finrank ℂ E).factorial : ℝ) *
        MixedTrace.chartGramDensity (g s) (chartAt E v) (complexRealBasis (E := E) B)
          (chartAt E v v)) / adaptedDensity B h R v (chartAt E v v))) s) ∧
    UpperSemicontinuous u ∧ (∃ L, ∀ v, |u v| ≤ L) ∧
    WeakInitialForms (fun s => canonicalFundamentalForm (g s)) AV u := by
  have hcsol := chart_solution_of_regular_current ((regular_measure_iff hτ).mp sol)
  obtain ⟨hφ, hslab, hg, hvol, hu, hbound, weak⟩ :=
    (given_solution_of_chart_current hτ hcsol).2
  rw [hμ] at hχ hvol
  refine ⟨?_, hφ, hslab, ?_, ?_, hu, hbound, weak⟩
  · intro v a b
    obtain ⟨P, hP, he, hχv⟩ := hχ v
    rw [hχv a b, measure_curvature B h hcont v P hP he a b]
  · intro s hs
    obtain ⟨hherm, hform⟩ := hg s hs
    refine ⟨hherm, hform.trans ?_⟩
    have eq : (1 - s / T) • AV + (s / T) • BV = AV + s • (T⁻¹ • (BV - AV)) := by
      rw [sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
      abel
    rw [eq]
  · intro s hs v
    exact volume_speed B h (g s) R v (hpos v)
      (scalar_speed_at h (g s) R hcont hpos (fun a y => φ a y) hs hφ (hvol s hs) v)

end MMPCheck
end
