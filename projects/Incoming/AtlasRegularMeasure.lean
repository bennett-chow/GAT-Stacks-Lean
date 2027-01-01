/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the initial current in the regular atlases.
-/
import AtlasInitialCurrent
import RegularMeasureSolution

/-! # The complete regular scalar solution in a second atlas -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

private local instance : MeasurableSpace V := borel V
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : BorelSpace U := ⟨rfl⟩
variable [T2Space V] [T2Space U] [SigmaCompactSpace V] [SigmaCompactSpace U]

/-- Pull back the metric and potential together. The measure equation
uses the inverse map on measures and the initial condition retains all
compactly supported smooth tests on the regular manifold. -/
theorem atlas_regular_measure (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    {A B : Form E U 2} {C D : Form E V 2}
    (ha : C = pullback b b.contMDiff A) (hd : D = pullback b b.contMDiff B)
    {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U}
    {u : U → ℝ} {ν : Measure U}
    (sol : RegularMeasureSolution T A B ν φ g u) :
    let f := fun s => (⟨φ s ∘ b, (φ s).contMDiff.comp b.contMDiff⟩ : C^∞⟮II, V; ℝ⟯)
    RegularMeasureSolution T C D (ν.map b.symm) f
      (fun s => Diffeomorph.pullbackMetricCross (g s) b) (u ∘ b) := by
  intro f
  have hT := hτ.1.trans hτ.2
  have hs := (given_solution_of_chart_current hτ
    (chart_solution_of_regular_current ((regular_measure_iff hτ).mp sol))).2
  obtain ⟨hφ, hl, hg, hμ, hu, hk, _⟩ := atlas_segment b hb hT ha hd hs
  obtain ⟨_, _, hform, _, hu', hk', m, e, hm, hw⟩ := sol
  refine ⟨hφ, hl, hg, hμ, hu, hk, m, e, hm, atlas_initial_current b hb (g τ) hu' hk'
    e hm ha ?_ hw⟩
  filter_upwards [Ioo_mem_nhdsGT hT] with s h
  let G := Diffeomorph.pullbackMetricCross (g s) b
  have hJ := fun x => canonicalRealTangentJ_mfderiv (hb.mdifferentiable (by simp) x)
  change canonicalFundamentalForm G = SchwarzPotential.pullbackForm (g s) b hb
  apply ContMDiffSection.ext
  intro x
  ext w
  have hw' : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  rw [hw', SchwarzPotential.pullbackForm_apply, canonicalFundamentalForm_apply G (hg s h).1,
    canonicalFundamentalForm_apply (g s) (hform s h).1, Diffeomorph.pullbackMetricCross_inner, hJ]

end MMPCheck
end
