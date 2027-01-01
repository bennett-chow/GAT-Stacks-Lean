/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the initial current in the regular atlases.
-/
import CommonHeat
import GivenRicci
import GivenSource
import IncomingOnOpen

/-! # Heat and marked limits on the prescribed source -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V U : Type} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)

private local instance : MeasurableSpace V := borel V
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : BorelSpace U := ⟨rfl⟩
variable [T2Space V] [T2Space U] [SigmaCompactSpace V] [SigmaCompactSpace U]

open CategoryTheory AlgebraicGeometry DifferentialGeometry.Geometry.Curvature

variable [ConnectedSpace V] [ConnectedSpace U]
    {M M' : Scheme.{0}} {Y N W : Type} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace N] [T2Space N]

/-- Take the actual completion of the terminal regular open. Its fixed
marking also determines the heat rows for the supplied proper metrics. -/
theorem atlas_terminal_heat {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    (b : V ≃ₘ⟮II, II⟯ U) (a : U ≃ₜ V) (ha : ∀ x, b.symm x = a x)
    (g : ℝ → SmoothRiemannianMetric II U)
    {p : V → Y} {πC : Y → N} {q : W → N} {j : W → V}
    {lab : U → Y} (hl : ∀ x, p (a x) = lab x)
    (hc : nativeDiscPointConnectedMap πC)
    {π₀ : M ⟶ M'} {r : V → (Spec (CommRingCat.of ℂ) ⟶ M)}
    {O : TopologicalSpace.Opens V} [PreconnectedSpace O] {k : SmoothRiemannianMetric II O}
    (h : IncomingOnOpen hτ (fun s => Diffeomorph.pullbackMetricCross (g s) b) π₀ r p πC q j O k) :
    let I := RealTimeInterval.openInterval 0 T τ hτ
    let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace O := k.toPseudoMetricSpace
    let i := fun x : O => (x : UniformSpace.Completion O)
    let l := fun x : O => πC (p x.val)
    IsSolutionOn ({ base.metric := g } : SolutionOn (I := II) (M := U) I) ∧
      nativeDiscPointSource g T lab πC ∧ PrescribedHeat hτ g lab πC i l ∧
        ∃ ρ D, CommonHeat hτ g lab πC ρ D := by
  intro I _ _ i l
  obtain ⟨_, cx, nx, e, he, hu, hs, src, hQ, r₀, hr, smooth, dual, full, com,
    _, joint, var, _, sup, mx, slices⟩ := h
  have chosen : ChosenHeat hτ (fun s => Diffeomorph.pullbackMetricCross (g s) b)
      p πC q j i l :=
    ⟨cx, nx, e, he, hu, hs, src, hQ, r₀, hr, smooth, dual, full.1, com,
      fun y z => congrFun (congrFun joint.1 y) z, joint, var, sup, mx, slices⟩
  have src' := given_source b g (lab := lab) (fun x => (congrArg p (ha x)).trans (hl x)) hc src
  have heat := prescribed_atlas_heat b a ha g chosen
  rw [show p ∘ a = lab from funext hl] at heat
  exact ⟨given_ricci b g hs, src', heat, common_heat src' heat⟩

end MMPCheck
end
