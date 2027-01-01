/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted extraction of Peng Lu's projective chart argument in
NativeDiscMarkingPointkltmetric from the #2176 handoff.
-/
import KltFrame

/-! # Smoothness of a Cartier weight in the preferred chart -/

open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open HomogeneousLocalization DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- On any Cartier patch through v, compose the smooth ambient weight
with the holomorphic projective ratios in the preferred coordinates. -/
theorem weight_chart_smooth {X : Scheme.{0}} {n : ℕ}
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (i : X ⟶ Proj (gradeℂ n)) (s : X ⟶ Sℂ) (U : X → X.Opens)
    (a : X → Fin (n + 1)) (S : X → (Sℂ ⟶ X) → ℝ) (r : V → (Sℂ ⟶ X))
    (hr : ∀ y, r y ≫ s = 𝟙 _) (hc : nativeDiscPointCompatible n i F r)
    (hw : KltWeights s i U a S) (j : X) (v : V)
    (hj : r v (IsLocalRing.closedPoint ℂ) ∈ U j) :
    ContDiffAt ℝ ∞ ((fun y => S j (r y)) ∘ (chartAt F v).symm) (chartAt F v v) := by
  classical
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (r y)
  have hs : nativeDiscPointSections F m ε := hc.1
  have hu : ∀ᶠ y in 𝓝 v, m y ∈ U j :=
    hs.1.1.continuousAt.eventually ((U j).isOpen.eventually_mem hj)
  let b : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hb : ∀ l, b l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let B := Proj.basicOpen (gradeℂ n) (b (a j))
  let q := fun l => Away.isLocalizationElem (hb (a j)) (hb l)
  let Z := fun y l => nativeDiscPatchEval (gradeℂ n) i m ε (b (a j)) (q l) y
  have hZ : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ Z v := by
    apply contMDiffAt_pi_space.mpr
    intro l
    apply hs.2 (i ⁻¹ᵁ B) v ((hw j).1 hj)
      (i.app B (Proj.awayToSection (gradeℂ n) (b (a j)) (q l)))
    exact Eventually.of_forall fun _ hy => dite_eq_left hy
  obtain ⟨g, hg⟩ := ((hw j).2 (r v) (hr v) hj).2
  let c := chartAt F v
  have hv := mem_chart_source F v
  have hcv := c.left_inv hv
  have h₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) v
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas h₁ (c.map_source hv)
  have h₃ : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ Z (c.symm (c v)) := by
    rw [hcv]
    exact hZ
  have h₄ : ContDiffAt ℝ ∞ (Z ∘ c.symm) (c v) :=
    (h₃.comp (c v) h₂).contDiffAt.restrict_scalars ℝ
  have h₅ : ContDiffAt ℝ ∞ g ((Z ∘ c.symm) (c v)) := by
    rw [Function.comp_apply, hcv]
    exact hg.self_of_nhds.1
  have h₆ : Tendsto c.symm (𝓝 (c v)) (𝓝 v) := by
    simpa only [hcv] using (c.continuousAt_symm (c.map_source hv)).tendsto
  apply (h₅.comp (c v) h₄).congr_of_eventuallyEq
  have h₇ : Tendsto (Z ∘ c.symm) (𝓝 (c v)) (𝓝 (Z v)) := hZ.continuousAt.tendsto.comp h₆
  filter_upwards [h₆.eventually hu, h₇.eventually hg] with y hy hy'
  exact (hy'.2 _ (hr _) hy rfl).symm

end MMPCheck
