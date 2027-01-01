/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Cartesian

/-! Shape and integrated ambient curvature on an actual boundary slice of the marked shell. -/
noncomputable section
open MeasureTheory TopologicalSpace Set Manifold Metric
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Integral.Measure Metric.SplitCone
local notation "E" => Coordinates 4
local notation "S" => sphere (0 : E) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]

/-- The pullback metric, shape tensor and slice area in the actual Cartesian covering of
the spherical quotient in a four-dimensional boundary domain. -/
def HasControlledBoundarySlice [T2Space M] [SigmaCompactSpace M]
    (Q : RoundSphereQuotient E 3) (g : SmoothRiemannianMetric (𝓡 4) M)
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (r : positiveRadius) (C : ℝ≥0∞) :
    Prop :=
  let φ := e ∘ roundShellCover Q
  let K := coordinateCollar 4 (23/16) (25/16)
  ∃ (G : SmoothRiemannianMetric (𝓡 4) E) (V : Opens E), K ⊆ (V : Set E) ∧
    (∀ z ∈ V, ∀ v w : E, G.inner z v w =
      g.inner (φ z) (mfderiv (𝓡 4) (𝓡 4) φ z v) (mfderiv (𝓡 4) (𝓡 4) φ z w)) ∧
    (∀ z ∈ K, ∀ v w : E, G.inner z v v = 1 → G.inner z w w = 1 →
      inner ℝ z w = 0 → |levelSecondForm G gaussianPotential z v w| ≤ 104) ∧
    (∫⁻ u : S, 1 + ENNReal.ofReal (riemannCurvatureNorm g (φ (r.val • u.val)))
      ∂borelMetricVolume (sphereSliceMetric G r.val r.property)) ≤ C *
        (1 + ∫⁻ y in φ '' K, ENNReal.ofReal (riemannCurvatureNorm g y) ∂riemannianVolumeMeasure
          (𝓡 4) M g)

/-- A bounded quotient order fixes the constant before the manifold, the metric and its chart. -/
theorem exists_controlled_boundary_slice_of_marked_shell (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] (Q : RoundSphereQuotient.{0,0} E 3)
      (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (ε : ℝ),
      IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 ε e → ε ≤ 1 / 64 → Nat.card Q.Γ ≤ N →
      ∃ r : positiveRadius, r.val ∈ Ico (23 / 16 : ℝ) (25 / 16) ∧
        HasControlledBoundarySlice Q g e r C := by
  obtain ⟨C,hC,HC⟩ := exists_collar_slice_with_boundary_integral N hN
    (a := 23/16) (b := 25/16) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro M _ _ _ _ _ Q g p e ε H hε horder
  let := deckFintype Q
  let U := openCartesianAnnulus (1/2) 2
  let K := coordinateCollar 4 (23/16) (25/16)
  have hKU : K ⊆ (U : Set E) := by
    intro x hx
    change 23/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 25/16 at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨hφ,hf,h₀,h₁⟩ := H.collar_data (by norm_num)
  have hc : Nat.card Q.Γ = Fintype.card Q.ρ.range :=
    (round_action_card_range Q).trans Nat.card_eq_fintype_card
  obtain ⟨r,hr,G,V,hr',hV,hG,hII,hInt⟩ := HC Q.ρ.range (deckRange_free Q) (hc ▸ horder) g
    (e ∘ roundShellCover Q) U hKU hφ hf (fun x hx i j => (h₀ x hx i j).le.trans hε)
    (fun x hx i j k => (h₁ x (hKU hx) i j k).le.trans hε)
  exact ⟨⟨r,hr⟩,hr',G,V,hV,hG,hII,hInt⟩

end DifferentialGeometry.FourManifold
