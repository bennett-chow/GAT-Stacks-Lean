/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the smooth representative of the canonical class.
-/
import ClassWeight

/-! # One fixed Cartier patch suffices to check the slope

The given metric determines both the adapted measure and the curvature
comparison. Smooth local logarithms of its chart densities are proved to
exist here, without any input on the smoothness of the reference ratio.
-/

noncomputable section
open Manifold ComplexManifold CategoryTheory AlgebraicGeometry MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open ComplexManifold.PotentialCurrent
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {κ : Type*}
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Compare with one local squared frame norm at each point. The
choice of patch precedes both tangent vectors. -/
def FrameSlope (r : V → (Sℂ ⟶ X)) (U : κ → X.Opens)
    (S : κ → (Sℂ ⟶ X) → ℝ) (ℓ : ℕ) (χ : Form F V 2) : Prop :=
  ∀ v : V, ∃ j, r v (IsLocalRing.closedPoint ℂ) ∈ U j ∧
    ∀ u w : TangentSpace II v, χ v ![u, w] =
      (-2 / (ℓ : ℝ)) * localDdc (fun y => Real.log (S j (r y))) v u w

/-- Curvature in a fixed chart of the prescribed Borel measure. -/
def DensitySlope (μ : Measure V) (E : Module.Basis Iₙ ℂ F) (χ : Form F V 2) : Prop :=
  ∀ v : V, ∃ P : F → ℝ, ContDiffAt ℝ ∞ P (chartAt F v v) ∧
    HasVolumeGerm μ E v (Real.exp ∘ P) ∧
    ∀ u w : TangentSpace II v, χ v ![u, w] = 2 * modelDdc P (chartAt F v v) u w

variable [IsIntegral X] [Algebra ℂ X.functionField] [T2Space V] [SigmaCompactSpace V]
    {r : V → (Sℂ ⟶ X)} {U : κ → X.Opens} {d : κ → X.functionField}
    {S : κ → (Sℂ ⟶ X) → ℝ}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ} {C : ℝ}
    {h : SmoothRiemannianMetric 𝓘(ℝ, F) V} {R : V → ℝ}

/-- Local frame curvature agrees with the measure definition, in either
direction. A different patch may be chosen at every center. -/
theorem class_slope_iff
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (ht : WeightTransitions r U d S) (hd : ∀ j, d j ≠ 0)
    (hD : HasAdaptedChartDensity r Q E ℓ U d S C (adaptedDensity E h R)) (hC : 0 < C)
    (hp : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < S j (r v))
    (hw : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      ContDiffAt ℝ ∞ ((fun y => S j (r y)) ∘ (chartAt F v).symm) (chartAt F v v))
    (hc : Continuous R) (hr : ∀ y, 0 < R y) (χ : Form F V 2) :
    FrameSlope r U S ℓ χ ↔ DensitySlope (adaptedVolume h R) E χ := by
  have hpos (v : V) : 0 < adaptedDensity E h R v (chartAt F v v) := by
    rw [adapted_density_center]
    exact mul_pos (hr v) (klt_coefficient_pos E h v)
  constructor
  · intro hχ v
    obtain ⟨j, hj, H⟩ := hχ v
    refine ⟨Real.log ∘ adaptedDensity E h R v, (class_density hD hC hp hw hpos v).1,
      class_log_germ E h hc hr v, ?_⟩
    intro u w
    exact (H u w).trans (adapted_chart_curvature hs ht hd hD hC v j hj
      (hw j v hj) (hp j v hj) u w).symm
  intro hχ v
  obtain ⟨P, hP, he, H⟩ := hχ v
  obtain ⟨j, hj, hcurv⟩ := (class_density hD hC hp hw hpos v).2
  refine ⟨j, hj, ?_⟩
  intro u w
  rw [H u w, measure_curvature E h hc v P hP he u w, hcurv u w]

end MMPCheck
end
