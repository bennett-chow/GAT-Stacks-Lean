/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationCovectorBound
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTestField

/-! # Original geometric error for the physical mixed Bianchi test -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory ProbabilityTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual error divE(Z)+(b/2)<∇νν,Z> is O(e_f |dw|) for the same
physical projected-gradient test Z appearing in mixed cancellation. Constants
precede the point, fields and coefficient germs. -/
theorem original_axial_mixed_horizontal_error_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (B W D : ℝ) (hB : 0 ≤ B) (hW : 0 ≤ W) (hD : 0 < D) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (w b ζ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      ((fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f) →
      g.inner x (ν x) (ν x) = 1 → g.inner x (n x) (n x) = 1 →
      g.inner x (ν x) (n x) = 0 → |b x| ≤ B → |w x| ≤ W → D ≤ w x-b x/2 →
      ((ζ : M → ℝ) =ᶠ[𝓝 x] fun y => 8*w y/(w y-b y/2)) →
      let Z := bianchiHorizontalTestField g ν n w ζ x
      |covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
        (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z| ≤
        C*signedBandError (f x)*Real.sqrt (normGradSqFun g w x) := by
  obtain ⟨F,A,hF,hA,hbound⟩ := original_horizontal_bianchi_error_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude B hB
  refine ⟨F,A*(8*(W+1)/D),hF,by positivity,?_⟩
  intro x hx hS ν n w b ζ hν hνu hnu hνn hb hw hden hζ Z
  have h := axial_mixed_horizontal_error_nonunit g ν x (b x) (A*signedBandError (f x))
    (fun V hV => hbound x hx hS ν hν V hV (b x) hb) Z
  have hZ := bianchiHorizontalTestField_norm_le g ν n w b ζ x hνu hnu hνn D (W+1)
    hD (by positivity) hden (hw.trans (by linarith)) hζ
  have he : 0 ≤ A*signedBandError (f x) := by
    exact mul_nonneg hA.le (by unfold signedBandError; positivity)
  exact h.trans (by
    calc
      _ ≤ (A*signedBandError (f x))*
          ((8*(W+1)/D)*Real.sqrt (normGradSqFun g w x)) :=
        mul_le_mul_of_nonneg_left hZ he
      _ = _ := by ring)

end RicciFlow.VolumeDichotomy
