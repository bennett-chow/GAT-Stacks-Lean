import RicciFlow.VolumeDichotomy.SignedRadialBianchi
import RicciFlow.VolumeDichotomy.SignedRadialDerivativeBounds

/-! # Full curvature differentiated in the potential-normal direction -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

section Band
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the entire exterior bounded-scalar band, the four-tensor ∇ᵥRm is O(e_f),
uniformly in all four unit evaluation slots. -/
theorem original_curvature_potential_direction_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ X Y Z U : TangentSpace 𝓘(ℝ, E) x,
      g.inner x X X = 1 → g.inner x Y Y = 1 → g.inner x Z Z = 1 → g.inner x U U = 1 →
      |iterCov g 4 (metricRm04 g) 1 x ![potentialUnitNormal g f x,X,Y,Z,U]| ≤
        C * signedBandError (f x) := by
  obtain ⟨F, C, hF, hC, h⟩ := original_radial_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F, C+C, hF, by positivity, ?_⟩
  intro x hx hs X Y Z U hX hY hZ hU
  rw [radial_curvature_direction_eq_slot_difference]
  exact (abs_sub _ _).trans (by
    rw [add_mul]
    exact add_le_add (h x hx hs Y Z U X hY hZ hU hX) (h x hx hs X Z U Y hX hZ hU hY))

end Band
end RicciFlow.VolumeDichotomy
