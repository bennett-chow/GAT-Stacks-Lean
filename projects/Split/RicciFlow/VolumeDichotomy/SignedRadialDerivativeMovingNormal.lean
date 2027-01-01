import RicciFlow.VolumeDichotomy.SignedRadialDerivativeBounds

/-! # First derivatives of radial-slot curvature with the moving normal

Source: `VolumeDichotomy02.tex`, §4, paragraph preceding `eq:signed-projection`.
The two terms in the conclusion are the covariant product rule for Rm(.,.,.,v).
The first controls the tensor derivative; the second retains the derivative of v.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The moving-normal term in ∇(Rm(.,.,.,v)) has the same uniform decay. -/
theorem original_curvature_normal_derivative_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ D X Y Z : TangentSpace 𝓘(ℝ, E) x,
      g.inner x D D = 1 → g.inner x X X = 1 →
      g.inner x Y Y = 1 → g.inner x Z Z = 1 →
      |metricRm04 g x ![X,Y,Z,(LeviCivita g).toFun (potentialUnitNormal g f) x D]| ≤
        C*signedBandError (f x) := by
  obtain ⟨F₀,K,hF₀,hK,hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₁,C,hF₁,hC,hnorm⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₀ F₁,K*C,hF₀.trans (le_max_left _ _),mul_pos hK hC,?_⟩
  intro x hfx hS D X Y Z hD hX hY hZ
  have hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K := by
    have hj := hjet x ((le_max_left _ _).trans hfx) hS
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  have hnormal := hnorm x ((le_max_right _ _).trans hfx) hS D hD
  apply (rm_three_unit_abs_le g x X Y Z _ hX hY hZ).trans
  have hh := mul_le_mul hRm hnormal (Real.sqrt_nonneg _) hK.le
  nlinarith

/-- Full product-rule component of the first covariant derivative of the
radial-slot curvature tensor, including the motion of the unit normal. -/
theorem original_moving_radial_derivative_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ D X Y Z : TangentSpace 𝓘(ℝ, E) x,
      g.inner x D D = 1 → g.inner x X X = 1 →
      g.inner x Y Y = 1 → g.inner x Z Z = 1 →
      |iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,potentialUnitNormal g f x] +
        metricRm04 g x ![X,Y,Z,(LeviCivita g).toFun (potentialUnitNormal g f) x D]| ≤
        C*signedBandError (f x) := by
  obtain ⟨F₀,C₀,hF₀,hC₀,h₀⟩ := original_radial_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₁,C₁,hF₁,hC₁,h₁⟩ :=
    original_curvature_normal_derivative_bound_on_scalar_band_of_zero_avr
      hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₀ F₁,C₀+C₁,hF₀.trans (le_max_left _ _),add_pos hC₀ hC₁,?_⟩
  intro x hfx hS D X Y Z hD hX hY hZ
  have ha := h₀ x ((le_max_left _ _).trans hfx) hS D X Y Z hD hX hY hZ
  have hb := h₁ x ((le_max_right _ _).trans hfx) hS D X Y Z hD hX hY hZ
  exact (abs_add_le _ _).trans (by linarith)

end RicciFlow.VolumeDichotomy
