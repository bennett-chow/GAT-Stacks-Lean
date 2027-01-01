/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicResidualOperator
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialClassical
import RicciFlow.Geometry.Manifold.FiniteScalarFamily

/-!
# Actual original heat and residual potentials

The original pointwise time integrals agree exactly with the retained
constructed potentials, including both endpoints of the closed slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
open RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual original pointwise time integral of the normal parametrix action. -/
def intrinsicHeatPotential (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ)
    (N : ℕ) (a t : ℝ) (f : ℝ → M → ℝ) (x : M) : ℝ :=
  ∫ r in a..t, intrinsicNormalOperator g ψ D ρ N r t (f r) x

/-- The actual original pointwise time integral of the differential residual action. -/
def intrinsicResidualPotential (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ)
    (N : ℕ) (a t : ℝ) (f : ℝ → M → ℝ) (x : M) : ℝ :=
  ∫ r in a..t, intrinsicResidualOperator g Q ψ D ρ N r t (f r) x

/-- The constructed potential is exactly the original normal-action time integral. -/
theorem heatPotential_modelChange (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {O₀ O : Set ℝ}
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N : ℕ) (a t : ℝ) (f : ℝ → M → ℝ) :
    d.heatPotential b (fun r => modelChangeMetric e (g r)) Q N a t f =
      intrinsicHeatPotential g d.coefficients d.domain d.radius N a t f := by
  funext x
  unfold NormalParametrixAtlas.heatPotential intrinsicHeatPotential
  apply intervalIntegral.integral_congr
  intro r _
  exact congrFun (normalParametrixOperator_modelChange e g d.coefficients d.domain d.radius
    N r t (f r)) x

/-- The residual potential is the original differential residual integral.
The exceptional single diagonal point has zero time measure. -/
theorem residualPotential_modelChange (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N : ℕ) {a t : ℝ} (hat : a ≤ t) (ht : t ∈ O) (f : ℝ → M → ℝ) :
    d.residualPotential b (fun r => modelChangeMetric e (g r)) Q N a t f =
      intrinsicResidualPotential g Q d.coefficients d.domain d.radius N a t f := by
  funext x
  unfold NormalParametrixAtlas.residualPotential intrinsicResidualPotential
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne t] with r hr hrt
  have hrt' : r ∈ Ioc a t := by simpa only [uIoc_of_le hat] using hrt
  exact congrFun (normalResidualOperator_modelChange e b g Q hO d N ht
    (lt_of_le_of_ne hrt'.2 hr) (f r)) x

omit [I.Boundaryless] in
/-- The original heat potential vanishes at its initial time. -/
theorem intrinsicHeatPotential_self (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ)
    (N : ℕ) (a : ℝ) (f : ℝ → M → ℝ) : intrinsicHeatPotential g ψ D ρ N a a f = 0 := by
  funext x
  exact intervalIntegral.integral_same

omit [I.Boundaryless] in
/-- The original residual potential also vanishes at zero integration length. -/
theorem intrinsicResidualPotential_self (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ)
    (N : ℕ) (a : ℝ) (f : ℝ → M → ℝ) :
    intrinsicResidualPotential g Q ψ D ρ N a a f = 0 := by
  funext x
  exact intervalIntegral.integral_same

end HeatParametrix
