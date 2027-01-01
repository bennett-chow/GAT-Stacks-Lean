import SpinCIndex.evidence.ProFramedSliceConsumer
import IndexTheory.SpinCIndex.ExponentialPhase

/-! The SAME branch phase and normalized density on the joint framed family.
The squared-norm formula is derived from the original metric coframe. Joint
phase smoothness uses the actual joint inverse, not separate slice regularity. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFramedPhaseConsumer

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)

/-- Original branch energy, with its actual center retained. -/
def jointBranchPhase (z : M × M) : ℝ := branchEnergy g (B.fixed z.1) z.2

/-- In the actual orthonormal coordinates the SAME phase is the half norm square. -/
theorem jointBranchPhase_framedSlice (p : M) {v : E}
    (hv : v ∈ (framedSlice g hEnorm q B p).source) :
    jointBranchPhase g hEnorm B (p, framedSlice g hEnorm q B p v) =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  exact (branchEnergy_exponentialChartInFrame (B.fixed p)
    ((q p).toContinuousLinearEquiv g).symm hv).trans
    (congrArg (fun t : ℝ => (1 / 2 : ℝ) * t)
      ((q p).inner_symm_continuousLinearEquiv g v v |>.trans (real_inner_self_eq_norm_sq v)))

/-- On the joint branch the SAME inverse coordinates compute the original phase. -/
theorem jointBranchPhase_eq_inverse_norm (p y : M) (hy : (p, y) ∈ B.dom) :
    jointBranchPhase g hEnorm B (p, y) =
      (1 / 2 : ℝ) * ‖(framedBranchInverse g hEnorm q B (p, y)).2‖ ^ 2 := by
  have hy' : y ∈ (framedSlice g hEnorm q B p).target := by
    rw [framedSlice, exponentialChartInFrame_target]
    exact hy
  have he := jointBranchPhase_framedSlice g hEnorm q B p
    ((framedSlice g hEnorm q B p).map_target hy')
  rw [(framedSlice g hEnorm q B p).right_inv hy'] at he
  exact he.trans (congrArg (fun v : E => (1 / 2 : ℝ) * ‖v‖ ^ 2)
    (framedSlice_inverse g hEnorm q B p y hy))

/-- Joint phase smoothness follows from the actual joint inverse. -/
theorem jointBranchPhase_contMDiffOn {O : Set (M × M)} (hO : O ⊆ B.dom)
    (hR : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞
      (framedBranchInverse g hEnorm q B) O) :
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (jointBranchPhase g hEnorm B) O := by
  have hn : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z => ‖(framedBranchInverse g hEnorm q B z).2‖ ^ 2) O :=
    (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hR)
  exact (contMDiffOn_const.mul hn).congr
    (fun z hz => jointBranchPhase_eq_inverse_norm g hEnorm q B z.1 z.2 (hO hz))

/-- The actual metric eikonal identity holds on every retained slice target. -/
theorem framedSlice_phase_eikonal (p : M) {y : M}
    (hy : y ∈ (framedSlice g hEnorm q B p).target) :
    g.inner y (gradientFun g (branchEnergy g (B.fixed p)) y)
      (gradientFun g (branchEnergy g (B.fixed p)) y) =
      2 * branchEnergy g (B.fixed p) y :=
  exponentialChartInFrame_eikonal (B.fixed p) ((q p).toContinuousLinearEquiv g).symm hy

/-- The phase gradient is the radial coordinate field of THIS same slice. -/
theorem framedSlice_phase_gradient (p : M) {v : E}
    (hv : v ∈ (framedSlice g hEnorm q B p).source) :
    gradientFun g (branchEnergy g (B.fixed p)) (framedSlice g hEnorm q B p v) =
      coordinateVectorField (framedSlice g hEnorm q B p) v
        (framedSlice g hEnorm q B p v) :=
  exponentialChartInFrame_gradient (B.fixed p) ((q p).toContinuousLinearEquiv g).symm hv

/-- The actual normalized density of THIS family obeys the radial ODE. -/
theorem framedDensity_radial_derivative (p : M)
    (h₀ : (0 : E) ∈ (framedSlice g hEnorm q B p).source) {v : E}
    (hv : v ∈ (framedSlice g hEnorm q B p).source) :
    HasDerivAt (fun t : ℝ => framedDensity g hEnorm q B (p, t • v))
      ((laplacian (LeviCivita g) g (branchEnergy g (B.fixed p))
        (framedSlice g hEnorm q B p v) - Module.finrank ℝ E) *
        framedDensity g hEnorm q B (p, v)) 1 := by
  have hzero : (0 : E) ∈ (B.fixed p).hom.source := by
    have hz : tangentSpaceModelContinuousLinearEquiv (I := I) p
        (((q p).toContinuousLinearEquiv g).symm 0) ∈ (B.fixed p).hom.source := h₀.2
    simpa only [map_zero] using hz
  exact exponentialChartInFrame_density_radial_derivative (B.fixed p)
    ((q p).toContinuousLinearEquiv g).symm hzero hv

/-- Its actual inverse square root has the same scalar transport identity. -/
theorem framedDensity_inv_sqrt_radial_derivative (p : M)
    (h₀ : (0 : E) ∈ (framedSlice g hEnorm q B p).source) {v : E}
    (hv : v ∈ (framedSlice g hEnorm q B p).source) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (framedDensity g hEnorm q B (p, t • v)))⁻¹)
      ((Module.finrank ℝ E - laplacian (LeviCivita g) g (branchEnergy g (B.fixed p))
        (framedSlice g hEnorm q B p v)) / 2 *
        (Real.sqrt (framedDensity g hEnorm q B (p, v)))⁻¹) 1 := by
  have hzero : (0 : E) ∈ (B.fixed p).hom.source := by
    have hz : tangentSpaceModelContinuousLinearEquiv (I := I) p
        (((q p).toContinuousLinearEquiv g).symm 0) ∈ (B.fixed p).hom.source := h₀.2
    simpa only [map_zero] using hz
  exact exponentialChartInFrame_density_inv_sqrt_radial_derivative (B.fixed p)
    ((q p).toContinuousLinearEquiv g).symm hzero hv

#check @jointBranchPhase
#print axioms jointBranchPhase
#check @jointBranchPhase_framedSlice
#print axioms jointBranchPhase_framedSlice
#check @jointBranchPhase_eq_inverse_norm
#print axioms jointBranchPhase_eq_inverse_norm
#check @jointBranchPhase_contMDiffOn
#print axioms jointBranchPhase_contMDiffOn
#check @framedSlice_phase_eikonal
#print axioms framedSlice_phase_eikonal
#check @framedSlice_phase_gradient
#print axioms framedSlice_phase_gradient
#check @framedDensity_radial_derivative
#print axioms framedDensity_radial_derivative
#check @framedDensity_inv_sqrt_radial_derivative
#print axioms framedDensity_inv_sqrt_radial_derivative

end IndexTheory.SpinCIndex.ProFramedPhaseConsumer
