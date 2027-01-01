import IndexTheory.Geometry.ClosedHodgeHeatCutoffKernels
import IndexTheory.Geometry.SignatureCutoffCommutatorSupport

/-! # Exact transition support of the actual full interior residual kernels -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.A4Geom
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

omit [T2Space M] [CompactSpace M] in
private theorem formVec_zero_of_vanishes {Φ : FormsM} {O : Set M}
    (hΦ : TupleVanishesOn Φ O) {x : M} (hx : x ∈ O) : Collar.formVec4 W Φ x = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hΦ x hx
  simp only [Collar.formVec4,h0,h1,h2,h3,h4]
  rfl

/-- Both the actual residual and its squared-Dirac derivative vanish at a point
where the output cutoff is locally constant. This holds at every real time. -/
theorem closedHodgeHeatCutoffResidualKernels_eq_zero_of_eventuallyEq
    (ψ : M → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) {x : M} {a : ℝ}
    (he : ψ =ᶠ[𝓝 x] fun _ => a) (t : ℝ) (y : M) :
    closedHodgeHeatCutoffResidualKernel W g o ψ hψ t x y = 0 ∧
      closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ hψ t x y = 0 := by
  by_cases ht : 0 < t
  · obtain ⟨O,hOa,hO,hx⟩ := mem_nhds_iff.mp he
    constructor
    · apply ContinuousLinearMap.ext
      intro b
      let H := closedHodgeHeatColumn g o t ht y
        (W.constForm 0 b.1, W.constForm 1 b.2.1, W.constForm 2 b.2.2.1,
          W.constForm 3 b.2.2.2.1, W.constForm 4 b.2.2.2.2)
      have hz := signatureCutoffCommutator_vanishes_of_eq_const g o ψ hψ H hO
        (fun z hz => hOa hz)
      have hv := formVec_zero_of_vanishes W hz hx
      rw [closedHodgeHeatCutoffResidualKernel,
        closedHodgeHeatOperatorKernel_apply W g o _ ht]
      exact hv
    · apply ContinuousLinearMap.ext
      intro b
      let H := closedHodgeHeatColumn g o t ht y
        (W.constForm 0 b.1, W.constForm 1 b.2.1, W.constForm 2 b.2.2.1,
          W.constForm 3 b.2.2.2.1, W.constForm 4 b.2.2.2.2)
      have hz := signatureCutoffCommutator_vanishes_of_eq_const g o ψ hψ H hO
        (fun z hz => hOa hz)
      have hv := formVec_zero_of_vanishes W ((hz.dirac g o hO).dirac g o hO) hx
      rw [closedHodgeHeatCutoffResidualLaplacianKernel,
        closedHodgeHeatOperatorKernel_apply W g o _ ht]
      exact hv
  · constructor
    · exact closedHodgeHeatOperatorKernel_eq_zero W g o _ (le_of_not_gt ht) x y
    · exact closedHodgeHeatOperatorKernel_eq_zero W g o _ (le_of_not_gt ht) x y

end IndexTheory.A4Geom
