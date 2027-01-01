/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedPolePairingDerivative
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import RicciFlow.Analysis.Heat.Evolving.KernelMetricRegularity
import RicciFlow.Analysis.Parabolic.FiniteAdjointPairing
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import RicciFlow.Geometry.Operator.Laplacian.FamilyRegularity

/-!
# The actual derivative for a single fixed signed pole

The evolving-volume heat-adjoint pairing yields the actual residual integral.
The adjoint volume-rate term cancels the moving measure term. All hypotheses
are the original local metric and kernel contracts in a general normed model.
Only the candidate at this one pole needs later time/space smoothness.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The actual fixed-pole residual vanishes off the same closed spatial set
as its time-dependent candidate. Both derivative terms are local. -/
theorem fixedPoleResidual_eq_zero_of_common_support
    {g : ℝ → SmoothRiemannianMetric I M} {u : ℝ → M → ℝ} {s b r : ℝ}
    {Q : Set M} (hQ : IsClosed Q)
    (hzero : ∀ q ∈ Ioc s b, ∀ z ∉ Q, u q z = 0)
    (hr : r ∈ Ioo s b) {x : M} (hx : x ∉ Q) : fixedPoleResidual g u s b x r = 0 := by
  have he : (fun q => u q x) =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) :=
    Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2)
      (fun q hq => hzero q ⟨hq.1, hq.2.le⟩ x hx)
  have hspace : u r =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    Filter.Eventually.mono (hQ.isOpen_compl.mem_nhds hx)
      (fun z hz => hzero r ⟨hr.1, hr.2.le⟩ z hz)
  have hd := ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq he).deriv
  have hl := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g r))
    (g r) hspace).1
  dsimp only [fixedPoleResidual, sliceLaplacian]
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2), hd, hl, sub_self]

/-- The actual residual pairing is continuous on the open integration interval;
this supplies measurability for the subsequent numerical remainder estimate. -/
theorem compact_fixedPole_residual_pairing_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {u : ℝ → M → ℝ} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hK : KernelSmoothOn (I := I) K a b) (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    (has : a ≤ s) (htb : t ≤ b) (x : M)
    {Q : Set M} (hQ : IsCompact Q)
    (hzero : ∀ q ∈ Ioc s b, ∀ z ∉ Q, u q z = 0) :
    ContinuousOn (fun r => ∫ z, K x t z r * fixedPoleResidual g u s b z r
      ∂riemannianVolumeMeasure I M (g r))
      (Ioo s t) := by
  have hg' := hg.contMDiffOn_interior.mono
    (show Ioo s t ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun q hq => ⟨⟨has.trans_lt hq.1.1, hq.1.2.trans_le htb⟩, hq.2⟩)
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Ioo s t) hg' α i j).continuousOn)
    (fun r z => K x t z r * fixedPoleResidual g u s b z r) ?_ hQ
    (fun r hr z hz => by
      rw [fixedPoleResidual_eq_zero_of_common_support hQ.isClosed hzero
        ⟨hr.1, hr.2.trans_le htb⟩ hz, mul_zero])
  exact (((hK.contMDiffOn_fixed_pole htb x).continuousOn.mono
    (fun q hq => ⟨⟨has.trans hq.1.1.le, hq.1.2⟩, hq.2⟩)).mul
      ((continuousOn_fixedPoleResidual hu hg has).mono
        (fun q hq => ⟨⟨hq.1.1, hq.1.2.trans_le htb⟩, hq.2⟩)))

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
