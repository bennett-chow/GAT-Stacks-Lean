/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedPolePairingDerivative
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests
import RicciFlow.Analysis.Heat.Evolving.KernelMetricRegularity
import RicciFlow.Analysis.Parabolic.CompactFiniteAdjointPairing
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem continuousOn_time_derivative {J : Set ℝ} (hJ : IsOpen J)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M => deriv (fun r => u r q.2) q.1) (J ×ˢ univ) := by
  intro q hq
  have h := ((hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hq)).fderiv_fst
    (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  exact h.continuousAt.continuousWithinAt

/-- The actual moving-volume pairing has derivative equal to the heat kernel
paired with the original signed residual. No approximate identity or residual
estimate is assumed for this interior differential identity. -/
theorem compact_fixedPole_pairing_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {u : ℝ → M → ℝ} {a b s t r : ℝ}
    (x : M) (hg : MetricFamilyLocallySmoothOn g a b)
    (hK : KernelSmoothOn (I := I) K a b)
    (hadjoint : ∀ q ∈ Ioo s t, ∀ z,
      HasDerivWithinAt (fun r => K x t z r)
        (-sliceLaplacian g q (fun y => K x t y q) z -
          volumeRateWithin g a b q z * K x t z q) (Icc a t) q) (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
            𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    {Q : Set M} (hQ : IsCompact Q)
    (hzero : ∀ q ∈ Ioc s b, ∀ z ∉ Q, u q z = 0) :
    HasDerivAt (fun q => ∫ z, K x t z q * u q z ∂riemannianVolumeMeasure I M (g q))
      (∫ z, K x t z r * fixedPoleResidual g u s b z r ∂riemannianVolumeMeasure I M (g r)) r := by
  let v := fun q z => K x t z q
  let du := fun q z => deriv (fun w => u w z) q
  let dv := fun q z => deriv (fun w => v w z) q
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo s t ×ˢ univ) :=
    hu.mono
      (fun q hq => ⟨⟨hq.1.1, hq.1.2.le.trans htb⟩, hq.2⟩)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Ioo s t ×ˢ univ) :=
    (hK.contMDiffOn_fixed_pole htb x).mono
      (fun q hq => ⟨⟨has.trans hq.1.1.le, hq.1.2⟩, hq.2⟩)
  have hder {w : ℝ → M → ℝ}
      (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry w) (Ioo s t ×ˢ univ)) (q : ℝ) (hq : q ∈ Ioo s t) (z : M) :
      HasDerivAt (fun q => w q z) (deriv (fun q => w q z) q) q :=
    (((hw.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hq, mem_univ z⟩)).comp q
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hspace {w : ℝ → M → ℝ}
      (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry w) (Ioo s t ×ˢ univ)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r) := by
    intro z
    exact (hw.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr, mem_univ z⟩)).curry_right
  have hp := heat_adjoint_pairing_hasDerivAt_compact_finite g isOpen_Ioo
    (hg.contMDiffOn_interior.mono
      (fun q hq => ⟨⟨has.trans_lt hq.1.1, hq.1.2.trans_le htb⟩, hq.2⟩))
    u v du dv hu.continuousOn hv.continuousOn
    (continuousOn_time_derivative isOpen_Ioo hu) (continuousOn_time_derivative isOpen_Ioo hv)
    (hder hu) (hder hv) hQ
    (fun q hq z hz => hzero q ⟨hq.1, hq.2.le.trans htb⟩ z hz) hr (hspace hu) (hspace hv)
  have hadj (z : M) : dv r z = -sliceLaplacian g r (v r) z -
      (1 / 2 : ℝ) * traceTimeDerivMetric I g r z * v r z := by
    have hd := (hadjoint r hr z).hasDerivAt
      (Icc_mem_nhds (has.trans_lt hr.1) hr.2)
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g
      ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩ z] at hd
    exact hd.deriv
  have he : (fun q => ∫ z, u q z * v q z ∂riemannianVolumeMeasure I M (g q)) =
      (fun q => ∫ z, K x t z q * u q z ∂riemannianVolumeMeasure I M (g q)) := by
    funext q
    apply integral_congr_ae
    filter_upwards with z
    exact mul_comm _ _
  change HasDerivAt (fun q => ∫ z, u q z * v q z ∂riemannianVolumeMeasure I M (g q)) _ r at hp
  rw [he] at hp
  apply hp.congr_deriv
  apply integral_congr_ae
  filter_upwards with z
  rw [hadj z]
  dsimp only [fixedPoleResidual, sliceLaplacian, du, v]
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le htb))]
  ring


end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
