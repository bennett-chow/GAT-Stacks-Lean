/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedPolePairingLimits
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
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Endpoint-safe residual of one later-variable candidate, keeping the earlier
pole time in the one-sided derivative domain. -/
def fixedPoleResidual (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (s b : ℝ) (x : M) (t : ℝ) : ℝ :=
  derivWithin (fun r => u r x) (Icc s b) t - sliceLaplacian g t (u t) x

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The fixed-pole residual is exactly the original kernel residual. -/
theorem fixedPoleResidual_eq_forwardResidual
    (g : ℝ → SmoothRiemannianMetric I M) (P : KernelFunction M) (s b : ℝ) (x y : M) (t : ℝ) :
    fixedPoleResidual g (fun r z => P z r y s) s b x t = forwardResidual g P b x t y s := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem continuousOn_time_derivative {J : Set ℝ} (hJ : IsOpen J)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M => deriv (fun r => u r q.2) q.1) (J ×ˢ univ) := by
  intro q hq
  have h := ((hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hq)).fderiv_fst
    (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  exact h.continuousAt.continuousWithinAt

omit [CompactSpace M] in
/-- The original forward residual of a smooth candidate is jointly continuous
at every interior positive time gap under the original local metric hypothesis. -/
theorem continuousOn_fixedPoleResidual
    {g : ℝ → SmoothRiemannianMetric I M} {u : ℝ → M → ℝ} {a b s : ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ)) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) :
    ContinuousOn (fun q : ℝ × M => fixedPoleResidual g u s b q.2 q.1)
      (Ioo s b ×ˢ univ) := by
  have hui := hu.mono
    (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hd := continuousOn_time_derivative isOpen_Ioo (u := u) hui
  have hLap := contMDiffOn_laplacian_metricFamily g isOpen_Ioo hg.contMDiffOn_interior
    isOpen_Ioo id contDiffOn_id (fun r hr => ⟨has.trans_lt hr.1, hr.2⟩)
    (u := u) hui
  apply (hd.sub hLap.continuousOn).congr
  intro q hq
  dsimp only [fixedPoleResidual, sliceLaplacian, id_eq]
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2)]
  rfl

/-- The actual moving-volume pairing has derivative equal to the heat kernel
paired with the original signed residual. No approximate identity or residual
estimate is assumed for this interior differential identity. -/
theorem fixedPole_pairing_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {u : ℝ → M → ℝ} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hK : IsEvolvingHeatKernel g a b K) (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t) (x : M) :
    HasDerivAt (fun q => ∫ z, K x t z q * u q z ∂sliceVolume g q)
      (∫ z, K x t z r * fixedPoleResidual g u s b z r ∂sliceVolume g r) r := by
  let v := fun q z => K x t z q
  let du := fun q z => deriv (fun w => u w z) q
  let dv := fun q z => deriv (fun w => v w z) q
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo s t ×ˢ univ) :=
    hu.mono
      (fun q hq => ⟨⟨hq.1.1, hq.1.2.le.trans htb⟩, hq.2⟩)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Ioo s t ×ˢ univ) :=
    (hK.smooth.contMDiffOn_fixed_pole htb x).mono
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
  have hp := heat_adjoint_pairing_hasDerivAt_finite g isOpen_Ioo
    (hg.contMDiffOn_interior.mono
      (fun q hq => ⟨⟨has.trans_lt hq.1.1, hq.1.2.trans_le htb⟩, hq.2⟩))
    u v du dv hu.continuousOn hv.continuousOn
    (continuousOn_time_derivative isOpen_Ioo hu) (continuousOn_time_derivative isOpen_Ioo hv)
    (hder hu) (hder hv) hr (hspace hu) (hspace hv)
  have hadj (z : M) : dv r z = -sliceLaplacian g r (v r) z -
      (1 / 2 : ℝ) * traceTimeDerivMetric I g r z * v r z := by
    have hd := (hK.adjoint r t (has.trans hr.1.le) hr.2 htb x z).hasDerivAt
      (Icc_mem_nhds (has.trans_lt hr.1) hr.2)
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g
      ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩ z] at hd
    exact hd.deriv
  have he : (fun q => ∫ z, u q z * v q z ∂sliceVolume g q) =
      (fun q => ∫ z, K x t z q * u q z ∂sliceVolume g q) := by
    funext q
    apply integral_congr_ae
    filter_upwards with z
    exact mul_comm _ _
  change HasDerivAt (fun q => ∫ z, u q z * v q z ∂sliceVolume g q) _ r at hp
  rw [he] at hp
  apply hp.congr_deriv
  apply integral_congr_ae
  filter_upwards with z
  rw [hadj z]
  dsimp only [fixedPoleResidual, sliceLaplacian, du, v]
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le htb))]
  ring

/-- The actual residual pairing is continuous on the open integration interval;
this supplies measurability for the subsequent numerical remainder estimate. -/
theorem fixedPole_residual_pairing_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {u : ℝ → M → ℝ} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hK : KernelSmoothOn (I := I) K a b) (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    (has : a ≤ s) (htb : t ≤ b) (x : M) :
    ContinuousOn (fun r => ∫ z, K x t z r * fixedPoleResidual g u s b z r ∂sliceVolume g r)
      (Ioo s t) := by
  have hg' := hg.contMDiffOn_interior.mono
    (show Ioo s t ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun q hq => ⟨⟨has.trans_lt hq.1.1, hq.1.2.trans_le htb⟩, hq.2⟩)
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Ioo s t) hg' α i j).continuousOn)
    (fun r z => K x t z r * fixedPoleResidual g u s b z r) ?_ isCompact_univ
    (fun _ _ z hz => (hz (mem_univ z)).elim)
  exact (((hK.contMDiffOn_fixed_pole htb x).continuousOn.mono
    (fun q hq => ⟨⟨has.trans hq.1.1.le, hq.1.2⟩, hq.2⟩)).mul
      ((continuousOn_fixedPoleResidual hu hg has).mono
        (fun q hq => ⟨⟨hq.1.1, hq.1.2.trans_le htb⟩, hq.2⟩)))

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
