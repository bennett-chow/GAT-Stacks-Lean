/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Bamler.Variance.KernelBound
import RicciFlow.Bamler.Score.Fisher
import RicciFlow.Bamler.Entropy.PointedPerelmanEndpoints
import RicciFlow.Bamler.Score.MatrixSquareWithin

/-!
# Bamler estimates for the constructed closed Ricci-flow kernel

Every theorem uses the same fixed `compactHeatKernel`. Kernel existence and kernel
laws are consequences, so callers supply only the actual geometric hypotheses.
The previously checked conditional lemmas remain the general reusable interfaces.
The variance and score estimates are Bamler applications; the matrix-square identity
is the supplementary refinement recorded in EntropyRevision, not a new numbered
theorem of the original paper. No pseudolocality theorem is used here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric
open RicciFlow.Bamler.Score RicciFlow.Bamler.Entropy
open scoped ContDiff Manifold

namespace RicciFlow.Bamler
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
private theorem ricci_metric_derivative_lower {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {r : ℝ} (hr : r ∈ Ioo a b) (x : M) (v : TangentSpace I x) :
    -2 * ricciTensor (S.family.metric r) x v v ≤
      deriv (fun q => (S.family.metric q).inner x v v) r := by
  have h := (metricPDE_Icc S hS hcarrier hreg r ⟨hr.1.le, hr.2.le⟩ x v v).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)
  exact h.deriv.ge

/-- The two-kernel variance estimate for the constructed Ricci-flow kernel,
including the equal-time Dirac case. -/
theorem compactHeatKernel_metricVariance_bound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x y : M) :
    let K := compactHeatKernel S.family.metric hab hg
    (riemannianMetricVariance (S.family.metric s)
      (conjugateKernelMeasure S.family.metric K t x s)
      (conjugateKernelMeasure S.family.metric K t y s)).toReal ≤
      (riemannianEDistOf (S.family.metric t) x y).toReal ^ 2 +
        (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * (t - s) := by
  exact (isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg).metricVariance_bound
    hg (fun _ hr => ricci_metric_derivative_lower S hS hcarrier hreg hr) has hst htb x y

/-- The constructed kernel's Fisher quadratic form lies between zero and the
actual later metric, with no supplied kernel-law or super-Ricci hypothesis. -/
theorem compactHeatKernel_fisher_bounds {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) (v : TangentSpace I x) :
    let hK := isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg
    0 ≤ kernelFisherForm hK has hst htb x v v ∧
      kernelFisherForm hK has hst htb x v v ≤ (S.family.metric t).inner x v v := by
  exact kernelFisherForm_bounds (isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg)
    hg has hst htb
    (fun _ hr => ricci_metric_derivative_lower S hS hcarrier hreg
      ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩) x v

/-- The sharp directional score second moment for the same constructed kernel. -/
theorem compactHeatKernel_score_second_moment_le {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) (v : TangentSpace I x) :
    let K := compactHeatKernel S.family.metric hab hg
    (∫ y, (kernelScore K t s x v y) ^ 2
      ∂conjugateKernelMeasure S.family.metric K t x s) ≤
      (S.family.metric t).inner x v v / (2 * (t - s)) := by
  exact kernelScore_second_moment_le
    (isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg) hg has hst htb
    (fun _ hr => ricci_metric_derivative_lower S hS hcarrier hreg
      ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩) x v

/-- Pointed Nash differentiation for the constructed kernel, including the
earliest slab time as a derivative within the physical scale interval. -/
theorem compactHeatKernel_pointedNashEntropy_hasDerivWithinAt_scale {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T tau : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hTb : T ≤ b) (htau : tau ∈ Ioc 0 (T - a)) (x : M) :
    let K := compactHeatKernel S.family.metric hab hg
    HasDerivWithinAt (fun r => pointedNashEntropy S.family.metric K (T - r) T x)
      (densityPerelmanEnergy (S.family.metric (T - tau)) tau
        (fun y => K x T y (T - tau)) - (Module.finrank ℝ E : ℝ) / (2 * tau))
      (Ioc 0 (T - a)) tau := by
  exact pointedNashEntropy_hasDerivWithinAt_scale S hS
    (isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg) hg hTb
    (fun _ hr => hreg ⟨hr.1, hr.2.trans_le hTb⟩)
    (fun _ hr => hcarrier ⟨hr.1, hr.2.trans hTb⟩) htau x

/-- The supplementary matrix-square identity for the constructed Ricci-flow
kernel, with the actual within-slab derivative also at the terminal time. -/
theorem compactHeatKernel_fisherDeficit_square_within {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    let K := compactHeatKernel S.family.metric hab hg
    let hK := isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg
    covariantTimeDerivWithin S.family.metric
      (fun r => kernelWeightedFisherDeficit S.family.metric K s r x) (Icc s b) t (vec2 v w) -
      roughLap0SField (S.family.metric t)
        (kernelWeightedFisherDeficitField hK has hst htb) x (vec2 v w) =
      2 * (t - s) ^ 2 * ∫ y, tensorSquare (S.family.metric t)
        (kernelShiftedLogHessian S.family.metric K s t y x) (vec2 v w)
        ∂conjugateKernelMeasure S.family.metric K t x s := by
  exact kernelWeightedFisherDeficit_square_within S hS
    (isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg) has hst htb
    (fun _ hr => hcarrier ⟨has.trans hr.1, hr.2⟩)
    (fun _ hr => hreg ⟨has.trans_lt hr.1, hr.2⟩) x v w

end RicciFlow.Bamler
