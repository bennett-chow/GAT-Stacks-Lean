import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportChain
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall

/-! # Ordinary moving balls enter the actual P - star ball at one common base

The center - worldline estimate is isolated from the ordinary spatial motion.
Same - time contraction supplies the latter directly. The former is the
finite - strip Ricci - control task addressed by the chain module.
-/
noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual ordinary spatial displacement and a center - worldline estimate
combine at precisely the P - star ball's own earlier base time. -/
theorem closedMovingBall_mem_kernelParabolicBall_of_center_transport
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t A B : ℝ} (R : ℝ≥0)
    (hreg : Ioo a b ⊆ D.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (ha : a ≤ -(R : ℝ) ^ 2) (hb : 0 ≤ b)
    (ht : t ∈ Icc (-(R : ℝ) ^ 2) 0) (p x : M)
    (hcenter : conjugateKernelDistance S.base.metric kernel hkernel ha
      (neg_nonpos.mpr (sq_nonneg (R : ℝ))) hb ht.1 (ht.2.trans hb) p p ≤ A)
    (hspace : (riemannianEDistOf (S.base.metric t) p x).toReal < B)
    (hmargin : A + B < (R : ℝ)) :
    (x, t) ∈ kernelParabolicBall hkernel (p, 0) R := by
  have hSR : ∀ w ∈ Ioo (-(R : ℝ) ^ 2) t, ∀ y : M, ∀ V : TangentSpace I y,
      -2 * ricciTensor (S.base.metric w) y V V ≤
        deriv (fun z => (S.base.metric z).inner y V V) w := by
    intro w hw y V
    have h := metricDerivAt S hS
      ⟨w, hreg ⟨ha.trans_lt hw.1, hw.2.trans_le (ht.2.trans hb)⟩⟩ y V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric w) y (vec2 V V)) w at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hcontract := hkernel.conjugateKernelDistance_mono hg ha ht.1 le_rfl
    (ht.2.trans hb) le_rfl (ht.2.trans hb) hSR p x
  rw [conjugateKernelDistance_same_time] at hcontract
  have htri := conjugateKernelDistance_triangle S.base.metric kernel hkernel ha
    (neg_nonpos.mpr (sq_nonneg (R : ℝ))) hb ht.1 (ht.2.trans hb)
    ht.1 (ht.2.trans hb) p p x
  have hcost : conjugateKernelDistance S.base.metric kernel hkernel ha
      (neg_nonpos.mpr (sq_nonneg (R : ℝ))) hb ht.1 (ht.2.trans hb) p x < (R : ℝ) := by
    linarith only [htri, hcontract, hcenter, hspace, hmargin]
  change (x, t) ∈ kernelParabolicNeighborhood hkernel (p, 0) R (R ^ 2) (R ^ 2)
  refine ⟨?_, hb, ?_, ht.2.trans hb, ?_, ?_⟩
  · simpa using ha
  · simpa using ht.1
  · have hp : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg _
    simpa using ht.2.trans hp
  · simpa only [zero_sub, NNReal.coe_pow, conjugateKernelDistance] using hcost

end RicciFlow.VolumeDichotomy
