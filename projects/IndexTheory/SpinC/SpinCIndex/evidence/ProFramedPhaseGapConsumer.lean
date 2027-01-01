import SpinCIndex.evidence.ProFramedPhaseConsumer
import SpinCIndex.evidence.ProCutoffPhaseGapConsumer

/-! The derivative support of the SAME geometric cutoff has a positive gap
for the original branch energy. Neither a substitute phase nor a new cutoff
is chosen. The radius and domain are exactly those of the retained family. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFramedPhaseGapConsumer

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

/-- A nonzero cutoff gradient or Laplacian lies where the ORIGINAL energy
is at least the positive constant r²/2, uniformly in the retained center. -/
theorem originalCutoff_derivative_phase_gap
    (S : TopologicalSpace.Opens M) {r : ℝ} (hr : 0 < r)
    (O : TopologicalSpace.Opens (M × M)) (hOB : (O : Set (M × M)) ⊆ B.dom)
    (hR : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞
      (framedBranchInverse g hEnorm q B) O)
    (η : S × M → ℝ)
    (hone : ∀ (p : S) v, v ∈ Metric.closedBall (0 : E) r →
      η (p, framedSlice g hEnorm q B p v) = 1)
    (hsupport : tsupport η ⊆ {z | ((z.1 : M), z.2) ∈ O})
    (p : S) (y : M)
    (hder : laplacian (LeviCivita g) g (fun x => η (p, x)) y ≠ 0 ∨
      gradientFun g (fun x => η (p, x)) y ≠ 0) :
    (p, y) ∈ tsupport η ∧ ((p : M), y) ∈ O ∧
      0 < r ^ 2 / 2 ∧ r ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((p : M), y) := by
  let D : Set (S × M) := {z | ((z.1 : M), z.2) ∈ O}
  let Φ : S × E → M := fun z => framedSlice g hEnorm q B z.1 z.2
  let Ψ : S × M → E := fun z => (framedBranchInverse g hEnorm q B ((z.1 : M), z.2)).2
  have hD : IsOpen D := O.isOpen.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hΨ : ContinuousOn Ψ D :=
    (continuous_snd.comp_continuousOn hR.continuousOn).comp
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn)
      (fun _ hz => hz)
  have hright : ∀ z ∈ D, Φ (z.1, Ψ z) = z.2 := by
    intro z hz
    have hb := hOB hz
    have hy : z.2 ∈ (framedSlice g hEnorm q B z.1).target := by
      rw [framedSlice, exponentialChartInFrame_target]
      exact hb
    change framedSlice g hEnorm q B z.1
      (framedBranchInverse g hEnorm q B ((z.1 : M), z.2)).2 = z.2
    rw [← framedSlice_inverse g hEnorm q B z.1 z.2 hb]
    exact (framedSlice g hEnorm q B z.1).right_inv hy
  obtain ⟨hs, hy, hgap⟩ := family_cutoff_derivative_inverse_gap
    (LeviCivita g) g hD Φ Ψ hΨ hright η hone hsupport p y hder
  refine ⟨hs, hy, by positivity, ?_⟩
  rw [jointBranchPhase_eq_inverse_norm g hEnorm q B p y (hOB hy)]
  have hn := norm_nonneg (Ψ (p, y))
  have hsq := mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg hn hr.le)
  change r ^ 2 / 2 ≤ (1 / 2 : ℝ) * ‖Ψ (p, y)‖ ^ 2
  nlinarith

#check @originalCutoff_derivative_phase_gap
#print axioms originalCutoff_derivative_phase_gap

end IndexTheory.SpinCIndex.ProFramedPhaseGapConsumer
