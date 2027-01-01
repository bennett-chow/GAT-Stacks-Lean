import SpinCIndex.evidence.ProFramedPhaseGapConsumer
import SpinCIndex.evidence.ProCutoffAnnulusConsumer

/-! Closed derivative-amplitude support has a uniform positive gap for the
SAME original branch energy. This includes limit points of nonzero amplitudes. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProCutoffAnnulusConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFramedAnnulusConsumer

variable {E H M G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [Zero G]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)

/-- A derivative amplitude's entire CLOSED support stays in the SAME chart
and has original branch energy at least r²/2. Compact coordinate fibers make
the annulus image closed even though the center domain is open. -/
theorem originalCutoff_amplitude_tsupport_phase_gap
    (S : TopologicalSpace.Opens M) {r : ℝ} (hr : 0 < r)
    (O : TopologicalSpace.Opens (M × M)) (hOB : (O : Set (M × M)) ⊆ B.dom)
    (hF : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞
      (framedExponential g hEnorm q) ((S : Set M) ×ˢ Metric.ball (0 : E) (4 * r)))
    (hR : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞
      (framedBranchInverse g hEnorm q B) O)
    (hFD : MapsTo (framedExponential g hEnorm q)
      ((S : Set M) ×ˢ Metric.ball (0 : E) (4 * r)) O)
    (hleft : LeftInvOn (framedBranchInverse g hEnorm q B) (framedExponential g hEnorm q)
      ((S : Set M) ×ˢ Metric.ball (0 : E) (4 * r)))
    (η : S × M → ℝ)
    (hone : ∀ (p : S) v, v ∈ Metric.closedBall (0 : E) r →
      η (p, framedSlice g hEnorm q B p v) = 1)
    (hsupport : tsupport η ⊆ {z | ((z.1 : M), z.2) ∈ O})
    (houter : tsupport η ⊆ {z | ∃ v ∈ Metric.closedBall (0 : E) (2 * r),
      z.2 = framedSlice g hEnorm q B z.1 v})
    (f : S × M → G)
    (hf : ∀ z, f z ≠ 0 → laplacian (LeviCivita g) g (fun x => η (z.1, x)) z.2 ≠ 0 ∨
      gradientFun g (fun x => η (z.1, x)) z.2 ≠ 0) :
    ∀ z ∈ tsupport f, ((z.1 : M), z.2) ∈ O ∧
      r ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((z.1 : M), z.2) := by
  let D : Set (S × M) := {z | ((z.1 : M), z.2) ∈ O}
  let Φ : S × E → M := fun z => framedSlice g hEnorm q B z.1 z.2
  let Ψ : S × M → E := fun z => (framedBranchInverse g hEnorm q B ((z.1 : M), z.2)).2
  have hD : IsOpen D := O.isOpen.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hΦ : ContinuousOn Φ (univ ×ˢ Metric.ball (0 : E) (4 * r)) :=
    (continuous_snd.comp_continuousOn hF.continuousOn).comp
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn)
      (fun z hz => ⟨z.1.property, hz.2⟩)
  have hΨ : ContinuousOn Ψ D :=
    (continuous_snd.comp_continuousOn hR.continuousOn).comp
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn)
      (fun _ hz => hz)
  have hl : ∀ (p : S) v, v ∈ Metric.ball (0 : E) (4 * r) → Ψ (p, Φ (p, v)) = v := by
    intro p v hv
    exact congrArg Prod.snd (@hleft ((p : M), v) ⟨p.property, hv⟩)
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
  have ha := family_cutoff_amplitude_tsupport_annulus (LeviCivita g) g hr
    hD Φ Ψ hΦ hΨ hright hl η hone hsupport houter f hf
  intro z hz
  obtain ⟨v, hv, hgap, he⟩ := ha hz
  have hv4 : v ∈ Metric.ball (0 : E) (4 * r) :=
    Metric.closedBall_subset_ball (by linarith) hv
  have hy : ((z.1 : M), z.2) ∈ O := by
    rw [he]
    exact @hFD ((z.1 : M), v) ⟨z.1.property, hv4⟩
  refine ⟨hy, ?_⟩
  rw [jointBranchPhase_eq_inverse_norm g hEnorm q B z.1 z.2 (hOB hy)]
  change r ^ 2 / 2 ≤ (1 / 2 : ℝ) * ‖Ψ z‖ ^ 2
  have hinv : Ψ z = v := by
    obtain ⟨p, y⟩ := z
    change y = Φ (p, v) at he
    rw [show (p, y) = (p, Φ (p, v)) from congrArg (fun y => (p, y)) he]
    exact hl p v hv4
  rw [hinv]
  have hsq := mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg (norm_nonneg v) hr.le)
  nlinarith

#check @originalCutoff_amplitude_tsupport_phase_gap
#print axioms originalCutoff_amplitude_tsupport_phase_gap

end IndexTheory.SpinCIndex.ProFramedAnnulusConsumer
