import SpinCIndex.evidence.ProLocalFamilyGeometryConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer
import SpinCIndex.evidence.ProFramedAnnulusConsumer

/-! Closed derivative support for the same original local family, including
an arbitrary source parameter. The parameter varies inside topological support;
this is stronger than applying the old fixed-source statement slice by slice. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseGapConsumer
open IndexTheory.SpinCIndex.ProFramedAnnulusConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalFamilyGeometryConsumer
open IndexTheory.SpinCIndex.ProCutoffAnnulusConsumer
namespace IndexTheory.SpinCIndex.ProLocalSourceSupportConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

/-- Closed derivative-annulus support with an arbitrary additional source
parameter. Joint support is controlled, not just each fixed-parameter slice. -/
theorem localFamily_source_amplitude_tsupport_annulus
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    {S G : Type*} [TopologicalSpace S] [Zero G]
    (f : (d.centerDomain × S) × M → G)
    (hf : ∀ z, f z ≠ 0 →
      laplacian (LeviCivita g) g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 ∨
        gradientFun g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0) :
    tsupport f ⊆ {z | ∃ v ∈ Metric.closedBall (0 : Model4) (2 * d.radius),
      d.radius ≤ ‖v‖ ∧ z.2 = framedSlice g hEnorm q B z.1.1 v} := by
  let D : Set ((d.centerDomain × S) × M) :=
    {z | ((z.1.1 : M), z.2) ∈ d.outputDomain}
  let Φ : (d.centerDomain × S) × Model4 → M :=
    fun z => framedSlice g hEnorm q B z.1.1 z.2
  let Ψ : (d.centerDomain × S) × M → Model4 :=
    fun z => (framedBranchInverse g hEnorm q B ((z.1.1 : M), z.2)).2
  have hD : IsOpen D := d.outputDomain.isOpen.preimage
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have hm : MapsTo
      (fun z : (d.centerDomain × S) × Model4 => ((z.1.1 : M), z.2))
      (univ ×ˢ Metric.ball (0 : Model4) (4 * d.radius))
      ((d.centerDomain : Set M) ×ˢ Metric.ball (0 : Model4) (4 * d.radius)) := by
    intro z hz
    exact ⟨z.1.1.property, hz.2⟩
  have hΦ : ContinuousOn Φ (univ ×ˢ Metric.ball (0 : Model4) (4 * d.radius)) := by
    simpa only [Φ, Function.comp_apply] using d.forward_smooth.continuousOn.comp'
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd).continuousOn) hm
  have hΨ : ContinuousOn Ψ D :=
    (continuous_snd.comp_continuousOn (localFamily_inverse_smooth d).continuousOn).comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd).continuousOn) (fun _ hz => hz)
  have hl : ∀ (p : d.centerDomain × S) v,
      v ∈ Metric.ball (0 : Model4) (4 * d.radius) → Ψ (p, Φ (p, v)) = v := by
    intro p v hv
    exact congrArg Prod.snd
      (localFamily_inverse_left d (x := ((p.1 : M), v)) ⟨p.1.property, hv⟩)
  have hright : ∀ z ∈ D, Φ (z.1, Ψ z) = z.2 := by
    intro z hz
    have hb := d.output_branch hz
    have hy : z.2 ∈ (framedSlice g hEnorm q B z.1.1).target := by
      rw [framedSlice, exponentialChartInFrame_target]
      exact hb
    change framedSlice g hEnorm q B z.1.1
      (framedBranchInverse g hEnorm q B ((z.1.1 : M), z.2)).2 = z.2
    rw [← framedSlice_inverse g hEnorm q B z.1.1 z.2 hb]
    exact (framedSlice g hEnorm q B z.1.1).right_inv hy
  have hs : tsupport (fun z : (d.centerDomain × S) × M => d.cutoff (z.1.1, z.2)) ⊆
      {z | (z.1.1, z.2) ∈ tsupport d.cutoff} :=
    tsupport_comp_subset_preimage d.cutoff
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact family_cutoff_amplitude_tsupport_annulus (LeviCivita g) g d.radius_pos
    hD Φ Ψ hΦ hΨ hright hl (fun z => d.cutoff (z.1.1, z.2))
    (fun p => d.cutoff_one p.1) (fun _ hz => d.cutoff_domain (hs hz))
    (fun _ hz => d.cutoff_outer (hs hz)) f hf

/-- The same original branch energy is bounded below on the entire JOINT
closed support, uniformly in the additional source parameter. -/
theorem localFamily_source_amplitude_tsupport_phase_gap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    {S G : Type*} [TopologicalSpace S] [Zero G]
    (f : (d.centerDomain × S) × M → G)
    (hf : ∀ z, f z ≠ 0 →
      laplacian (LeviCivita g) g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 ∨
        gradientFun g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0) :
    ∀ z ∈ tsupport f, ((z.1.1 : M), z.2) ∈ d.outputDomain ∧
      d.radius ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((z.1.1 : M), z.2) := by
  intro z hz
  obtain ⟨v, hv, hgap, he⟩ := localFamily_source_amplitude_tsupport_annulus d f hf hz
  have hv4 : v ∈ Metric.ball (0 : Model4) (4 * d.radius) :=
    Metric.closedBall_subset_ball (by linarith [d.radius_pos]) hv
  have hy : ((z.1.1 : M), z.2) ∈ d.outputDomain := by
    rw [he]
    exact (d.inverse_left (z.1.1, ⟨v, hv4⟩)).choose
  refine ⟨hy, ?_⟩
  rw [jointBranchPhase_eq_inverse_norm g hEnorm q B z.1.1 z.2 (d.output_branch hy)]
  have hl := localFamily_inverse_left d (x := ((z.1.1 : M), v)) ⟨z.1.1.property, hv4⟩
  have hi : (framedBranchInverse g hEnorm q B ((z.1.1 : M), z.2)).2 = v := by
    rw [he]
    exact congrArg Prod.snd hl
  rw [hi]
  have hsq := mul_nonneg (sub_nonneg.mpr hgap)
    (add_nonneg (norm_nonneg v) d.radius_pos.le)
  nlinarith

#check @localFamily_source_amplitude_tsupport_annulus
#print axioms localFamily_source_amplitude_tsupport_annulus
#check @localFamily_source_amplitude_tsupport_phase_gap
#print axioms localFamily_source_amplitude_tsupport_phase_gap

end IndexTheory.SpinCIndex.ProLocalSourceSupportConsumer
