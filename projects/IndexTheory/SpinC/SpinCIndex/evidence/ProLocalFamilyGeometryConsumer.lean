import SpinCIndex.evidence.ProLocalFamilyDataConsumer
import SpinCIndex.evidence.ProFramedAnnulusConsumer

/-! BOTH original chiral frame/jet families and a genuine smooth cutoff on
one actual framed exponential/density family. The same domain, radius, inverse
and original frames are retained. Original smooth connections stay explicit
upstream inputs; compact-cover assembly and uniform estimates remain open. -/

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
namespace IndexTheory.SpinCIndex.ProLocalFamilyGeometryConsumer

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

/-- The retained open inverse gives actual ambient joint inverse smoothness. -/
theorem localFamily_inverse_smooth (d : OriginalLocalSpinorData g hEnorm q B A i) :
    ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞
      (framedBranchInverse g hEnorm q B) d.outputDomain := by
  have hval : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞
      (fun z : d.outputDomain => (((d.inverse z).1 : M), ((d.inverse z).2 : Model4))) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp d.inverse_smooth)).prodMk
      (contMDiff_subtype_val.comp (contMDiff_snd.comp d.inverse_smooth))
  have hR : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞
      (fun z : d.outputDomain => framedBranchInverse g hEnorm q B z) :=
    hval.congr (fun z => (d.inverse_eq z).symm)
  intro z hz
  exact (contMDiffAt_subtype_iff.mp (hR ⟨z, hz⟩)).contMDiffWithinAt

/-- The SAME actual framed forward map lands in the retained output domain. -/
theorem localFamily_forward_mapsTo (d : OriginalLocalSpinorData g hEnorm q B A i) :
    MapsTo (framedExponential g hEnorm q)
      ((d.centerDomain : Set M) ×ˢ Metric.ball (0 : Model4) (4 * d.radius)) d.outputDomain := by
  intro z hz
  exact (d.inverse_left (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)).choose

/-- The ambient inverse left law belongs to the SAME retained package. -/
theorem localFamily_inverse_left (d : OriginalLocalSpinorData g hEnorm q B A i) :
    LeftInvOn (framedBranchInverse g hEnorm q B) (framedExponential g hEnorm q)
      ((d.centerDomain : Set M) ×ˢ Metric.ball (0 : Model4) (4 * d.radius)) := by
  intro z hz
  obtain ⟨h, he⟩ := d.inverse_left (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
  have hv := d.inverse_eq ⟨(z.1, framedSlice g hEnorm q B z.1 z.2), h⟩
  rw [he] at hv
  exact hv.symm

/-- The ambient right law retains both original center and output point. -/
theorem localFamily_inverse_right (d : OriginalLocalSpinorData g hEnorm q B A i) :
    RightInvOn (framedBranchInverse g hEnorm q B) (framedExponential g hEnorm q) d.outputDomain := by
  intro z hz
  rw [← d.inverse_eq ⟨z, hz⟩]
  exact Prod.ext (d.inverse_right ⟨z, hz⟩).1 (d.inverse_right ⟨z, hz⟩).2

/-- The original cutoff in this constructed package has its positive actual
phase gap, with no new inverse, cutoff or derivative-support hypothesis. -/
theorem localFamily_cutoff_derivative_phase_gap
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) (y : M)
    (hder : laplacian (LeviCivita g) g (fun x => d.cutoff (p, x)) y ≠ 0 ∨
      gradientFun g (fun x => d.cutoff (p, x)) y ≠ 0) :
    (p, y) ∈ tsupport d.cutoff ∧ ((p : M), y) ∈ d.outputDomain ∧
      0 < d.radius ^ 2 / 2 ∧
      d.radius ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((p : M), y) :=
  originalCutoff_derivative_phase_gap g hEnorm q B d.centerDomain d.radius_pos
    d.outputDomain d.output_branch (localFamily_inverse_smooth d) d.cutoff
    d.cutoff_one d.cutoff_domain p y hder

/-- The entire closed support of a derivative amplitude has the same gap
for the actual branch energy of this single retained geometric package. -/
theorem localFamily_amplitude_tsupport_phase_gap
    (d : OriginalLocalSpinorData g hEnorm q B A i) {G : Type*} [Zero G]
    (f : d.centerDomain × M → G)
    (hf : ∀ z, f z ≠ 0 →
      laplacian (LeviCivita g) g (fun x => d.cutoff (z.1, x)) z.2 ≠ 0 ∨
        gradientFun g (fun x => d.cutoff (z.1, x)) z.2 ≠ 0) :
    ∀ z ∈ tsupport f, ((z.1 : M), z.2) ∈ d.outputDomain ∧
      d.radius ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((z.1 : M), z.2) :=
  originalCutoff_amplitude_tsupport_phase_gap g hEnorm q B d.centerDomain d.radius_pos
    d.outputDomain d.output_branch (contMDiffOn_fst.prodMk d.forward_smooth)
    (localFamily_inverse_smooth d) (localFamily_forward_mapsTo d) (localFamily_inverse_left d)
    d.cutoff d.cutoff_one d.cutoff_domain d.cutoff_outer f hf

#check @localFamily_inverse_smooth
#print axioms localFamily_inverse_smooth
#check @localFamily_forward_mapsTo
#print axioms localFamily_forward_mapsTo
#check @localFamily_inverse_left
#print axioms localFamily_inverse_left
#check @localFamily_inverse_right
#print axioms localFamily_inverse_right
#check @localFamily_cutoff_derivative_phase_gap
#print axioms localFamily_cutoff_derivative_phase_gap
#check @localFamily_amplitude_tsupport_phase_gap
#print axioms localFamily_amplitude_tsupport_phase_gap

end IndexTheory.SpinCIndex.ProLocalFamilyGeometryConsumer
