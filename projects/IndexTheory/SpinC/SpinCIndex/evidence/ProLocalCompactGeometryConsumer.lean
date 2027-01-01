import SpinCIndex.evidence.ProLocalFamilyGeometryConsumer

/-! Compact ranges for the same original cutoff and phase family. -/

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
namespace IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer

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

/-- A compact center subset lifts compactly into the SAME retained open
center manifold; its values are unchanged. -/
theorem localFamily_compact_center_lift
    (d : OriginalLocalSpinorData g hEnorm q B A i) {K : Set M}
    (hK : IsCompact K) (hKS : K ⊆ d.centerDomain) :
    IsCompact {p : d.centerDomain | (p : M) ∈ K} := by
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hK
    (by simpa only [Subtype.range_coe] using hKS)

/-- The actual closed two-radius forward family over compact centers is
compact and lies inside the retained output domain. The larger four-radius
margin is used here; pointwise radii would not suffice. -/
theorem localFamily_compact_cutoff_range
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    {K : Set d.centerDomain} (hK : IsCompact K) :
    let T := (fun z : d.centerDomain × Model4 => (z.1, framedSlice g hEnorm q B z.1 z.2)) ''
      (K ×ˢ Metric.closedBall (0 : Model4) (2 * d.radius))
    IsCompact T ∧ T ⊆ {z | ((z.1 : M), z.2) ∈ d.outputDomain} ∧
      ∀ z : d.centerDomain × M, z.1 ∈ K → z ∈ tsupport d.cutoff → z ∈ T := by
  let U := Metric.ball (0 : Model4) (4 * d.radius)
  have hsmall : Metric.closedBall (0 : Model4) (2 * d.radius) ⊆ U :=
    Metric.closedBall_subset_ball (by linarith [d.radius_pos])
  have hp : Continuous (fun z : d.centerDomain × Model4 => ((z.1 : M), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun z : d.centerDomain × Model4 => ((z.1 : M), z.2))
      (K ×ˢ Metric.closedBall 0 (2 * d.radius))
      ((d.centerDomain : Set M) ×ˢ Metric.ball 0 (4 * d.radius)) := by
    intro z hz
    exact ⟨z.1.property, hsmall hz.2⟩
  have hΦs : ContinuousOn (fun z : d.centerDomain × Model4 =>
      framedSlice g hEnorm q B z.1 z.2) (K ×ˢ Metric.closedBall 0 (2 * d.radius)) := by
    with_reducible
      exact d.forward_smooth.continuousOn.comp' hp.continuousOn hm
  have hΦ : ContinuousOn (fun z : d.centerDomain × Model4 =>
      (z.1, framedSlice g hEnorm q B z.1 z.2)) (K ×ˢ Metric.closedBall 0 (2 * d.radius)) :=
    continuous_fst.continuousOn.prodMk hΦs
  refine ⟨(hK.prod (isCompact_closedBall 0 (2 * d.radius))).image_of_continuousOn hΦ, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    exact (d.inverse_left (w.1, ⟨w.2, hsmall hw.2⟩)).choose
  · intro z hz hs
    obtain ⟨v, hv, he⟩ := d.cutoff_outer hs
    exact ⟨(z.1, v), ⟨hz, hv⟩, Prod.ext rfl he.symm⟩

/-- The actual branch phase is smooth on this package's original output
domain; the conclusion follows from its retained inverse, not a new phase. -/
theorem localFamily_phase_smooth (d : OriginalLocalSpinorData g hEnorm q B A i) :
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (jointBranchPhase g hEnorm B) d.outputDomain :=
  jointBranchPhase_contMDiffOn g hEnorm q B d.output_branch (localFamily_inverse_smooth d)

/-- The SAME phase is nonnegative throughout the retained output domain. -/
theorem localFamily_phase_nonneg (d : OriginalLocalSpinorData g hEnorm q B A i)
    {p y : M} (h : (p, y) ∈ d.outputDomain) : 0 ≤ jointBranchPhase g hEnorm B (p, y) := by
  rw [jointBranchPhase_eq_inverse_norm g hEnorm q B p y (d.output_branch h)]
  positivity

#check @localFamily_compact_center_lift
#print axioms localFamily_compact_center_lift
#check @localFamily_compact_cutoff_range
#print axioms localFamily_compact_cutoff_range
#check @localFamily_phase_smooth
#print axioms localFamily_phase_smooth
#check @localFamily_phase_nonneg
#print axioms localFamily_phase_nonneg

end IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer
