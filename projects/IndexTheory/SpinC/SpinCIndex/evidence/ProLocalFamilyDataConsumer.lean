import SpinCIndex.evidence.ProOriginalLocalFamilyConsumer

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
namespace IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer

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

/-- One retained local geometric package. Every map is tied to the SAME
original branch/frame, and both chiral existential witnesses retain all their
joint evaluation, canonical center, parallel, gauge and actual jet laws. -/
structure OriginalLocalSpinorData (i : ι) where
  centerDomain : TopologicalSpace.Opens M
  center_mem : c ∈ centerDomain
  center_chart : (centerDomain : Set M) ⊆ C.baseSet i
  radius : ℝ
  radius_pos : 0 < radius
  outputDomain : TopologicalSpace.Opens (M × M)
  center_pair_mem : (c, c) ∈ outputDomain
  output_branch : (outputDomain : Set (M × M)) ⊆ B.dom
  closed_margin : MapsTo (originalFrameInverse g q)
    ((centerDomain : Set M) ×ˢ Metric.closedBall (0 : Model4) (4 * radius)) B.hom.source
  source_star : StarConvex ℝ 0 (Metric.ball (0 : Model4) (4 * radius))
  forward_smooth : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞
    (fun z : M × Model4 => framedSlice g hEnorm q B z.1 z.2)
    ((centerDomain : Set M) ×ˢ Metric.ball (0 : Model4) (4 * radius))
  density_smooth : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞
    (framedDensity g hEnorm q B)
    ((centerDomain : Set M) ×ˢ Metric.ball (0 : Model4) (4 * radius))
  density_positive : ∀ z ∈ (centerDomain : Set M) ×ˢ Metric.ball (0 : Model4) (4 * radius),
    0 < framedDensity g hEnorm q B z
  center_laws : ∀ p ∈ centerDomain,
    framedSlice g hEnorm q B p 0 = p ∧ framedDensity g hEnorm q B (p, 0) = 1
  inverse : outputDomain → centerDomain ×
    (⟨Metric.ball (0 : Model4) (4 * radius), Metric.isOpen_ball⟩ : TopologicalSpace.Opens Model4)
  inverse_smooth : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ inverse
  inverse_eq : ∀ z : outputDomain,
    (((inverse z).1 : M), ((inverse z).2 : Model4)) = framedBranchInverse g hEnorm q B z
  inverse_right : ∀ z : outputDomain, ((inverse z).1 : M) = (z : M × M).1 ∧
    framedSlice g hEnorm q B (inverse z).1 (inverse z).2 = (z : M × M).2
  inverse_left : ∀ a : centerDomain ×
      (⟨Metric.ball (0 : Model4) (4 * radius), Metric.isOpen_ball⟩ : TopologicalSpace.Opens Model4),
    ∃ h : ((a.1 : M), framedSlice g hEnorm q B a.1 a.2) ∈ outputDomain,
      inverse ⟨((a.1 : M), framedSlice g hEnorm q B a.1 a.2), h⟩ = a
  positive : OriginalPositiveCoordinateFamilyStatement A centerDomain
    ⟨Metric.ball (0 : Model4) (4 * radius), Metric.isOpen_ball⟩
    (fun p => framedSlice g hEnorm q B p)
    (fun p => restrictChart (framedSlice g hEnorm q B p)
      (Metric.ball (0 : Model4) (4 * radius)) Metric.isOpen_ball) i outputDomain
  negative : OriginalNegativeCoordinateFamilyStatement A centerDomain
    ⟨Metric.ball (0 : Model4) (4 * radius), Metric.isOpen_ball⟩
    (fun p => framedSlice g hEnorm q B p)
    (fun p => restrictChart (framedSlice g hEnorm q B p)
      (Metric.ball (0 : Model4) (4 * radius)) Metric.isOpen_ball) i outputDomain
  cutoff : centerDomain × M → ℝ
  cutoff_range : ∀ z, 0 ≤ cutoff z ∧ cutoff z ≤ 1
  cutoff_smooth : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ cutoff
  cutoff_one : ∀ (p : centerDomain) v, v ∈ Metric.closedBall (0 : Model4) radius →
    cutoff (p, framedSlice g hEnorm q B p v) = 1
  cutoff_outer : tsupport cutoff ⊆ {z | ∃ v ∈ Metric.closedBall (0 : Model4) (2 * radius),
    z.2 = framedSlice g hEnorm q B z.1 v}
  cutoff_domain : tsupport cutoff ⊆ {z | ((z.1 : M), z.2) ∈ outputDomain}

/-- Construct the entire package from the original local producer. Its fields
are PROVED together; the required frame, cutoff or heat conclusions are not
new primary hypotheses of an index theorem. -/
theorem originalLocalSpinorData_nonempty
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (i : ι) (hci : c ∈ C.baseSet i)
    (hq : ∀ w : Model4, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M))
      (C.baseSet i)) :
    Nonempty (OriginalLocalSpinorData g hEnorm q B A i) := by
  obtain ⟨S, hcS, hSi, r, hr, O, hcO, hOB, hXi, hU, hΦ, hJ, hJpos, hzero,
      Ψ, hΨ, hΨeq, hΨright, hΨleft, hp, hn, η, hηrange, hηsmooth, hηone, hηsupport, hηO⟩ :=
    originalLocalSpinorFamily_exists g hEnorm q B A hcovp hcovn i hci hq
  exact ⟨{
    centerDomain := S, center_mem := hcS, center_chart := hSi
    radius := r, radius_pos := hr, outputDomain := O, center_pair_mem := hcO
    output_branch := hOB, closed_margin := hXi, source_star := hU
    forward_smooth := hΦ, density_smooth := hJ, density_positive := hJpos
    center_laws := hzero, inverse := Ψ, inverse_smooth := hΨ, inverse_eq := hΨeq
    inverse_right := hΨright, inverse_left := hΨleft
    positive := hp, negative := hn
    cutoff := η, cutoff_range := hηrange, cutoff_smooth := hηsmooth
    cutoff_one := hηone, cutoff_outer := hηsupport, cutoff_domain := hηO }⟩

#check @OriginalLocalSpinorData
#print OriginalLocalSpinorData
#print axioms OriginalLocalSpinorData
#check @originalLocalSpinorData_nonempty
#print axioms originalLocalSpinorData_nonempty

end IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
