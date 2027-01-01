import SpinCIndex.evidence.ProLocalFamilyDataConsumer
import SpinCIndex.evidence.ProCompactCenterConsumer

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
open IndexTheory.SpinCIndex.ProCompactCenterConsumer
namespace IndexTheory.SpinCIndex.ProFiniteLocalFamilyConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

/-- Choose each complete actual local package ONCE and shrink only its
center domain. Finitely many compact closures cover M, retaining both chiral
families, the actual branch, inverse, radius, density, jets and cutoff.
The empty manifold needs neither a distinguished center nor a nonempty cover. -/
theorem exists_finite_originalLocalSpinorFamilies
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (B : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (hq : ∀ i, ∀ w : Model4, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q i p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M))
      (C.baseSet i)) :
    ∃ data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (B c) A (C.indexAt c),
      ∃ V : M → Set M, ∃ centers : Finset M,
        (∀ c, IsOpen (V c) ∧ c ∈ V c ∧
          closure (V c) ⊆ (data c).centerDomain ∧ IsCompact (closure (V c))) ∧
        (∀ x, ∃ c ∈ centers, x ∈ V c) ∧
        (∀ x, ∃ c ∈ centers, x ∈ closure (V c)) := by
  classical
  let data (c : M) : OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (B c) A (C.indexAt c) :=
    Classical.choice (originalLocalSpinorData_nonempty g hEnorm (q (C.indexAt c)) (B c) A
      hcovp hcovn (C.indexAt c) (C.mem_baseSet_at c) (hq (C.indexAt c)))
  obtain ⟨V, centers, hV, hcover, hclosedcover⟩ := exists_finite_compact_center_cover
    (fun c => (data c).centerDomain) (fun c => (data c).center_mem)
  exact ⟨data, V, centers, hV, hcover, hclosedcover⟩

#check @exists_finite_originalLocalSpinorFamilies
#print axioms exists_finite_originalLocalSpinorFamilies

end IndexTheory.SpinCIndex.ProFiniteLocalFamilyConsumer
