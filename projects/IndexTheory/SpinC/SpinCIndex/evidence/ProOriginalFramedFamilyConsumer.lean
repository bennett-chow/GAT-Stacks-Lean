import SpinCIndex.evidence.ProOriginalCoordinateFamilyConsumer
import SpinCIndex.evidence.ProFramedParameterConsumer
import SpinCIndex.evidence.ProFramedSliceConsumer

/-! One actual framed exponential/density family and BOTH original chiral
coframe families with their retained coordinate jets. The smooth original
connections remain explicit upstream inputs. No compact cover or cutoff
estimate is asserted by this local construction. -/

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
namespace IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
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

/-- Construct both original chiral frame/jet families over ONE actual joint
exponential branch, with its SAME normalized density, inverse and common radius.
The two frames use the same center, original cocycle chart and output domain. -/
theorem originalFramedSpinorFamily_exists
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (i : ι) (hci : c ∈ C.baseSet i)
    (hq : ∀ w : Model4, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M))
      (C.baseSet i)) :
    let Φ : M → Model4 → M := fun p => framedSlice g hEnorm q B p
    let J : M → Model4 → ℝ := fun p v => framedDensity g hEnorm q B (p, v)
    ∃ S : TopologicalSpace.Opens M, c ∈ S ∧ (S : Set M) ⊆ C.baseSet i ∧
      ∃ r : ℝ, 0 < r ∧ ∃ O : TopologicalSpace.Opens (M × M), (c, c) ∈ O ∧
        (O : Set (M × M)) ⊆ B.dom ∧
        MapsTo (originalFrameInverse g q)
          ((S : Set M) ×ˢ Metric.closedBall (0 : Model4) (4 * r)) B.hom.source ∧
        let U : TopologicalSpace.Opens Model4 := ⟨Metric.ball 0 (4 * r), Metric.isOpen_ball⟩
        let χ : M → PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞ := fun p =>
          restrictChart (framedSlice g hEnorm q B p) (Metric.ball 0 (4 * r)) Metric.isOpen_ball
        StarConvex ℝ 0 (U : Set Model4) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
          ((S : Set M) ×ˢ (U : Set Model4)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J)
          ((S : Set M) ×ˢ (U : Set Model4)) ∧
        (∀ z ∈ (S : Set M) ×ˢ (U : Set Model4), 0 < J z.1 z.2) ∧
        (∀ p ∈ S, Φ p 0 = p ∧ J p 0 = 1) ∧
        ∃ Ψ : O → S × U, ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ ∧
          (∀ z : O, (((Ψ z).1 : M), ((Ψ z).2 : Model4)) = framedBranchInverse g hEnorm q B z) ∧
          (∀ z : O, ((Ψ z).1 : M) = (z : M × M).1 ∧
            Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2) ∧
          (∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ O,
            Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a) ∧
          OriginalPositiveCoordinateFamilyStatement A S U Φ χ i O ∧
          OriginalNegativeCoordinateFamilyStatement A S U Φ χ i O := by
  obtain ⟨S, hcS, hSi, r, hr, O, hcO, hOB, hXi, hU, hΦ, hJ, hJpos, hzero,
      Ψ, hΨ, hΨeq, hΨright, hΨleft⟩ :=
    originalFramedOpenParameter_exists g hEnorm q B (C.isOpen_baseSet i) hci hq
  let U : TopologicalSpace.Opens Model4 := ⟨Metric.ball 0 (4 * r), Metric.isOpen_ball⟩
  let χ : M → PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞ := fun p =>
    restrictChart (framedSlice g hEnorm q B p) (Metric.ball 0 (4 * r)) Metric.isOpen_ball
  have h₀ : (0 : Model4) ∈ U := Metric.mem_ball_self (by positivity)
  have hχsource (p : S) : (χ p).source = (U : Set Model4) :=
    framedSlice_restrict_source g hEnorm q B p
      (fun v hv => hXi ⟨p.property, Metric.ball_subset_closedBall hv⟩)
  have hχmap (p : S) : (χ p : Model4 → M) = framedSlice g hEnorm q B p := rfl
  refine ⟨S, hcS, hSi, r, hr, O, hcO, hOB, hXi, hU, hΦ, hJ, hJpos, hzero,
    Ψ, hΨ, hΨeq, hΨright, hΨleft, ?_, ?_⟩
  · exact originalPositiveCoordinateFamily_exists A hcovp S U hU h₀
      (fun p => framedSlice g hEnorm q B p) hΦ (fun p hp => (hzero p hp).1)
      i hSi O Ψ hΨ (fun z => (hΨright z).2) (fun z => (hΨright z).1)
      hΨleft χ hχsource hχmap
  · exact originalNegativeCoordinateFamily_exists A hcovn S U hU h₀
      (fun p => framedSlice g hEnorm q B p) hΦ (fun p hp => (hzero p hp).1)
      i hSi O Ψ hΨ (fun z => (hΨright z).2) (fun z => (hΨright z).1)
      hΨleft χ hχsource hχmap

#check @originalFramedSpinorFamily_exists
#print axioms originalFramedSpinorFamily_exists

end IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
