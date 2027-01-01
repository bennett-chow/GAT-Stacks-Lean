import SpinCIndex.evidence.ProFramedDensityConsumer

/-! Exact slice domains of the SAME framed joint exponential branch.
These identities let the joint spinor frame be restricted to the actual
partial diffeomorphisms used by the fixed-center transport and jet theorems. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFramedSliceConsumer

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

/-- The target of the retained restricted slice is exactly the corresponding
fiber of the joint output domain. Both directions use the SAME exponential. -/
theorem framedSlice_restrict_target {S : Set M} {r : ℝ} {O : Set (M × M)}
    (hsrc : MapsTo (originalFrameInverse g q)
      (S ×ˢ Metric.ball (0 : E) r) B.hom.source)
    (himage : O = framedExponential g hEnorm q '' (S ×ˢ Metric.ball (0 : E) r))
    {p : M} (hp : p ∈ S) :
    (restrictChart (framedSlice g hEnorm q B p) (Metric.ball (0 : E) r)
      Metric.isOpen_ball).target = {y | (p, y) ∈ O} := by
  let Φ := restrictChart (framedSlice g hEnorm q B p) (Metric.ball (0 : E) r)
    Metric.isOpen_ball
  have hsource : Φ.source = Metric.ball (0 : E) r :=
    framedSlice_restrict_source g hEnorm q B p (fun v hv => hsrc ⟨hp, hv⟩)
  ext y
  constructor
  · intro hy
    have hv := Φ.map_target hy
    rw [hsource] at hv
    change (p, y) ∈ O
    rw [himage]
    refine ⟨(p, Φ.symm y), ⟨hp, hv⟩, ?_⟩
    apply Prod.ext
    · rfl
    · exact Φ.right_inv hy
  · intro hy
    change (p, y) ∈ O at hy
    rw [himage] at hy
    obtain ⟨⟨p', v⟩, ⟨hp', hv⟩, he⟩ := hy
    have he₁ : p' = p := congrArg Prod.fst he
    subst p'
    have he₂ : Φ v = y := congrArg Prod.snd he
    rw [← he₂]
    apply Φ.map_source
    rwa [hsource]

/-- Restriction keeps the actual chart's total forward map and its original
center. This equality also transfers the previously proved radial gauge. -/
theorem framedSlice_restrict_apply (p : M) (r : ℝ) :
    (restrictChart (framedSlice g hEnorm q B p) (Metric.ball (0 : E) r)
      Metric.isOpen_ball : E → M) =
      fun v => (framedExponential g hEnorm q (p, v)).2 := rfl

/-- The original center is retained even as a total map identity. -/
theorem framedSlice_restrict_zero (p : M) (r : ℝ) :
    restrictChart (framedSlice g hEnorm q B p) (Metric.ball (0 : E) r)
      Metric.isOpen_ball 0 = p := by
  exact congrArg Prod.snd (framedExponential_zero g hEnorm q p)

#check @framedSlice_restrict_target
#print axioms framedSlice_restrict_target
#check @framedSlice_restrict_apply
#print axioms framedSlice_restrict_apply
#check @framedSlice_restrict_zero
#print axioms framedSlice_restrict_zero

end IndexTheory.SpinCIndex.ProFramedSliceConsumer
