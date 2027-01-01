import Continuation.SignatureHodgeDuhamel.All

/-! A strong solution with zero forcing is the actual heat orbit. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis
open Set
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : ℝ → (tensorL2AlternatingProjection g 2).range) {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, u s ∈ (hodgeLaplacianTwoFormL2 g).domain)
    (he : ∀ s, ∀ hs : s ∈ Ioo 0 t, HasDerivAt u (-hodgeLaplacianTwoFormL2 g ⟨u s, hd s hs⟩) s) :
    u t = twoFormHeatSemigroup g o t (u 0) := by
  have h := eq_twoFormHeatSemigroup_add_integral_of_hasDerivAt g o (F := fun _ => 0)
    ht hu continuousOn_const hd (fun s hs => by simpa only [add_zero] using he s hs)
  simpa using h
