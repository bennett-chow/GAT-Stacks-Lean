import IndexTheory.Index.MetricCovectorFiniteFrame4
import IndexTheory.Index.CoulombPrincipalSymbol4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricCovectorFrameCoordinates4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  MetricCovectorFiniteFrame4 CoulombPrincipalSymbol4
  Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4 HermitianSectionChartL2
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

/-- The constructed metric covector frame has the exact standard real
coordinates, with the outer cutoff as its only scalar factor. -/
theorem cutoffFrame_coordinates (b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b)) (j : Fin 4) (x : M) :
    covectorCoordinates g x (Q.coframe (Q.indexAt b) x) (cutoffFrameForm Q b η hη j x) =
      η x • EuclideanSpace.single j 1 := by
  ext k
  rw [covectorCoordinates_apply]
  change η x * (((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g)
    (((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single k 1))) j = η x * (EuclideanSpace.single j (1:ℝ)) k
  rw [ContinuousLinearEquiv.apply_symm_apply]
  by_cases hjk : j=k
  · subst k
    rfl
  · simp [hjk,Ne.symm hjk]

omit Q in
/-- The actual compatible spin metric frames themselves form a smooth real
metric coframe cover. This supplies the aligned input frame internally. -/
abbrev spinMetricCover (C : SpinCCocycle4 I M ι)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i)) : MetricCoframeCover g ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coframe := q
  contMDiffOn_inverse := hq

end IndexTheory.Index.MetricCovectorFrameCoordinates4
#print axioms IndexTheory.Index.MetricCovectorFrameCoordinates4.cutoffFrame_coordinates
#lint- only unusedArguments simpNF synTaut
