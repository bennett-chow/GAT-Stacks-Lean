import IndexTheory.Index.CovectorCoordinateNorm4
import IndexTheory.Index.MetricTransitionTransport
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.MetricCoframeJoin4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent CoulombPrincipalSymbol4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι κ : Type*}
  (S : MetricCoframeCover g ι) (T : MetricCoframeCover g κ)

/-- A joint index set for actual frame-transition coefficients only. Neither
original covector section carrier nor either original completion is changed. -/
def joined : MetricCoframeCover g (ι ⊕ κ) where
  baseSet := Sum.elim S.baseSet T.baseSet
  isOpen_baseSet := by intro i; cases i with
    | inl i => exact S.isOpen_baseSet i
    | inr i => exact T.isOpen_baseSet i
  indexAt := fun x => Sum.inl (S.indexAt x)
  mem_baseSet_at := S.mem_baseSet_at
  coframe := Sum.elim S.coframe T.coframe
  contMDiffOn_inverse := by intro i v; cases i with
    | inl i => exact S.contMDiffOn_inverse i v
    | inr i => exact T.contMDiffOn_inverse i v

/-- Exact cross-cover covector coordinates, with source-to-target direction
and the actual original real coefficient convention. -/
theorem transition_coordinates (i : ι) (j : κ) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    (joined S T).realTransition (Sum.inl i) (Sum.inr j) x
      (covectorCoordinates g x (S.coframe i x) α) =
        covectorCoordinates g x (T.coframe j x) α := by
  simp only [MetricCoframeCover.realTransition,joined,Sum.elim_inl,Sum.elim_inr,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,covectorCoordinates,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Smoothness of the actual mixed-cover coefficient map is produced from
both original smooth coframe covers. -/
theorem mixed_transition_contMDiffOn (i : ι) (j : κ) :
    ContMDiffOn I 𝓘(ℝ,R4 →L[ℝ] R4) ∞
      ((joined S T).realTransition (Sum.inl i) (Sum.inr j))
      (S.baseSet i ∩ T.baseSet j) :=
  (joined S T).contMDiffOn_realTransition (Sum.inl i) (Sum.inr j)

end IndexTheory.Index.MetricCoframeJoin4
#print axioms IndexTheory.Index.MetricCoframeJoin4.transition_coordinates
#lint- only unusedArguments simpNF synTaut
