import IndexTheory.Index.IrreducibleQuotientManifold
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.IrreducibleAtlasRepresentatives
open Set Topology
open scoped Manifold
open RegularFiberQuotientPatch PositivePhaseChartData IrreducibleQuotientManifold
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
  {act : MulAction Circle (equationFiber f g η)} {k : ℤ}
  {q : IrreducibleQuotientLocus.locus u act}

/-- The inverse of the common-model quotient chart is exactly the orbit of the
original regular-fiber parametrization, with no replacement representatives. -/
theorem fixedChart_inverse_representative (w : Witness act k q)
    (v : PositivePhaseFixedModel.domain w.data k w.index_eq η) :
    w.fixedChart.symm v.val=
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
        (parameterSlice w.data η ⟨(PositivePhaseFixedModel.coordinates w.data k w.index_eq).symm v.val,
          v.property⟩).val := by
  rw [Witness.fixedChart,FixedQuotientAtlas.chart_symm_apply]
  exact w.spec.2.2.2 ⟨_,v.property⟩

/-- Restriction to a locus containing the entire chart source does not shrink
the genuine parameter domain. -/
private theorem subtypeRestr_target_eq {Q H : Type*} [TopologicalSpace Q] [TopologicalSpace H]
    {U : TopologicalSpace.Opens Q} (hU : Nonempty U) (e : OpenPartialHomeomorph Q H)
    (he : e.source ⊆ U) : (e.subtypeRestr hU).target=e.target := by
  apply Subset.antisymm (e.subtypeRestr_target_subset hU)
  intro v hv
  refine ⟨hv,?_⟩
  change e.symm v ∈ (U.openPartialHomeomorphSubtypeCoe hU).target
  rw [U.openPartialHomeomorphSubtypeCoe_target]
  exact he (e.map_target hv)

/-- The preferred chart is the restriction of the same original chart witness. -/
theorem preferred_chart_eq
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q)
    (q : openLocus (u := u) act hc) :
    @chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ (openLocus (u := u) act hc) _
      (IrreducibleQuotientManifold.chartedSpace act hc k w) q=
      (w q).fixedChart.subtypeRestr (s := openLocus (u := u) act hc) ⟨q⟩ := rfl

/-- Preferred-chart targets are exactly the proved open Euclidean fiber domains. -/
theorem preferred_chart_target
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q)
    (q : openLocus (u := u) act hc) :
    (@chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ (openLocus (u := u) act hc) _
      (IrreducibleQuotientManifold.chartedSpace act hc k w) q).target=
      PositivePhaseFixedModel.domain (w q).data k (w q).index_eq η := by
  rw [preferred_chart_eq,subtypeRestr_target_eq ⟨q⟩ _ (w q).fixedChart_source_subset]
  exact (w q).fixedChart_target

/-- The assembled chart inverse still represents the literal original orbit. -/
theorem preferred_chart_inverse_representative
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q)
    (q : openLocus (u := u) act hc)
    (v : PositivePhaseFixedModel.domain (w q).data k (w q).index_eq η) :
    ((@chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ (openLocus (u := u) act hc) _
      (IrreducibleQuotientManifold.chartedSpace act hc k w) q).symm v.val).val=
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
        (parameterSlice (w q).data η
          ⟨(PositivePhaseFixedModel.coordinates (w q).data k (w q).index_eq).symm v.val,
            v.property⟩).val := by
  rw [preferred_chart_eq]
  have hv : v.val ∈ ((w q).fixedChart.subtypeRestr (s := openLocus (u := u) act hc) ⟨q⟩).target := by
    rw [subtypeRestr_target_eq ⟨q⟩ _ (w q).fixedChart_source_subset,(w q).fixedChart_target]
    exact v.property
  exact ((w q).fixedChart.subtypeRestr_symm_apply ⟨q⟩ hv).trans
    (fixedChart_inverse_representative (w q) v)

end IndexTheory.Index.IrreducibleAtlasRepresentatives
#lint- only unusedArguments simpNF synTaut
