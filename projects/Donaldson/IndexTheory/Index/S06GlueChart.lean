import IndexTheory.Index.IrreducibleQuotientManifold
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Tactic.Linter

/-!
# S06 glue, step C: tangent coordinate changes of Codex's witness atlas

On the open irreducible locus with the charted structure of a witness family `w`
(`IrreducibleQuotientManifold.chartedSpace`), the chart at `q` is
`(w q).fixedChart = (w q).chart ≫ coordinates_q`, restricted to the open locus, where
`coordinates_q : (derivative …).ker ≃L[ℝ] EuclideanSpace ℝ (Fin (2k-1).toNat)` are Codex's fixed
linear coordinates. Mathlib's tangent coordinate change from the chart at `x` to the chart at
`p`, at `x`, is therefore the conjugate of the derivative of Codex's quotient chart transition
`(w x).chart.symm.trans (w p).chart` at `(w x).chart x`:

`tangentCoordChange 𝓘 x p x = coordinates_p ∘L d((w x).chart.symm.trans (w p).chart) ∘L coordinates_x⁻¹`.

No chart-source premise is needed: the identity holds for the germ of the composite at the point.
-/
noncomputable section
set_option autoImplicit false

namespace IndexTheory.Index.S06GlueChart
open Set Topology Filter
open scoped Manifold ContDiff
open RegularFiberQuotientPatch IrreducibleQuotientManifold

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [CompleteSpace P] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- **Step C.** The tangent coordinate change of the witness atlas is the conjugated derivative
of Codex's quotient chart transition. -/
theorem tangentCoordChange_eq {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) (k : ℤ)
    (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q) :
    letI := chartedSpace act hc k w
    ∀ [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) 1 (openLocus (u := u) act hc)]
      (x p : openLocus (u := u) act hc),
      tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) x p x =
        ((PositivePhaseFixedModel.coordinates (w p).data k (w p).index_eq :
            (PositivePhaseChartData.derivative f g u (u + (w p).center.val.2)
              (w p).center.val).ker →L[ℝ] EuclideanSpace ℝ (Fin (2 * k - 1).toNat)).comp
          (fderiv ℝ ((w x).chart.symm.trans (w p).chart) ((w x).chart x.val))).comp
          ((PositivePhaseFixedModel.coordinates (w x).data k (w x).index_eq).symm :
            EuclideanSpace ℝ (Fin (2 * k - 1).toNat) →L[ℝ]
              (PositivePhaseChartData.derivative f g u (u + (w x).center.val.2)
                (w x).center.val).ker) := by
  let _ := chartedSpace act hc k w
  intro _ x p
  let cx := PositivePhaseFixedModel.coordinates (w x).data k (w x).index_eq
  let cp := PositivePhaseFixedModel.coordinates (w p).data k (w p).index_eq
  rw [tangentCoordChange_def]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    fderivWithin_univ]
  have hxc : chartAt (EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) x =
      (w x).fixedChart.subtypeRestr (s := openLocus (u := u) act hc) ⟨x⟩ := rfl
  have hpc : chartAt (EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) p =
      (w p).fixedChart.subtypeRestr (s := openLocus (u := u) act hc) ⟨p⟩ := rfl
  rw [hxc, hpc]
  have hpt : (w x).fixedChart.subtypeRestr (s := openLocus (u := u) act hc) ⟨x⟩ x =
      cx ((w x).chart x.val) := rfl
  rw [hpt]
  have hmem : cx ((w x).chart x.val) ∈
      ((w x).fixedChart.subtypeRestr (s := openLocus (u := u) act hc) ⟨x⟩).target :=
    (w x).fixedChart.map_subtype_source ⟨x⟩ (Witness.fixedChart_covers (w x))
  have hev : (⇑((w p).fixedChart.subtypeRestr (s := openLocus (u := u) act hc) ⟨p⟩) ∘
      ⇑((w x).fixedChart.subtypeRestr (s := openLocus (u := u) act hc) ⟨x⟩).symm)
        =ᶠ[𝓝 (cx ((w x).chart x.val))]
      (⇑cp ∘ ⇑((w x).chart.symm.trans (w p).chart)) ∘ ⇑cx.symm := by
    filter_upwards [((w x).fixedChart.subtypeRestr (s := openLocus (u := u) act hc)
      ⟨x⟩).open_target.mem_nhds hmem] with y hy
    exact congrArg (w p).fixedChart ((w x).fixedChart.subtypeRestr_symm_apply ⟨x⟩ hy)
  rw [hev.fderiv_eq, ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.comp_fderiv,
    ContinuousLinearEquiv.symm_apply_apply]

end IndexTheory.Index.S06GlueChart

#lint- only unusedArguments simpNF checkType synTaut
