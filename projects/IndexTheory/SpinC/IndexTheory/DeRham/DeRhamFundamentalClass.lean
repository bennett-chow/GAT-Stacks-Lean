import IndexTheory.DeRham.FundamentalClassUniqueness
import IndexTheory.DeRham.TopDegreeFiniteDimension

/-! # The analytic fundamental class in arbitrary positive dimension

On a compact oriented boundaryless manifold, integration on top-degree de Rham cohomology
determines a smooth singular homology class. We construct it using the proved de Rham theorem,
universal coefficients and finite-dimensional duality. No connectedness or separate cohomology
finiteness hypothesis is required. The class has the actual integral as its periods, is uniquely
characterized by those periods, is independent of the auxiliary metric, and changes sign on
orientation reversal. Identification with the local topological orientation class is separate.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}

/-- Top-degree smooth singular cohomology of a compact oriented manifold is finite-dimensional. -/
theorem smoothSingularCohomology_top_finiteDimensional (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) :
    FiniteDimensional ℝ (smoothSingularCohomology I M (n + 1)) := by
  let := deRhamCohomology_top_finiteDimensional g o
  exact (deRhamEquiv I (n + 1)).finiteDimensional

/-- Top-degree smooth singular homology of a compact oriented manifold is finite-dimensional. -/
theorem smoothSingularHomology_top_finiteDimensional (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) :
    FiniteDimensional ℝ (smoothSingularHomology I M (n + 1)) := by
  let := smoothSingularCohomology_top_finiteDimensional g o
  have hdual := (kroneckerPairingEquiv I M (n + 1)).finiteDimensional
  exact (Module.finite_dual_iff ℝ).mp hdual

/-- The smooth singular homology class representing integration of top-degree forms. -/
def deRhamTopFundamentalClass (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) : smoothSingularHomology I M (n + 1) :=
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; omega)
  letI := smoothSingularHomology_top_finiteDimensional g o
  (Module.evalEquiv ℝ (smoothSingularHomology I M (n + 1))).symm
    ((integralDeRham g o ∘ₗ (deRhamEquiv I (n + 1)).symm.toLinearMap) ∘ₗ
      (kroneckerPairingEquiv I M (n + 1)).symm.toLinearMap)

variable [Nontrivial E]

/-- The period of a closed top-degree form on the analytic fundamental class is its integral. -/
theorem kroneckerPairing_deRhamTopFundamentalClass (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1))
    (η : (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker) :
    kroneckerPairing I M (n + 1)
        (deRhamHom (n + 1) (closedFormToDeRham (n + 1) η))
        (deRhamTopFundamentalClass g o) =
      integralTopForm g o (η : DifferentialForm I M (n + 1)) := by
  let := smoothSingularHomology_top_finiteDimensional g o
  unfold deRhamTopFundamentalClass
  rw [Module.apply_evalEquiv_symm_apply]
  change integralDeRham g o ((deRhamEquiv I (n + 1)).symm
    ((kroneckerPairingEquiv I M (n + 1)).symm
      (kroneckerPairingEquiv I M (n + 1)
        (deRhamEquiv I (n + 1) (closedFormToDeRham (n + 1) η))))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    integralDeRham_closedFormToDeRham]

/-- Integration periods uniquely characterize the analytic fundamental class. -/
theorem eq_deRhamTopFundamentalClass_iff (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) (μ : smoothSingularHomology I M (n + 1)) :
    μ = deRhamTopFundamentalClass g o ↔
      ∀ η : (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker,
        kroneckerPairing I M (n + 1)
            (deRhamHom (n + 1) (closedFormToDeRham (n + 1) η)) μ =
          integralTopForm g o (η : DifferentialForm I M (n + 1)) := by
  constructor
  · rintro rfl
    exact kroneckerPairing_deRhamTopFundamentalClass g o
  · intro hμ
    exact smoothSingularHomology_ext_of_deRham fun η =>
      (hμ η).trans (kroneckerPairing_deRhamTopFundamentalClass g o η).symm

omit [Nontrivial E] in
/-- The analytic fundamental class is nonzero when the manifold is nonempty. -/
theorem deRhamTopFundamentalClass_ne_zero [Nonempty M] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) : deRhamTopFundamentalClass g o ≠ 0 := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; omega)
  intro hzero
  have h := kroneckerPairing_deRhamTopFundamentalClass g o ⟨metricVolumeForm g o,
    LinearMap.mem_ker.mpr (exteriorDerivative_eq_zero_of_top o (metricVolumeForm g o))⟩
  rw [hzero, map_zero] at h
  exact (integralTopForm_metricVolumeForm_pos g o).ne' h.symm

omit [Nontrivial E] in
/-- The analytic fundamental class does not depend on the metric used to define integration. -/
theorem deRhamTopFundamentalClass_changeMetric (g h : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) :
    deRhamTopFundamentalClass h o = deRhamTopFundamentalClass g o := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; omega)
  apply (eq_deRhamTopFundamentalClass_iff g o _).mpr
  intro η
  rw [kroneckerPairing_deRhamTopFundamentalClass, integralTopForm_changeMetric g o h]

omit [Nontrivial E] in
/-- Reversing orientation negates the analytic fundamental class. -/
theorem deRhamTopFundamentalClass_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) :
    deRhamTopFundamentalClass g o.opposite = -deRhamTopFundamentalClass g o := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; omega)
  symm
  apply (eq_deRhamTopFundamentalClass_iff g o.opposite _).mpr
  intro η
  rw [map_neg, kroneckerPairing_deRhamTopFundamentalClass, integralTopForm_opposite]

end IndexTheory.DeRham
