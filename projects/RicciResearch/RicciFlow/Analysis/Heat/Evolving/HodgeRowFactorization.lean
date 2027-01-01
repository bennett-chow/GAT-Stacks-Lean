/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeSmoothRowRepresentation
import RicciFlow.Analysis.Heat.Evolving.HodgeEvaluationRegularity

/-! Factorization of the actual smooth directional row through the true
Hilbert adjoint at any intermediate time. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual smooth kernel row factors through the earlier adjoint and
the Riesz representative of later point evaluation. All smaller-slab data
come from the same original Ricci flow. -/
theorem oneFormHeatSmoothRow_toL2_eq_adjoint_evaluation
    {r : ℝ} (hsr : s < r) (hrt : r < t) (x : M) (v : TangentSpace I x) :
    let hl : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hrt.le
    let hr : Icc r t ⊆ Icc s t := Icc_subset_Icc hsr.le le_rfl
    let hgl := hg.mono (prod_mono Subset.rfl hl)
    let hgr := hg.mono (prod_mono Subset.rfl hr)
    let hfl := fun a ha x v w => (hflow a (hl ha) x v w).mono hl
    let hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
    SmoothCcTensor.toL2 (compactCovariantTensor (g s)
      (oneFormHeatSmoothRow g hst hg hflow x v)) =
        (oneFormHeatL2 g hsr hgl hfl).adjoint
          ((InnerProductSpace.toDual ℝ (TensorL2 0 1 (g r))).symm
            (oneFormHeatEvaluationL2 g hrt hgr hfr x v)) := by
  dsimp only
  apply ext_inner_right ℝ
  intro u
  refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)
  · intro S
    rw [inner_toL2_eq_integral_inner0S, compactTensorToCovariant_compactCovariantTensor,
      oneFormHeatSmoothRow_pairing, ContinuousLinearMap.adjoint_inner_left,
      oneFormHeatL2_toL2, InnerProductSpace.toDual_symm_apply,
      oneFormHeatEvaluationL2_toL2, compactTensorToCovariant_compactCovariantTensor]
    have hc := congrArg
      (fun A : Tensor0SField (I := I) (M := M) ∞ 1 →ₗ[ℝ]
        Tensor0SField (I := I) (M := M) ∞ 1 => A (compactTensorToCovariant (g s) S))
      (oneFormHeatMap_comp g hst hg hflow hsr hrt)
    exact (congrArg (fun η : Tensor0SField (I := I) (M := M) ∞ 1 =>
      η x (fun _ => v)) hc).symm

end RicciFlow.Analysis.Heat.Evolving
