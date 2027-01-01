/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeRowFactorization
import RicciFlow.Analysis.Heat.Evolving.OneFormAdjointUniqueness

/-! The actual kernel row propagates backwards by the classical adjoint
equation. This identifies the row at an earlier time without an assumed kernel PDE. -/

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

/-- Propagating an intermediate kernel row by the actual classical adjoint
equation produces precisely the original earlier kernel row. -/
theorem oneFormHeatSmoothRow_eq_of_adjoint_solution
    {c : ℝ} (hsc : s < c) (hct : c < t) (x : M) (v : TangentSpace I x)
    {β : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (hβ : IsOneFormAdjointHeatSolution g s c β) :
    let hr : Icc c t ⊆ Icc s t := Icc_subset_Icc hsc.le le_rfl
    let hgr := hg.mono (prod_mono Subset.rfl hr)
    let hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
    β c = oneFormHeatSmoothRow g hct hgr hfr x v →
      β s = oneFormHeatSmoothRow g hst hg hflow x v := by
  dsimp only
  intro hterm
  have hl : Icc s c ⊆ Icc s t := Icc_subset_Icc le_rfl hct.le
  have hr : Icc c t ⊆ Icc s t := Icc_subset_Icc hsc.le le_rfl
  have hgl := hg.mono (prod_mono Subset.rfl hl)
  have hgr := hg.mono (prod_mono Subset.rfl hr)
  have hfl := fun a ha x v w => (hflow a (hl ha) x v w).mono hl
  have hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
  have hrow := oneFormHeatSmoothRow_toL2_eq_adjoint_evaluation g hst hg hflow hsc hct x v
  change SmoothCcTensor.toL2 (compactCovariantTensor (g s)
      (oneFormHeatSmoothRow g hst hg hflow x v)) =
    (oneFormHeatL2 g hsc hgl hfl).adjoint (oneFormHeatL2Row g hct hgr hfr x v) at hrow
  rw [← oneFormHeatSmoothRow_toL2 g hct hgr hfr x v, ← hterm] at hrow
  have he := (hβ.toL2_initial_eq_adjoint g hsc hgl hfl).trans hrow.symm
  have hc := SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq _ _ he
  have h := congrArg (compactTensorToCovariant (g s)) hc
  simpa only [compactTensorToCovariant_compactCovariantTensor] using h

end RicciFlow.Analysis.Heat.Evolving
