/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeRowFactorization
import RicciFlow.Analysis.Heat.Evolving.HodgeAdjointSobolevSmoothing

/-! The actual smooth directional kernel row varies smoothly with its
terminal point in every positive integer initial Sobolev norm. -/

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

variable [NeZero (Module.finrank ℝ E)]

/-- Smooth source dependence of the actual row in every positive integer
Sobolev topology. The row is not supplied as a regularity hypothesis. -/
theorem oneFormHeatSmoothRow_contMDiff_sobolev (k : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiff I 𝓘(ℝ, TensorHs (g s) 0 1 ((k + 1 : ℕ) : ℝ)) ∞
      (fun x => ccTensorToHs (g s) 1 ((k + 1 : ℕ) : ℝ)
        (compactCovariantTensor (g s) (oneFormHeatSmoothRow g hst hg hflow x (X x)))) := by
  let r := (s + t) / 2
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hl : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hrt.le
  have hr : Icc r t ⊆ Icc s t := Icc_subset_Icc hsr.le le_rfl
  have hgl := hg.mono (prod_mono Subset.rfl hl)
  have hgr := hg.mono (prod_mono Subset.rfl hr)
  have hfl := fun a ha x v w => (hflow a (hl ha) x v w).mono hl
  have hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
  obtain ⟨A, hA, _⟩ := exists_unique_oneFormHeatL2_adjoint_sobolev_lift
    g hsr hgl hfl k
  let R := (InnerProductSpace.toDual ℝ (TensorL2 0 1 (g r))).symm.toContinuousLinearEquiv
  have he (x : M) : ccTensorToHs (g s) 1 ((k + 1 : ℕ) : ℝ)
      (compactCovariantTensor (g s) (oneFormHeatSmoothRow g hst hg hflow x (X x))) =
        A (R (oneFormHeatEvaluationL2 g hrt hgr hfr x (X x))) := by
    apply tensorHsToL2_injective (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    rw [tensorHsToL2_ccTensorToHs]
    have hAx := congrArg
      (fun B : TensorL2 0 1 (g r) →L[ℝ] TensorL2 0 1 (g s) =>
        B (R (oneFormHeatEvaluationL2 g hrt hgr hfr x (X x)))) hA
    exact (oneFormHeatSmoothRow_toL2_eq_adjoint_evaluation g hst hg hflow hsr hrt x
      (X x)).trans hAx.symm
  simp only [he]
  exact A.contDiff.contMDiff.comp
    (R.contDiff.contMDiff.comp (oneFormHeatEvaluationL2_contMDiff g hrt hgr hfr X))

end RicciFlow.Analysis.Heat.Evolving
