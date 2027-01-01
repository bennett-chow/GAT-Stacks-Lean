/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeRowSobolevRegularity

/-! Joint endpoint regularity of the actual directional kernel rows,
including all mixed derivatives and the zero-dimensional case. -/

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

/-- Evaluating the actual row on arbitrary smooth vector fields at both
endpoints is jointly smooth. This conclusion is stronger than separate
smoothness and is obtained from operator-norm Sobolev smoothing. -/
theorem oneFormHeatSmoothRow_joint_contMDiff
    (X Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : M × M => oneFormHeatSmoothRow g hst hg hflow z.1 (X z.1)
        z.2 (fun _ => Y z.2)) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have hz (z : M × M) : oneFormHeatSmoothRow g hst hg hflow z.1 (X z.1)
        z.2 (fun _ => Y z.2) = 0 := by
      rw [RicciFlow.Geometry.Manifold.covector_eq_zero_of_finrank_eq_zero hdim
        (oneFormHeatSmoothRow g hst hg hflow z.1 (X z.1) z.2)]
      rfl
    simpa only [hz] using (contMDiff_const (I := I.prod I) (c := (0 : ℝ)))
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  rw [contMDiff_infty]
  intro n
  let k := Module.finrank ℝ E / 2 + 1 + n
  have hsnd : ContMDiff (I.prod I) I n (Prod.snd : M × M → M) := contMDiff_snd
  have hfst : ContMDiff (I.prod I) I n (Prod.fst : M × M → M) := contMDiff_fst
  have he := (covectorHsEvaluation_contMDiff (g s) n Y).comp hsnd
  have hr := ((oneFormHeatSmoothRow_contMDiff_sobolev g hst hg hflow k X).of_le
    (show (n : ℕ∞ω) ≤ ∞ by simp)).comp hfst
  apply (he.clm_apply hr).congr
  intro z
  dsimp only [Function.comp_apply]
  rw [covectorHsEvaluation_ccTensorToHs, compactCovariantTensor_apply_unit]
  rfl

end RicciFlow.Analysis.Heat.Evolving
