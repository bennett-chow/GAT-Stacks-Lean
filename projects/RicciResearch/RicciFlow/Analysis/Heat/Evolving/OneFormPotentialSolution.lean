/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CovectorFamily
import RicciFlow.Analysis.Sobolev.CovectorJointRegularity
import RicciFlow.Analysis.Sobolev.CovectorEvaluation
import RicciFlow.Analysis.Sobolev.CovariantHeatCore

/-! Classical connection heat equations with an actual smooth bundle potential.
No Ricci-flow equation is required of the evolving spatial metric. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open RicciFlow.Analysis.Sobolev RicciFlow.Geometry.Operator RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A jointly smooth solution of the actual rough connection heat equation
with a zeroth-order bundle potential, on a closed time interval. -/
structure IsOneFormPotentialHeatSolution (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ 1 1) (a b : ℝ)
    (alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
    (fun p : ℝ × M => (⟨p.2, alpha p.1 p.2⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
      (fun x => Tensor0SSpace 1 I x))) (Icc a b ×ˢ (univ : Set M))
  equation : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
    HasDerivAt (fun t => alpha t x (fun _ : Fin 1 => v))
      ((roughLap0SField (g r) (alpha r) x + V r x (alpha r x))
        (fun _ : Fin 1 => v)) r

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The all-order Sobolev equation yields the same classical covector
fields, their joint regularity, and the pointwise differential equation. -/
theorem isOneFormPotentialHeatSolution_of_sobolev
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ 1 1)
    (q : SmoothRiemannianMetric I M) {a b : ℝ} (F : ℝ → SmoothCcTensor q 0 1)
    (hs : ∀ n : ℕ, ContDiffOn ℝ ∞ (fun t => ccTensorToHs q 1 (n : ℝ) (F t)) (Icc a b))
    (hd : ∀ (n : ℕ) t, t ∈ Icc a b →
      HasDerivWithinAt (fun r => ccTensorToHs q 1 (n : ℝ) (F r))
        (covariantHeatHs q (g t) 1 n (V t)
          (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F t))) (Icc a b) t) :
    IsOneFormPotentialHeatSolution g V a b (fun r => compactTensorToCovariant q (F r)) := by
  let alpha := fun r => compactTensorToCovariant q (F r)
  constructor
  · have h := tensorFamily_contMDiffOn_of_cotangentToCLM
      (fun z : M × ℝ => alpha z.2 z.1)
      (contMDiffOn_covector_of_ccTensorToHs q (Icc a b) F hs)
    exact h.comp (contMDiffOn_snd.prodMk contMDiffOn_fst)
      (fun _ hz => ⟨hz.2, hz.1⟩)
  · intro r hr x v
    let k := Module.finrank ℝ E / 2 + 1
    let D := compactCovariantTensor q
      (roughLap0SField (g r) (alpha r) + tensorRSFieldApplyInput ∞ (V r) (alpha r))
    have hcore : compactCovariantTensor q (alpha r) = F r :=
      compactCovariantTensor_compactTensorToCovariant q (F r)
    have hD := hd k r ⟨hr.1.le, hr.2.le⟩
    rw [← hcore, covariantHeatHs_compactCovariantTensor] at hD
    have hp := hasDerivWithinAt_covector_apply_of_ccTensorToHs q k le_rfl F D hD x v
    have hi := hp.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    simpa only [D, compactCovariantTensor_apply_unit, ContMDiffSection.coe_add,
      Pi.add_apply, Tensor0SSpace.eval_eq, alpha, compactTensorToCovariant,
      tensorRSFieldApplyInput] using! hi

end RicciFlow.Analysis.Heat.Evolving
