/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import DifferentialGeometry.Bundle.PartialMfderiv.Parameter
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Joint parametric volume density for varying metrics

This extends the fixed-metric joint density interface to an actual smooth family
of metric coefficients. The Gram matrix uses the actual spatial manifold
derivative. Its nondegeneracy can be supplied by a genuine slice diffeomorphism.
The canonical `paramDensity` is paired with the library's model Haar measure;
Euclidean normalization is a separate, exact change of basis.
The proof extends the pinned `ParamDensityJointSmoothness` fixed-metric argument
by composing the actual joint metric coefficient section.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `contMDiffAt_paramGramMatrix_family` from
`contMDiffAt_paramGramMatrix_joint` in
`Analysis/Integration/Measure/ParamDensityJointSmoothness.lean`; `contMDiffAt_paramDensity_family`
from `contMDiffAt_paramDensity_joint` in
`Analysis/Integration/Measure/ParamDensityJointSmoothness.lean`. Changes: the fixed metric is
replaced by a family of metrics `g : P → …` depending on the parameter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open Bundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

private theorem contMDiffAt_paramGramMatrix_family
    (g : P → SmoothRiemannianMetric I M) {Φ : P → E → M} {p₀ : P × E} {n : ℕ∞}
    (hg : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun q : P × M =>
        (⟨q.2, (g q.1).inner q.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (p₀.1, Φ p₀.1 p₀.2))
    (hΦ : ContMDiffAt (IP.prod 𝓘(ℝ, E)) I ((n : ℕ∞ω) + 1) (Function.uncurry Φ) p₀) :
    ContMDiffAt (IP.prod 𝓘(ℝ, E))
      𝓘(ℝ, Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) n
      (fun p : P × E => fun i j => paramGramMatrix (g p.1) (Φ p.1) p.2 i j) p₀ := by
  have hΦn := hΦ.of_le (le_add_of_nonneg_right zero_le_one)
  have hg := hg.comp p₀ (contMDiffAt_fst.prodMk hΦn)
  have hv (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt (IP.prod 𝓘(ℝ, E)) I.tangent n
        (fun p : P × E => (⟨Φ p.1 p.2,
          mfderiv 𝓘(ℝ, E) I (Φ p.1) p.2 (chartModelBasis E i)⟩ : TangentBundle I M)) p₀ :=
    hΦ.partial_mfderiv_apply (by
      rw [contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_snd, by simpa using contMDiffAt_const⟩) le_rfl
  refine contMDiffAt_pi_space.mpr fun i => contMDiffAt_pi_space.mpr fun j => ?_
  have hinner : ContMDiffAt (IP.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, ℝ)) n
      (fun p : P × E => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (Φ p.1 p.2)
        ((g p.1).inner (Φ p.1 p.2)
          (mfderiv 𝓘(ℝ, E) I (Φ p.1) p.2 (chartModelBasis E i))
          (mfderiv 𝓘(ℝ, E) I (Φ p.1) p.2 (chartModelBasis E j)))) p₀ :=
    hg.clm_bundle_apply₂ (hv i) (hv j)
  have hvalue := (contMDiffAt_totalSpace.mp hinner).2
  simpa only [paramGramMatrix_apply, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] using hvalue

/-- The canonical pullback volume density is jointly `C^n` for an actual `C^n`
metric coefficient family and actual `C^(n+1)` parametrization, wherever its
actual spatial Gram determinant is nonzero. No candidate density or derivative
family is assumed. -/
theorem contMDiffAt_paramDensity_family
    (g : P → SmoothRiemannianMetric I M) {Φ : P → E → M} {p₀ : P × E} {n : ℕ∞}
    (hg : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun q : P × M =>
        (⟨q.2, (g q.1).inner q.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (p₀.1, Φ p₀.1 p₀.2))
    (hΦ : ContMDiffAt (IP.prod 𝓘(ℝ, E)) I ((n : ℕ∞ω) + 1) (Function.uncurry Φ) p₀)
    (hdet : (paramGramMatrix (g p₀.1) (Φ p₀.1) p₀.2).det ≠ 0) :
    ContMDiffAt (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) n
      (fun p : P × E => paramDensity (g p.1) (Φ p.1) p.2) p₀ := by
  have hGram := contMDiffAt_paramGramMatrix_family g hg hΦ
  have hdet' := (Matrix.contDiff_det (𝕜 := ℝ) (R := ℝ)
    (ι := Fin (Module.finrank ℝ E)) (n := (n : ℕ∞ω))).contMDiff.contMDiffAt.comp p₀ hGram
  exact (Real.contDiffAt_sqrt hdet).contMDiffAt.comp p₀ hdet'

end DifferentialGeometry.Integral.Measure
