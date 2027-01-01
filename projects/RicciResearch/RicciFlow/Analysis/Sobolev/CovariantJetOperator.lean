/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.BundleCoefficientContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion

/-!
# Sobolev realization of a covariant differential operator

A smooth bundle coefficient applied to the j-th covariant derivative gives
an operator H^(n+j) → H^n. Its extension agrees with the geometric operation
on smooth tensors, commutes with lowering Sobolev regularity, and depends
continuously in operator norm on a jointly smooth coefficient family.
-/

noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Apply a smooth coefficient to the j-th covariant derivative, using the
fixed background metric to define the Sobolev scales and differentiation. -/
def covariantJetOperatorHs (g : SmoothRiemannianMetric I M) (b c j n : ℕ)
    (Φ : SmoothCcTensor g (b + j) c) :
    TensorHs g 0 b ((n : ℝ) + (j : ℝ)) →L[ℝ] TensorHs g 0 c (n : ℝ) :=
  (appHs g (b + j) c n Φ).comp (iterCovGradHs g b j n)

/-- The Sobolev operator extends the actual smooth covariant differential operator. -/
theorem covariantJetOperatorHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (b c j n : ℕ)
    (Φ : SmoothCcTensor g (b + j) c) (W : SmoothCcTensor g 0 b) :
    covariantJetOperatorHs g b c j n Φ
        (ccTensorToHs g b ((n : ℝ) + (j : ℝ)) W) =
      ccTensorToHs g c (n : ℝ)
        (operatorFieldApply g (b + j) c Φ (iteratedCovGrad g 0 b j W)) := by
  rw [covariantJetOperatorHs, ContinuousLinearMap.comp_apply,
    iterCovGradHs_apply_ccTensorToHs, appHs_apply_ccTensorToHs]

/-- A zero coefficient gives the zero operator on the entire Sobolev space. -/
theorem covariantJetOperatorHs_zero
    (g : SmoothRiemannianMetric I M) (b c j n : ℕ) :
    covariantJetOperatorHs g b c j n 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change appHs g (b + j) c n 0 (iterCovGradHs g b j n u) = 0
  simpa only [zero_smul] using appHs_smul g (b + j) c n 0
    (0 : SmoothCcTensor g (b + j) c) (iterCovGradHs g b j n u)

/-- Sobolev realizations on different regularity levels agree under inclusion. -/
theorem tensorHsInclusion_covariantJetOperatorHs
    (g : SmoothRiemannianMetric I M) (b c j : ℕ) {n m : ℕ} (hnm : n ≤ m)
    (Φ : SmoothCcTensor g (b + j) c) (u : TensorHs g 0 b ((m : ℝ) + (j : ℝ))) :
    tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (covariantJetOperatorHs g b c j m Φ u) =
      covariantJetOperatorHs g b c j n Φ
        (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right hnm j :
          (n : ℝ) + (j : ℝ) ≤ (m : ℝ) + (j : ℝ)) u) := by
  let Jout := tensorHsInclusion (g := g) (r := 0) (s := c)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  let Jin := tensorHsInclusion (g := g) (r := 0) (s := b)
    (by exact_mod_cast Nat.add_le_add_right hnm j :
      (n : ℝ) + (j : ℝ) ≤ (m : ℝ) + (j : ℝ))
  refine (ccToHsLin_dense g b (by positivity : (0 : ℝ) ≤ (m : ℝ) + (j : ℝ))).induction_on u ?_ ?_
  · exact isClosed_eq
      (Jout.continuous.comp (covariantJetOperatorHs g b c j m Φ).continuous)
      ((covariantJetOperatorHs g b c j n Φ).continuous.comp Jin.continuous)
  intro W
  simp only [ccToHsLin_apply, covariantJetOperatorHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs]

/-- Jointly smooth coefficients produce continuous families of differential
operators in the appropriate Sobolev operator norm. -/
theorem covariantJetOperatorHs_continuousOn
    (g : SmoothRiemannianMetric I M) (b c j n : ℕ)
    (Φ : ℝ → SmoothCcTensor g (b + j) c) {S : Set ℝ}
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel (b + j) c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel (b + j) c ℝ E)
        (E := fun x : M => TensorRSSpace (b + j) c I x) p.1
        ((Φ p.2).toSection p.1)) (univ ×ˢ S)) :
    ContinuousOn (fun q => covariantJetOperatorHs g b c j n (Φ q)) S := by
  exact (appHs_continuousOn_of_joint g (b + j) c n Φ hjoint).clm_comp
    continuousOn_const

end RicciFlow.Analysis.Sobolev
