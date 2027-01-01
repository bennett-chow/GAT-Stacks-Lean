/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeLocalH1Bound
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators

/-! The local smoothing bound extends the actual smooth-data Hodge
propagator to a bounded map from geometric L² data to H¹ at positive times. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)

private def heatAt {r : ℝ} (hr : r ∈ Icc 0 b) :
    Tensor0SField (I := I) (M := M) ∞ 1 →ₗ[ℝ] Tensor0SField (I := I) (M := M) ∞ 1 where
  toFun η := oneFormHeatEvolution g hb hg hflow η r
  map_add' η ζ := by
    have h := oneFormHeatEvolution_unique g hb hg hflow (η + ζ)
      ((oneFormHeatEvolution_isSolution g hb hg hflow η).add
        (oneFormHeatEvolution_isSolution g hb hg hflow ζ))
      (by rw [oneFormHeatEvolution_initial, oneFormHeatEvolution_initial])
    exact (h hr).symm
  map_smul' c η := by
    have h := oneFormHeatEvolution_unique g hb hg hflow (c • η)
      ((oneFormHeatEvolution_isSolution g hb hg hflow η).smul c)
      (by rw [oneFormHeatEvolution_initial])
    exact (h hr).symm

/-- On a positive initial interval, the classical Hodge evolution has a
unique continuous extension from actual L² covectors to the reference H¹
space at each positive time. Its norm bound is uniform over all input data,
and the extension agrees with the actual propagator on the entire smooth core. -/
theorem exists_local_oneFormHeatEvolution_L2_to_H1 :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 T,
      ∃ A : TensorL2 0 1 (g 0) →L[ℝ] TensorHs (g 0) 0 1 1,
        ‖A‖ ≤ C / r ∧
        (∀ S : SmoothCcTensor (g 0) 0 1,
          A (SmoothCcTensor.toL2 S) = ccTensorToHs (g 0) 1 1
            (compactCovariantTensor (g 0)
              (oneFormHeatEvolution g hb hg hflow (compactTensorToCovariant (g 0) S) r))) ∧
        ∀ B : TensorL2 0 1 (g 0) →L[ℝ] TensorHs (g 0) 0 1 1,
          (∀ S : SmoothCcTensor (g 0) 0 1,
            B (SmoothCcTensor.toL2 S) = ccTensorToHs (g 0) 1 1
              (compactCovariantTensor (g 0)
                (oneFormHeatEvolution g hb hg hflow (compactTensorToCovariant (g 0) S) r))) →
          B = A := by
  obtain ⟨T, hT, hTb, C, hC, hbound⟩ := exists_oneFormHeatEvolution_local_H1_bound g hb hg hflow
  refine ⟨T, hT, hTb, C, hC, fun r hr => ?_⟩
  let e := compactTensorToCovariantEquiv (g 0) 1
  let B := (ccToHsLin (g 0) 1 (1 : ℝ)).comp
    ((e.symm.toLinearMap.comp (heatAt g hb hg hflow ⟨hr.1.le, hr.2.trans hTb⟩)).comp
      e.toLinearMap)
  have hB (S : SmoothCcTensor (g 0) 0 1) : ‖B S‖ ≤ (C / r) * ‖S‖ := by
    have h := hbound (compactTensorToCovariant (g 0) S) r hr
    rw [compactCovariantTensor_compactTensorToCovariant] at h
    exact h
  let Bc := B.mkContinuous (C / r) hB
  let A := SmoothCcTensor.extendL2 Bc
  have hA (S : SmoothCcTensor (g 0) 0 1) : A (SmoothCcTensor.toL2 S) = B S :=
    SmoothCcTensor.extendL2_apply_toL2 Bc S
  have hAn (u : TensorL2 0 1 (g 0)) : ‖A u‖ ≤ (C / r) * ‖u‖ := by
    refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
    · exact isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)
    · intro S
      rw [hA, SmoothCcTensor.norm_toL2]
      exact hB S
  refine ⟨A, A.opNorm_le_bound (div_nonneg hC hr.1.le) hAn, hA, ?_⟩
  intro D hD
  apply ContinuousLinearMap.ext
  intro u
  refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
  · exact isClosed_eq D.continuous A.continuous
  · intro S
    rw [hD, hA]
    rfl

end RicciFlow.Analysis.Heat.Evolving
