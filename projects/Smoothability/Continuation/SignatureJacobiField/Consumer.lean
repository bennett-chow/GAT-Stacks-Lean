import Continuation.SignatureJacobiField.All
/-! Consumers of the original radial field, initial derivative and normal Gram comparison. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open VolumeComparison Exponential NormalCoordinates CovariantDerivativeAlong
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ) :
    radialJacobiField g p (-x) (-w) t = radialJacobiField g p x w (-t) := by
  have h := radialJacobiField_smul_smul g p x w (-1) t
  have hl := congrArg₂ (fun u v : E => (radialJacobiField g p u v t : E))
    (neg_one_smul ℝ x) (neg_one_smul ℝ w)
  have hr := congrArg (fun r : ℝ => (radialJacobiField g p x w r : E)) (neg_one_mul t)
  exact hl.symm.trans (h.trans hr)

variable [I.Boundaryless] [T2Space (TangentBundle I M)]

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (hw : w ≠ 0) :
    radialJacobiField g p x w 0 = 0 ∧
      (covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) 0 : E) ≠ 0 := by
  refine ⟨radialJacobiField_zero g p x w, ?_⟩
  have h := covDerivAlong_radialJacobiField_zero g p x w
  exact fun hzero => hw (h.symm.trans hzero)

example (g : SmoothRiemannianMetric I M) (p : M) (x : E) (t : ℝ)
    (ht : (show TangentSpace I p from t • x) ∈ expDomain g p) :
    radialJacobiField g p x 0 t = 0 := by
  have h := radialJacobiField_sum_smul (ι := Fin 0) g p x t ht
    (fun _ => (0 : ℝ)) (fun _ => (0 : E))
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using h

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ)
    (ht : (show TangentSpace I p from t • x) ∈ expDomain g p) :
    ContinuousAt (fun r => (⟨radialCurve g p x r, radialJacobiField g p x w r⟩ :
      TangentBundle I M)) t := (contMDiffAt_radialJacobiField g p x w ht).continuousAt

example (g : SmoothRiemannianMetric I M) (p : M) :
    normalChartDensity g p 0 = Real.sqrt
      (Matrix.of fun i j : Fin (Module.finrank ℝ E) =>
        g.inner p (chartModelBasis E i) (chartModelBasis E j)).det := by
  rw [normalDensity_det]
  congr 2
  ext i j
  exact normalGram_zero g p i j
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p x w : Fin 0 → ℝ) :
    (covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) 0 : Fin 0 → ℝ) = w :=
  covDerivAlong_radialJacobiField_zero g p x w
