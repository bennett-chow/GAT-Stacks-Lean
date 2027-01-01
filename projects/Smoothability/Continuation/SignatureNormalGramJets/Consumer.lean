import Continuation.SignatureNormalGramJets.All
/-! Basis normalization, curvature signs, negative-time germs and zero-dimensional matrices. -/
noncomputable section
open Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open VolumeComparison DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

example (g : SmoothRiemannianMetric I M) (p : M) :
    fderiv ℝ (normalGramMatrix g p) 0 = 0 ∧
      ∀ i j, normalGramMatrix g p 0 i j =
        g.inner p (chartModelBasis E i) (chartModelBasis E j) :=
  ⟨fderiv_normalGram_zero g p, normalGram_zero g p⟩

example (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E))
    (hR : g.inner p (riemannOp (LeviCivita g) p (chartModelBasis E i) x x)
      (chartModelBasis E j) ≠ 0) :
    iteratedFDeriv ℝ 2 (normalGramMatrix g p) 0 (fun _ => x) i j ≠ 0 := by
  rw [iteratedFDeriv_two_normalGram_zero]
  exact mul_ne_zero (by norm_num) hR

example (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i : Fin (Module.finrank ℝ E))
    (hR : 0 < g.inner p (riemannOp (LeviCivita g) p (chartModelBasis E i) x x)
      (chartModelBasis E i)) :
    iteratedDeriv 2 (fun t : ℝ => normalGramMatrix g p (t • x) i i) 0 < 0 := by
  rw [second_derivative_normalGram_radial_zero]
  exact mul_neg_of_neg_of_pos (by norm_num) hR

example (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x (chartModelBasis E i) t)
      (radialJacobiField g p x (chartModelBasis E j) t)) =ᶠ[𝓝[Iio 0] 0]
      fun t => t ^ 2 * normalGramMatrix g p (t • x) i j :=
  (radialJacobi_inner_eventually_eq_normalGram g p x i j).filter_mono nhdsWithin_le_nhds
end

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : ℕ} {f : ℝ → F} (hf : ContDiffAt ℝ n f 0) (hnm : n < m) :
    iteratedDeriv n (fun t => t ^ m • f t) 0 = 0 := by
  rw [iteratedDeriv_pow_smul_zero hf m, Nat.choose_eq_zero_of_lt hnm]
  simp

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ℝ → F} (hf : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun t => t ^ n • f t) 0 = (n.factorial : ℝ) • f 0 := by
  simpa using iteratedDeriv_pow_smul_zero hf n

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)) (p : Fin 0 → ℝ) :
    fderiv ℝ (normalGramMatrix g p) 0 = 0 :=
  fderiv_normalGram_zero g p
