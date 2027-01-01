import Continuation.SignatureGeodesicComparison.All

/-! The original exponential separates small vectors and preserves radial parametrization. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]
example (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set (TangentSpace I p), IsOpen U ∧ 0 ∈ U ∧
      ∀ v ∈ U, v ≠ 0 → expMap g p v ≠ p := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨φ, h0, hφ⟩ := expMap_isLocalDiffeomorphAt_zero g p
  refine ⟨φ.source, φ.open_source, h0, fun v hv hv0 h => hv0 ?_⟩
  apply φ.injOn hv h0
  rw [← hφ hv, ← hφ h0, expMap_zero, h]

example (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) (s t : ℝ) :
    maximalGeodesic g p (s • v) t = maximalGeodesic g p v (t * s) := by
  rw [← expMap_smul_eq_maximalGeodesic, ← expMap_smul_eq_maximalGeodesic, smul_smul]

end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin 0 → ℝ, ‖w‖ < δ →
      ContMDiffAt 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, Fin 0 → ℝ) ∞
        (fun u : Fin 0 → ℝ => expMap g p (show TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p from u)) w :=
  expMap_contMDiffAt_infty_of_norm_lt g p
