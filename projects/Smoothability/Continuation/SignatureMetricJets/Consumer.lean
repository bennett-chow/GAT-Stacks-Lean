import Continuation.SignatureMetricJets.All
/-! Regularity, sign and degenerate-dimension consumers for the original metric jets. -/
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open VolumeComparison CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

example (cov : CovariantDerivative I ℝ (Bundle.Trivial M ℝ))
    (hcov : cov.ContMDiffCovariantDerivative ∞)
    {γ : ℝ → M} {Z : ∀ t, Bundle.Trivial M ℝ (γ t)} {t : ℝ}
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) 1
      (fun s => (⟨γ s, Z s⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) t) :
    ContinuousAt
      (fun s => (⟨γ s, cov.derivAlongWithin γ Z univ s⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ))) t :=
  (cov.contMDiffAt_derivAlongWithin_univ (m := 0) hcov (by simpa using hZ)).continuousAt

example (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    {Z : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun s => (⟨γ s, Z s⟩ : TangentBundle I M)) t) (ht : I.IsInteriorPoint (γ t)) :
    ContinuousAt
      (fun s => (⟨γ s, covDerivAlong g γ Z s⟩ : TangentBundle I M)) t :=
  (contMDiffAt_covDerivAlong_of_isInteriorPoint g (m := 0) hZ (by simp) ht).continuousAt

example (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    {Z : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s => (⟨γ s, Z s⟩ : TangentBundle I M)) t) (ht : I.IsInteriorPoint (γ t)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s => (⟨γ s, covDerivAlong g γ (fun r => covDerivAlong g γ Z r) s⟩ :
        TangentBundle I M)) t := by
  apply contMDiffAt_covDerivAlong_of_isInteriorPoint g (m := ⊤) (n := ∞) _ (by simp) ht
  exact contMDiffAt_covDerivAlong_of_isInteriorPoint g hZ (by simp) ht

variable [I.Boundaryless]

example (g : SmoothRiemannianMetric I M) (p : M) (x v : E) (hv : v ≠ 0) :
    0 < iteratedDeriv 2 (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x v t) (radialJacobiField g p x v t)) 0 := by
  rw [radialJacobi_inner_second_derivative]
  exact mul_pos (by norm_num) (g.pos p v hv)

example (g : SmoothRiemannianMetric I M) (p : M) (x v : E)
    (hR : 0 < g.inner p (riemannOp (LeviCivita g) p v x x) v) :
    iteratedDeriv 4 (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x v t) (radialJacobiField g p x v t)) 0 < 0 := by
  rw [radialJacobi_inner_fourth_derivative]
  exact mul_neg_of_neg_of_pos (by norm_num) hR

example (g : SmoothRiemannianMetric I M) (p : M) (x v w : E) :
    iteratedDeriv 4 (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x v t) (radialJacobiField g p x w t)) 0 =
    iteratedDeriv 4 (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x w t) (radialJacobiField g p x v t)) 0 := by
  rw [radialJacobi_inner_fourth_derivative, radialJacobi_inner_fourth_derivative]
  exact congrArg (fun a : ℝ => -8 * a)
    ((riemannOp_diag_symm g p x v w).trans (g.symm p v _))
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p x v w : Fin 0 → ℝ) :
    iteratedDeriv 3 (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x v t) (radialJacobiField g p x w t)) 0 = 0 :=
  radialJacobi_inner_third_derivative g p x v w
