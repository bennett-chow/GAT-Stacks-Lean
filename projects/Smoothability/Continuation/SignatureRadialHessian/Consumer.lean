import Continuation.SignatureRadialHessian.All
/-! Original curvature, signs, second section derivatives and degenerate traces. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

example (g : SmoothRiemannianMetric I M) (p : M) (v X Y : TangentSpace I p) :
    (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p Y X =
      -((1 / 2 : ℝ) • riemannOp (LeviCivita g) p X Y v) := by
  rw [radialTransportSection_hessian_center_eq_half_curvature,
    riemannOp_swap (LeviCivita g) p Y X v, smul_neg]

example (g : SmoothRiemannianMetric I M) (p : M) (v X : TangentSpace I p)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    (LeviCivita g) (fun y => (LeviCivita g) (radialTransportSection g p v) y (Y y)) p X =
      (1 / 2 : ℝ) • riemannOp (LeviCivita g) p X (Y p) v := by
  have h := (LeviCivita g).hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    ((radialTransportSection_contMDiffAt_center g p v).of_le (by simp)) Y.mdifferentiableAt X
  rw [radialTransportSection_leviCivita_center, sub_zero] at h
  exact h.symm.trans (radialTransportSection_hessian_center_eq_half_curvature g p v X (Y p))

example (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {ι : Type*} [Fintype ι] (X : ι → TangentSpace I p) :
    (∑ i, (LeviCivita g).hessian (LeviCivita g)
      (radialTransportSection g p v) p (X i) (X i)) = 0 := by
  simp only [radialTransportSection_hessian_center_self, Finset.sum_const_zero]

example (g : SmoothRiemannianMetric I M) (p : M) (v X Y : TangentSpace I p) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p X Y =
      (1 / 2 : ℝ) • (CovariantDerivative.leviCivitaConnection I M).curvatureTensor p X Y v := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [radialTransportSection_hessian_center_eq_half_curvature,
    riemannOp_LeviCivita_eq_curvatureTensor]
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) (v X : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p) :
    (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p X X = 0 :=
  radialTransportSection_hessian_center_self g p v X
