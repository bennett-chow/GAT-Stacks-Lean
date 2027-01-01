/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopEigenHessian
import RicciFlow.VolumeDichotomy.SignedNormalFrame
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-! # Weighted scalar Laplacian of the genuine top horizontal curvature value -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The intrinsic scalar Laplacian of a locally smooth function is the Hessian
trace in the four fixed orthonormal directions. -/
theorem laplacian_eq_signed_frame_trace_of_germ
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4) (x : M)
    {u : M → ℝ} {U : Set M} (hU : IsOpen U) (hx : x ∈ U) (hu : ContMDiffOn I 𝓘(ℝ) ∞ u U) :
    laplacian (LeviCivita g) g u x = ∑ a, abstractHessian g u x
      (signedDifferentiationFrame g hdim x a x) (signedDifferentiationFrame g hdim x a x) := by
  obtain ⟨v, hv, heq⟩ := exists_smooth_germ hU hx hu
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  have ho : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0 :=
    smoothOrthoFrame_orthonormal_at_center g x
  have ht := sum_abstractHessian_orthonormal_eq_laplacian g hv x B ho
  have hre := (finCongr hdim.symm).sum_comp (fun i => abstractHessian g v x (B i) (B i))
  rw [← laplacian_congr_of_eventuallyEq (LeviCivita g) g hv.contMDiffAt
    (hu.contMDiffAt (hU.mem_nhds hx)) heq, laplacian_levi_eq g hv, ← ht,
    ← abstractHessian_congr_of_eventuallyEq g heq]
  exact hre.symm

/-- The scalar drift Laplacian gains twice the nonnegative rotation sum over
the top diagonal component when measured in the same synchronous frame. -/
theorem horizontal_top_eigenvalue_scalar_drift_trace
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (b : Fin 3 → TangentSpace I x)
    (G : PotentialSynchronousFrameAt g f x b) (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain) :
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    let w := fun y => Matrix.trace (A y * topLineProjection (A y))
    let Δf := fun (v : M → ℝ) => laplacian (LeviCivita g) g v x - mvfderiv I v x (gradFun g f x)
    let e := signedDifferentiationFrame g hdim x
    let K := ∑ i, ∑ j ∈ Finset.univ.erase k,
      (mvfderiv I (fun y => A y j k) x (e i x))^2 / (μ k - μ j)
    Δf w = Δf (fun y => A y k k) + 2*K ∧ 0 ≤ K := by
  intro A w Δf e K
  let _ : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun y =>
    (horizontalHodgeSectionalMatrix_contMDiffAt g G.horizontal y).continuousAt
  have hU : IsOpen (A ⁻¹' simpleTopProjectionDomain) := isOpen_interior.preimage hA
  have hw : ContMDiffOn I 𝓘(ℝ) ∞ w (A ⁻¹' simpleTopProjectionDomain) :=
    fun _ hy => (horizontal_top_value_contMDiffAt g G.horizontal hy).contMDiffWithinAt
  have he : ContMDiff I 𝓘(ℝ) ∞ (fun y => A y k k) := fun y =>
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![G.horizontal (horizontalHodgePair k).1, G.horizontal (horizontalHodgePair k).2,
        G.horizontal (horizontalHodgePair k).2, G.horizontal (horizontalHodgePair k).1] y
  constructor
  · dsimp only [Δf]
    rw [laplacian_eq_signed_frame_trace_of_germ g hdim x hU hdom hw,
      laplacian_eq_signed_frame_trace_of_germ g hdim x isOpen_univ (mem_univ x) he.contMDiffOn,
      horizontal_top_value_mvfderiv g G.horizontal x μ k hdiag hgap hdom (gradFun g f x)]
    have hh (i : Fin 4) := horizontal_top_eigenvalue_hessian g f x b G μ k hdiag hgap hdom (e i x)
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hh i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    change _ - _ = _ + 2 * ∑ i, ∑ j ∈ Finset.univ.erase k, _
    rw [hs]
    ring
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j hj
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (hgap j (Finset.mem_erase.mp hj).1)).le

end RicciFlow.VolumeDichotomy
