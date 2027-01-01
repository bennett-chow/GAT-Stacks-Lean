/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCurvatureEigenline

/-! # Coercivity of the top eigenline rotation

A uniform positive spectral gap controls every component of the derivative of
its unit eigenvector. The longitudinal component vanishes by differentiation
of the unit normalization, rather than by an extra gauge assumption.
-/
noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy

/-- The finite weighted quadratic form dominates the unweighted form when all
weights have a common lower bound. -/
theorem rotation_sum_coercive {ι : Type*} (s : Finset ι) (gap u : ι → ℝ) (δ : ℝ)
    (hgap : ∀ j ∈ s, δ ≤ gap j) :
    δ * ∑ j ∈ s, (u j) ^ 2 ≤ ∑ j ∈ s, gap j * (u j) ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hgap j hj) (sq_nonneg _)

/-- Summing over derivative directions preserves the same coercivity constant.
In dimension four the direction index may be `Fin 4`; no dimension-dependent
loss is needed. -/
theorem rotation_double_sum_coercive {ι κ : Type*} (directions : Finset ι)
    (lower : Finset κ) (gap : κ → ℝ) (p : ι → κ → ℝ) (δ : ℝ)
    (hgap : ∀ j ∈ lower, δ ≤ gap j) :
    δ * ∑ i ∈ directions, ∑ j ∈ lower, (p i j) ^ 2 ≤
      ∑ i ∈ directions, ∑ j ∈ lower, gap j * (p i j) ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => rotation_sum_coercive lower gap (p i) δ hgap

/-- A differentiable unit eigenvector equal to a principal basis vector has
zero derivative in that principal direction. -/
theorem unit_principal_derivative_zero {v : ℝ → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    {t : ℝ} (k : Fin 3)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (p j) t)
    (hv0 : v t = fun j => if j = k then 1 else 0)
    (hunit : ∀ᶠ s in 𝓝 t, ∑ j, (v s j) ^ 2 = 1) : p k = 0 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hv j).pow 2)
  have hz := (hd.congr_of_eventuallyEq (hunit.mono fun _ h => h.symm)).unique
    (hasDerivAt_const t (1 : ℝ))
  simp [hv0] at hz
  linarith

/-- Uniform-gap control of the entire derivative, including the longitudinal
component, for a locally unit principal eigenvector. -/
theorem unit_eigenline_rotation_coercive {v : ℝ → Fin 3 → ℝ} {p μ : Fin 3 → ℝ}
    {t δ : ℝ} (k : Fin 3)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (p j) t)
    (hv0 : v t = fun j => if j = k then 1 else 0)
    (hunit : ∀ᶠ s in 𝓝 t, ∑ j, (v s j) ^ 2 = 1)
    (hgap : ∀ j, j ≠ k → δ ≤ μ k - μ j) :
    δ * ∑ j, (p j) ^ 2 ≤ ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (p j) ^ 2 := by
  classical
  have hp := unit_principal_derivative_zero k hv hv0 hunit
  have hs : (∑ j, (p j) ^ 2) = ∑ j ∈ Finset.univ.erase k, (p j) ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hp]
    simp
  rw [hs]
  exact rotation_sum_coercive _ _ _ δ fun j hj => hgap j (Finset.mem_erase.mp hj).1

/-- Changing the sign of the local eigenvector does not change rotation energy. -/
theorem rotation_sum_neg_invariant {ι : Type*} (s : Finset ι) (gap u : ι → ℝ) :
    (∑ j ∈ s, gap j * (-u j) ^ 2) = ∑ j ∈ s, gap j * (u j) ^ 2 := by
  simp

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Along a smooth curve, the actual horizontal curvature has a smooth unit
top eigenvector whose full coefficient derivative is controlled by its
rotation correction and a uniform positive gap. The top eigenvalue second
variation identifies that same correction. -/
theorem horizontal_top_eigenline_derivative_coercive
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (c : ℝ → M) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t)
    (b : Fin 3 → TangentSpace I (c t)) (G : PotentialSynchronousFrameAt g f (c t) b)
    (μ : Fin 3 → ℝ) (k : Fin 3) (δ : ℝ) (hδ : 0 < δ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal (c t) = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → δ ≤ μ k - μ j)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal (c t) ∈ simpleTopProjectionDomain) :
    let A := fun s => horizontalHodgeSectionalMatrix g G.horizontal (c s)
    let K := ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A s j k) t) ^ 2 / (μ k - μ j)
    iteratedDeriv 2 (fun s => Matrix.trace (A s * topLineProjection (A s))) t =
      iteratedDeriv 2 (fun s => A s k k) t + 2*K ∧
    ∃ n : ℝ → Fin 3 → ℝ, (∀ j, ContDiffAt ℝ ∞ (fun s => n s j) t) ∧
      n t = (fun j => if j = k then 1 else 0) ∧
      (∀ᶠ s in 𝓝 t, (∑ j, (n s j) ^ 2) = 1 ∧
        A s *ᵥ n s = Matrix.trace (A s * topLineProjection (A s)) • n s) ∧
      deriv (fun s => n s k) t = 0 ∧
      δ * ∑ j, (deriv (fun s => n s j) t) ^ 2 ≤ K := by
  intro A K
  have hg : ∀ j, j ≠ k → μ j < μ k := fun j hj => by
    have := hgap j hj
    linarith
  obtain ⟨h2, _, n, hn, hn0, hne, hK⟩ :=
    horizontal_top_eigenvalue_second_derivative g f c t hc b G μ k hdiag hg hdom
  have hd j := ((hn j).differentiableAt (by simp)).hasDerivAt
  have hu := hne.mono fun _ h => h.1
  refine ⟨h2, n, hn, hn0, hne, unit_principal_derivative_zero k hd hn0 hu, ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (deriv (fun s => n s j) t) ^ 2 :=
      unit_eigenline_rotation_coercive k hd hn0 hu hgap
    _ = K := hK.symm

end RicciFlow.VolumeDichotomy
