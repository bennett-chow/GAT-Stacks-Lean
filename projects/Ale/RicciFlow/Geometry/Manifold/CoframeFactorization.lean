/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeFamilyUnique
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Actual local factorization of coframe transformation families -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P R Q E F H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Any smooth transformation family with initial-point-independent actual
coframe pullback factors locally through a normalized coordinate family
having the same independence property. The factorization is equality at
every point, on a parameter ball chosen before that point. -/
theorem exists_local_factorization_of_coframe_family
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (c i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y →L[ℝ] E)
    (hinverse : ∀ i, ∀ y ∈ (c i).target, (theta y).IsInvertible)
    (hc : ∀ i, ∀ y ∈ (c i).source,
      (theta (c i y)).comp (mfderiv I 𝓘(ℝ, Q) (c i) y) = omega y)
    (Φ : R → M → M) (p₀ : M)
    (hΦ : ∀ p, ContMDiff 𝓘(ℝ, R) I ∞ (fun t => Φ t p))
    (hΦzero : ∀ p, Φ 0 p = p)
    (hΦpull : ∀ p t,
      (omega (Φ t p)).comp (mfderiv 𝓘(ℝ, R) I (fun s => Φ s p) t) =
      (omega (Φ t p₀)).comp (mfderiv 𝓘(ℝ, R) I (fun s => Φ s p₀) t))
    (hloc : IsLocalDiffeomorphAt 𝓘(ℝ, R) I ∞ (fun t => Φ t p₀) 0)
    (A : P → M → M) {U : Set P} (hU : IsOpen U)
    (hA : ∀ p, ContMDiffOn 𝓘(ℝ, P) I ∞ (fun x => A x p) U)
    (hApull : ∀ p x, x ∈ U →
      (omega (A x p)).comp (mfderiv 𝓘(ℝ, P) I (fun y => A y p) x) =
      (omega (A x p₀)).comp (mfderiv 𝓘(ℝ, P) I (fun y => A y p₀) x))
    {a : P} (ha : a ∈ U) (hbase : ∀ p, A a p = p) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ U ∧ ∃ m : P → R,
      ContDiffOn ℝ ∞ m (ball a r) ∧ m a = 0 ∧
      ∀ x ∈ ball a r, ∀ p, Φ (m x) p = A x p := by
  have hpoint : A a p₀ = Φ 0 p₀ := (hbase p₀).trans (hΦzero p₀).symm
  have hnear : ∀ᶠ x in 𝓝 a, x ∈ U ∧ A x p₀ ∈ hloc.localInverse.source := by
    have hi : hloc.localInverse.source ∈ 𝓝 (A a p₀) :=
      (congrArg (fun y => hloc.localInverse.source ∈ 𝓝 y) hpoint).mpr
        (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
    filter_upwards [hU.mem_nhds ha,
      ((hA p₀).contMDiffAt (hU.mem_nhds ha)).continuousAt.preimage_mem_nhds hi] with x hx hi
    exact ⟨hx, hi⟩
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hnear
  have hsubU : ball a r ⊆ U := fun _ hx => (hsub hx).1
  let m : P → R := fun x => hloc.localInverse (A x p₀)
  have hm : ContDiffOn ℝ ∞ m (ball a r) := contMDiffOn_iff_contDiffOn.mp
    (hloc.contMDiffOn_localInverse.comp ((hA p₀).mono hsubU) (fun _ hx => (hsub hx).2))
  have hmzero : m a = 0 :=
    (congrArg hloc.localInverse hpoint).trans
      (hloc.localInverse_left_inv hloc.localInverse_mem_target)
  let C : P → M → M := fun x p => Φ (m x) p
  have hC (p : M) : ContMDiffOn 𝓘(ℝ, P) I ∞ (fun x => C x p) (ball a r) :=
    (hΦ p).comp_contMDiffOn hm.contMDiffOn
  have hCpull (p : M) (x : P) (hx : x ∈ ball a r) :
      (omega (C x p)).comp (mfderiv 𝓘(ℝ, P) I (fun y => C y p) x) =
      (omega (C x p₀)).comp (mfderiv 𝓘(ℝ, P) I (fun y => C y p₀) x) := by
    have hmd := (hm.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hd (q : M) : mfderiv 𝓘(ℝ, P) I (fun y => C y q) x =
        (mfderiv 𝓘(ℝ, R) I (fun t => Φ t q) (m x)).comp (fderiv ℝ m x) := by
      simpa only [mfderiv_eq_fderiv] using!
        mfderiv_comp x ((hΦ q).mdifferentiableAt (by simp)) hmd.mdifferentiableAt
    change (omega (Φ (m x) p)).comp _ = (omega (Φ (m x) p₀)).comp _
    rw [hd p, hd p₀, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, hΦpull p (m x)]
  refine ⟨r, hr, hsubU, m, hm, hmzero, ?_⟩
  apply eq_of_coframe_pullback_independent_initial c hcover theta htheta omega hinverse hc
    C A p₀ isOpen_ball (convex_ball a r).isPreconnected hC
    (fun p => (hA p).mono hsubU) hCpull (fun p x hx => hApull p x (hsubU hx))
  · intro x hx
    exact hloc.localInverse_right_inv (hsub hx).2
  · exact mem_ball_self hr
  · intro p
    change Φ (m a) p = A a p
    rw [hmzero, hΦzero, hbase]

end LocalCoframe
