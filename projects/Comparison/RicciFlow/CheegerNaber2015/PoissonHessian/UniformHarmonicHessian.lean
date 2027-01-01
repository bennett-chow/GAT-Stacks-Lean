/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HarmonicFunctions

/-! # Uniform interior Hessian Hölder estimates before choosing a harmonic comparison -/

noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Operator Geometry.Connection
universe u

private structure Sample (n : ℕ) (m L r V A : ℝ) where
  carrier : Type u
  [top : TopologicalSpace carrier]
  [charts : ChartedSpace (Coordinates n) carrier]
  [smooth : IsManifold (𝓡 n) ∞ carrier]
  [hausdorff : T2Space carrier]
  [sigmaCompact : SigmaCompactSpace carrier]
  metric : SmoothRiemannianMetric (𝓡 n) carrier
  center : carrier
  chart : OpenPartialHomeomorph (Coordinates n) carrier
  elliptic : IsEllipticChart metric m L center r chart
  scalar : carrier → ℝ
  scalar_smooth : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ scalar (chart '' ball 0 r)
  scalar_harmonic : ∀ x ∈ chart '' ball 0 r, laplacian (LeviCivita metric) metric scalar x = 0
  size : ∀ z ∈ ball 0 r, |scalar (chart z)| ≤ V
  gradient : ∀ z ∈ ball 0 r, Real.sqrt (normGradSqFun metric scalar (chart z)) ≤ A

attribute [instance] Sample.top Sample.charts Sample.smooth Sample.hausdorff Sample.sigmaCompact

private def BoundedHessian {n : ℕ} (u : Coordinates n → ℝ) (ρ : ℝ) (K α : ℝ≥0) :=
  (∀ x ∈ closedBall 0 ρ, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) ∧
    HolderOnWith K α (fderiv ℝ (fderiv ℝ u)) (closedBall 0 ρ)

private theorem exists_uniform_harmonic_hessian_samples {n : ℕ}
    [NeZero (Module.finrank ℝ (Coordinates n))] {m L r V A : ℝ} (hr : 0 < r)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ ∃ K : ℝ≥0, ∀ s : Sample.{u} n m L r V A,
      BoundedHessian (s.scalar ∘ s.chart) t K α := by
  classical
  by_contra! hfail
  let ρ (i : ℕ) : ℝ := r / (i+2)
  have hp (i : ℕ) : 0 < ρ i := by dsimp only [ρ]; positivity
  have hsmall (i : ℕ) : ρ i < r := by
    dsimp only [ρ]
    exact div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  choose S hS using fun i => hfail (ρ i) (hp i) (hsmall i) (i : ℝ≥0)
  obtain ⟨t,ht,_,K,H⟩ := exists_local_hessian_holderBound_of_harmonic
    (fun i => (S i).elliptic) (fun i => (S i).scalar) (fun i => (S i).scalar_smooth)
    (fun i => (S i).scalar_harmonic) (fun i => (S i).size) (fun i => (S i).gradient) hα hα'
  obtain ⟨j,hj⟩ := exists_nat_gt (max (K : ℝ) (r/t))
  have hk : K ≤ (j : ℝ≥0) := by exact_mod_cast ((le_max_left _ _).trans hj.le : (K:ℝ)≤j)
  have hrj : ρ j ≤ t := by
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ)+2)).mpr
    have h₁ := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hj.le)
    linarith
  have hsub := closedBall_subset_closedBall (x := (0 : Coordinates n)) hrj
  exact hS j ⟨fun x hx => ((H j).1 x (hsub hx)).trans (by exact_mod_cast hk),
    (((H j).2).mono hsub).mono_const hk⟩

/-- The interior radius and the Hölder constant are chosen solely from dimension, chart
ellipticity, chart radius, scalar and gradient bounds, and the Hölder exponent. -/
theorem exists_uniform_harmonic_hessian {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
    (m L V A : ℝ) {r : ℝ} (hr : 0 < r) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ ∃ K : ℝ≥0,
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
      {φ : OpenPartialHomeomorph (Coordinates n) M}, IsEllipticChart g m L o r φ →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' ball 0 r) →
      (∀ x ∈ φ '' ball 0 r, laplacian (LeviCivita g) g f x = 0) →
      (∀ z ∈ ball 0 r, |f (φ z)| ≤ V) →
      (∀ z ∈ ball 0 r, Real.sqrt (normGradSqFun g f (φ z)) ≤ A) →
      (∀ x ∈ closedBall 0 t, ‖fderiv ℝ (fderiv ℝ (f ∘ φ)) x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ (fderiv ℝ (f ∘ φ))) (closedBall 0 t) := by
  obtain ⟨t,ht,htr,K,H⟩ := exists_uniform_harmonic_hessian_samples.{u}
    (n := n) (m := m) (L := L) (V := V) (A := A) hr hα hα'
  refine ⟨t,ht,htr,K,?_⟩
  intro M _ _ _ _ _ g o φ he f hf hh hv hg
  exact H ⟨M,g,o,φ,he,f,hf,hh,hv,hg⟩

end DifferentialGeometry.PoissonHessian
