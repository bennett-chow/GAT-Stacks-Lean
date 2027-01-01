/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SmoothDevelopment
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-! # Smooth developing maps of coframes are actual local diffeomorphisms -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [T2Space G] [I.Boundaryless]
private local instance : CompleteSpace P := FiniteDimensional.complete ℝ P

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- An invertible actual logarithmic differential gives an actual smooth local
inverse by the manifold inverse function theorem. -/
theorem isLocalDiffeomorphAt_of_leftTrivializedDifferential_equiv
    (f : P → G) (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) (x : P) (e : P ≃L[ℝ] E)
    (he : ∀ v : P, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v = e v) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ f x := by
  let A : P ≃L[ℝ] E := e.trans
    (show E ≃L[ℝ] E from leftTranslateTangentEquiv (I := I) (f x))
  have hd : mfderiv 𝓘(ℝ, P) I f x = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change P at v
    apply (maurerCartan (I := I) (f x)).injective
    change leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v =
      (leftTranslateTangentEquiv (I := I) (f x)).symm
        (leftTranslateTangentEquiv (I := I) (f x) (e v))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact he v
  exact isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv f hf.contMDiffOn
    isOpen_univ x (Set.mem_univ x) A
    ((hf.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.congr_mfderiv hd)

/-- A smooth flat coframe has a normalized actual developing map which is a
smooth local diffeomorphism throughout a produced neighborhood. -/
theorem exists_smooth_local_development_of_coframe (omega : P → P →L[ℝ] E)
    (homega : ContDiff ℝ ∞ omega) {V : Set P} (hV : IsOpen V) (h₀V : (0 : P) ∈ V)
    (hflat : ∀ x ∈ V, ∀ u v, maurerCartanDefect (I := I) (G := G) omega x u v = 0)
    (hcoframe : ∀ x ∈ V, Function.Bijective (omega x)) :
    ∃ (f : P → G) (U : Set P), IsOpen U ∧ (0 : P) ∈ U ∧ U ⊆ V ∧
      ContMDiff 𝓘(ℝ, P) I ∞ f ∧ f 0 = 1 ∧
      ∀ x ∈ U, (∀ v : P, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P))
        f x v = omega x v) ∧ IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ f x := by
  obtain ⟨f, U, hU, h₀U, hUV, hf, hf₀, hdf⟩ :=
    exists_smooth_local_development (I := I) (G := G) omega homega hV h₀V hflat
  refine ⟨f, U, hU, h₀U, hUV, hf, hf₀, fun x hx => ⟨hdf x hx, ?_⟩⟩
  let e : P ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (omega x).toLinearMap (hcoframe x (hUV hx))).toContinuousLinearEquiv
  exact isLocalDiffeomorphAt_of_leftTrivializedDifferential_equiv f hf x e (hdf x hx)

end LieGroup
