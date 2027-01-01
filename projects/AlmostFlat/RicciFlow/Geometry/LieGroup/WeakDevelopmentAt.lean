/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakDevelopmentCoframe
import RicciFlow.Geometry.LieGroup.WeakTranslation
import RicciFlow.Geometry.LieGroup.TrivializedDifferentialComp

/-! # Actual weak developing maps at any basepoint -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set Metric
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  [T2Space G] [I.Boundaryless]

/-- The continuous weak MC form has a normalized actual C¹ development near
any chosen point of its open domain. -/
theorem exists_C1_local_development_of_weak_at
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    {omega : P → P →L[ℝ] E} {U : Set P} (hU : IsOpen U) {x₀ : P} (hx₀ : x₀ ∈ U)
    (homega : ContinuousOn omega U)
    (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ f : P → G,
      ContMDiffOn 𝓘(ℝ, P) I 1 f (ball x₀ r) ∧ f x₀ = 1 ∧
      ∀ x ∈ ball x₀ r, (show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) f x) = omega x := by
  let V := (fun x : P => x + x₀) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hzero : (0 : P) ∈ V := by simpa only [V, mem_preimage, zero_add] using hx₀
  have hcont : ContinuousOn (fun x => omega (x + x₀)) V :=
    homega.comp (continuous_id.add continuous_const).continuousOn (fun _ hx => hx)
  obtain ⟨r, hr, hrV, f, hf, hfzero, hdf⟩ :=
    exists_C1_local_development_of_weak c hc hV hzero hcont (hweak.translate x₀)
  have hshift (x : P) (hx : x ∈ ball x₀ r) : x - x₀ ∈ ball (0 : P) r := by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hx
  have hrU : ball x₀ r ⊆ U := by
    intro x hx
    have h := hrV (hshift x hx)
    simpa only [V, mem_preimage, sub_add_cancel] using h
  refine ⟨r, hr, hrU, (fun x => f (x - x₀)), ?_, ?_, ?_⟩
  · exact hf.comp (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn hshift
  · simpa only [sub_self] using hfzero
  · intro x hx
    have hmd := (hf.contMDiffAt (isOpen_ball.mem_nhds (hshift x hx))).mdifferentiableAt (by simp)
    have hsub : HasMFDerivAt 𝓘(ℝ, P) 𝓘(ℝ, P) (fun y : P => y - x₀) x
        (ContinuousLinearMap.id ℝ P) := by
      simpa only [id_eq] using ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).hasMFDerivAt
    have hd := leftTrivializedDifferential_comp (h := fun y : P => y - x₀)
      (x := x) hmd hsub.mdifferentiableAt
    rw [hsub.mfderiv] at hd
    change (show P →L[ℝ] E from leftTrivializedDifferential
      (I := I) (J := 𝓘(ℝ, P)) (fun x => f (x - x₀)) x) = _ at hd
    ext v
    have hv := congrArg (fun A : P →L[ℝ] E => A v) hd
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      hdf _ (hshift x hx), sub_add_cancel] using! hv

/-- At any basepoint a continuous weak coframe has an actual C¹ development
which is a C¹ local diffeomorphism throughout its produced ball. -/
theorem exists_C1_local_development_of_weak_coframe_at
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    {omega : P → P →L[ℝ] E} {U : Set P} (hU : IsOpen U) {x₀ : P} (hx₀ : x₀ ∈ U)
    (homega : ContinuousOn omega U)
    (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ)
    (hcoframe : ∀ x ∈ U, Function.Bijective (omega x)) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ f : P → G,
      ContMDiffOn 𝓘(ℝ, P) I 1 f (ball x₀ r) ∧ f x₀ = 1 ∧
      ∀ x ∈ ball x₀ r,
        (show P →L[ℝ] E from leftTrivializedDifferential
          (I := I) (J := 𝓘(ℝ, P)) f x) = omega x ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, P) I 1 f x := by
  obtain ⟨r, hr, hrU, f, hf, hfzero, hdf⟩ :=
    exists_C1_local_development_of_weak_at c hc hU hx₀ homega hweak
  refine ⟨r, hr, hrU, f, hf, hfzero, fun x hx => ⟨hdf x hx, ?_⟩⟩
  let e : P ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (omega x).toLinearMap (hcoframe x (hrU hx))).toContinuousLinearEquiv
  apply isLocalDiffeomorphAt_C1_of_leftTrivializedDifferential_equiv f hf isOpen_ball hx e
  intro v
  exact congrArg (fun A : P →L[ℝ] E => A v) (hdf x hx)

end LieGroup
