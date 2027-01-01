/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.MaurerCartanCoordinates

/-! # Parameter variation of actual invariant group ODEs

The time component of the actual logarithmic derivative equals the supplied ODE
velocity. The transverse derivative consequently satisfies the actual variation
equation, with the canonical bracket and its sign fixed by Maurer–Cartan.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Filter
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] in
/-- The actual time logarithmic derivative is exactly the invariant ODE velocity. -/
theorem leftTrivializedDifferential_time_eq_of_ode (γ : ℝ × P → G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ) (t : ℝ) (x : P) (b : E)
    (hode : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, x)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) b (γ (t, x))))) :
    leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P)) γ (t, x) (1, 0) = b := by
  have hl : HasFDerivAt (fun s : ℝ => (s, x)) (ContinuousLinearMap.inl ℝ ℝ P) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hd := (hγ.mdifferentiableAt (by simp) (x := (t, x))).hasMFDerivAt.comp t
    hl.hasMFDerivAt
  have he := congrArg (fun A : ℝ →L[ℝ] TangentSpace I (γ (t, x)) => A 1)
    (hd.mfderiv.symm.trans hode.mfderiv)
  have he' : mfderiv 𝓘(ℝ, ℝ × P) I γ (t, x) (1, 0) =
      mulInvariantVectorField (I := I) b (γ (t, x)) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.smulRight_apply, one_smul, one_apply_eq_self] using! he
  change maurerCartan (I := I) (γ (t, x))
    (mfderiv 𝓘(ℝ, ℝ × P) I γ (t, x) (1, 0)) = b
  rw [he', maurerCartan_mulInvariantVectorField]

omit [FiniteDimensional ℝ E] in
/-- A constant initial slice has zero actual logarithmic parameter derivative. -/
theorem leftTrivializedDifferential_parameter_eq_zero_of_initial
    (γ : ℝ × P → G) (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ)
    (g : G) (hzero : ∀ x, γ (0, x) = g) (x v : P) :
    leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P)) γ (0, x) (0, v) = 0 := by
  have hl : HasFDerivAt (fun y : P => ((0 : ℝ), y))
      (ContinuousLinearMap.inr ℝ ℝ P) x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hd := (hγ.mdifferentiableAt (by simp) (x := (0, x))).hasMFDerivAt.comp x
    hl.hasMFDerivAt
  have hc : HasMFDerivAt 𝓘(ℝ, P) I (fun y => γ (0, y)) x 0 := by
    convert! (hasMFDerivAt_const (I := 𝓘(ℝ, P)) (I' := I) g x) using 1
    exact funext hzero
  have he := congrArg (fun A : P →L[ℝ] TangentSpace I (γ (0, x)) => A v)
    (hd.mfderiv.symm.trans hc.mfderiv)
  change mfderiv 𝓘(ℝ, ℝ × P) I γ (0, x) (0, v) = 0 at he
  change maurerCartan (I := I) (γ (0, x))
    (mfderiv 𝓘(ℝ, ℝ × P) I γ (0, x) (0, v)) = 0
  rw [he, map_zero]

variable [FiniteDimensional ℝ P] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The actual transverse logarithmic derivative satisfies the parameter
variation equation on any open set where the original group ODE holds. -/
theorem hasDerivAt_leftTrivializedDifferential_parameter
    (γ : ℝ × P → G) (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ)
    (b : ℝ × P → E) {S : Set (ℝ × P)} (hS : IsOpen S)
    (hode : ∀ q ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (b q) (γ q))))
    {t : ℝ} {x : P} (htx : (t, x) ∈ S) (v : P) :
    HasDerivAt (fun s => (show E from
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P)) γ (s, x) (0, v)))
      (fderiv ℝ b (t, x) (0, v) -
        (show E from (⁅(show GroupLieAlgebra I G from b (t, x)),
          leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P)) γ (t, x) (0, v)⁆ :
            GroupLieAlgebra I G))) t := by
  have hb : (fun q => (show E from leftTrivializedDifferential
      (I := I) (J := 𝓘(ℝ, ℝ × P)) γ q (1, 0))) =ᶠ[𝓝 (t, x)] b := by
    filter_upwards [hS.mem_nhds htx] with q hq
    exact leftTrivializedDifferential_time_eq_of_ode γ hγ q.1 q.2 (b q) (hode q hq)
  have hm := fderiv_leftTrivializedDifferential_sub γ hγ (t, x) (1, 0) (0, v)
  rw [hb.fderiv_eq] at hm
  have hb₀ : leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P))
      γ (t, x) (1, 0) = (show GroupLieAlgebra I G from b (t, x)) := hb.self_of_nhds
  rw [hb₀] at hm
  have hl : HasFDerivAt (fun s : ℝ => (s, x)) (ContinuousLinearMap.inl ℝ ℝ P) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hd := ((contDiff_leftTrivializedDifferential_apply γ hγ (0, v)).differentiable
    (by simp) (t, x)).hasFDerivAt.comp t hl
  have he := sub_eq_iff_eq_add.mp hm
  apply hd.hasDerivAt.congr_deriv
  change fderiv ℝ (fun q => (show E from leftTrivializedDifferential
    (I := I) (J := 𝓘(ℝ, ℝ × P)) γ q (0, v))) (t, x) (1, 0) = _
  rw [he]
  abel

end LieGroup
