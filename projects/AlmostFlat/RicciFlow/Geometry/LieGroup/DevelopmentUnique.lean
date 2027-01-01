/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InverseDifferential
import RicciFlow.Geometry.Manifold.ZeroDerivativeTarget
import Mathlib.Topology.LocallyConstant.Basic

/-! # Uniqueness of actual Maurer–Cartan developments

Equality of actual logarithmic differentials makes the right quotient locally
constant. Only differentiability is required, so this uniqueness result also
applies to the later continuous-coefficient development once constructed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Equality of actual logarithmic differentials implies local constancy of the
right quotient, without a coframe or flatness assumption. -/
theorem eventually_mul_inv_eq_of_leftTrivializedDifferential_eq {f g : P → G}
    {U : Set P} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℝ, P) I f U) (hg : MDifferentiableOn 𝓘(ℝ, P) I g U)
    (hd : ∀ x ∈ U, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x =
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) g x) {p : P} (hp : p ∈ U) :
    ∀ᶠ x in 𝓝 p, f x * (g x)⁻¹ = f p * (g p)⁻¹ := by
  have hi (x : P) (hx : x ∈ U) :
      MDifferentiableAt 𝓘(ℝ, P) I (fun y => (g y)⁻¹) x :=
    ((contMDiff_inv (I := I) (n := ∞)).mdifferentiableAt (by simp)).comp x
      ((hg x hx).mdifferentiableAt (hU.mem_nhds hx))
  have hq (x : P) (hx : x ∈ U) :
      MDifferentiableAt 𝓘(ℝ, P) I (fun y => f y * (g y)⁻¹) x :=
    ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp x
      (((hf x hx).mdifferentiableAt (hU.mem_nhds hx)).prodMk (hi x hx))
  apply Manifold.eventually_eq_of_mfderiv_eq_zero hU
    (fun x hx => (hq x hx).mdifferentiableWithinAt) _ hp
  intro x hx
  have hzero := leftTrivializedDifferential_mul_inv
    ((hf x hx).mdifferentiableAt (hU.mem_nhds hx))
    ((hg x hx).mdifferentiableAt (hU.mem_nhds hx))
  rw [hd x hx, sub_self, ContinuousLinearMap.comp_zero] at hzero
  ext v
  have hh := leftTranslate_leftTrivializedDifferential
    (I := I) (J := 𝓘(ℝ, P)) (fun y => f y * (g y)⁻¹) x v
  rw [hzero] at hh
  exact hh.symm.trans (map_zero (leftTranslateTangentEquiv (I := I) (f x * (g x)⁻¹)))

/-- Any two developments differ locally by a uniquely specified left translation. -/
theorem eventually_eq_left_mul_of_leftTrivializedDifferential_eq {f g : P → G}
    {U : Set P} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℝ, P) I f U) (hg : MDifferentiableOn 𝓘(ℝ, P) I g U)
    (hd : ∀ x ∈ U, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x =
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) g x) {p : P} (hp : p ∈ U) :
    ∀ᶠ x in 𝓝 p, f x = (f p * (g p)⁻¹) * g x := by
  filter_upwards [eventually_mul_inv_eq_of_leftTrivializedDifferential_eq hU hf hg hd hp]
    with x hx
  calc f x = (f x * (g x)⁻¹) * g x := by simp [mul_assoc]
    _ = (f p * (g p)⁻¹) * g x := congrArg (fun a => a * g x) hx

/-- Developments with the same value and logarithmic differential have the same germ. -/
theorem eventually_eq_of_leftTrivializedDifferential_eq {f g : P → G}
    {U : Set P} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℝ, P) I f U) (hg : MDifferentiableOn 𝓘(ℝ, P) I g U)
    (hd : ∀ x ∈ U, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x =
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) g x) {p : P} (hp : p ∈ U)
    (hpfg : f p = g p) : f =ᶠ[𝓝 p] g := by
  change ∀ᶠ x in 𝓝 p, f x = g x
  simpa only [hpfg, mul_inv_cancel, one_mul] using
    eventually_eq_left_mul_of_leftTrivializedDifferential_eq hU hf hg hd hp

/-- On a preconnected open domain, the left translation relating two developments
is fixed by their values at any one point. -/
theorem eq_left_mul_of_leftTrivializedDifferential_eq {f g : P → G}
    {U : Set P} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : MDifferentiableOn 𝓘(ℝ, P) I f U) (hg : MDifferentiableOn 𝓘(ℝ, P) I g U)
    (hd : ∀ x ∈ U, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x =
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) g x)
    {p x : P} (hp : p ∈ U) (hx : x ∈ U) : f x = (f p * (g p)⁻¹) * g x := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  have hc : IsLocallyConstant (fun y : U => f y * (g y)⁻¹) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro y
    exact (continuous_subtype_val.continuousAt (x := y)).tendsto.eventually
      (eventually_mul_inv_eq_of_leftTrivializedDifferential_eq hU hf hg hd y.property)
  have hquot := hc.apply_eq_of_preconnectedSpace (⟨x, hx⟩ : U) (⟨p, hp⟩ : U)
  calc f x = (f x * (g x)⁻¹) * g x := by simp [mul_assoc]
    _ = (f p * (g p)⁻¹) * g x := congrArg (fun a => a * g x) hquot

/-- Normalized developments with the same actual logarithmic differential agree
on a preconnected open domain. -/
theorem eqOn_of_leftTrivializedDifferential_eq {f g : P → G}
    {U : Set P} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : MDifferentiableOn 𝓘(ℝ, P) I f U) (hg : MDifferentiableOn 𝓘(ℝ, P) I g U)
    (hd : ∀ x ∈ U, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x =
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) g x)
    {p : P} (hp : p ∈ U) (hpfg : f p = g p) : EqOn f g U := by
  intro x hx
  simpa only [hpfg, mul_inv_cancel, one_mul] using
    eq_left_mul_of_leftTrivializedDifferential_eq hU hconn hf hg hd hp hx

end LieGroup
