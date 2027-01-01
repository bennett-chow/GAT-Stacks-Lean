/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Product
import RicciFlow.Topology.CircleWinding

/-! # Loops in the solid torus

We model the solid torus as `D² × S¹`, where `D² = {z ∈ ℂ : |z| ≤ 1}` is the closed unit disk
and `S¹ = ℝ/ℤ` is Mathlib's `AddCircle (1 : ℝ)` (one full turn has length `1`). For a loop `γ`
in `D² × S¹` let `w(γ) ∈ ℤ` be the winding number of its circle component `pr₂ ∘ γ`, as defined
in `RicciFlow.Topology.CircleWinding` (lift to `ℝ`, take the displacement of the lift).

Main results (DG Stacks, lower-dimensional topology index, #meridian, #winding, #lift):

* `homotopic_iff`: two loops at the same base point are homotopic relative to their endpoints
  if and only if their circle components have the same winding number. The disk components
  never obstruct, because the disk is convex, hence contractible, hence simply connected.
* `homotopic_refl_iff`: a loop is null-homotopic if and only if `w(γ) = 0`.
* `windingNumber_boundaryLoop`, `boundaryLoop_homotopic_refl_iff`: the boundary loop
  `t ↦ (e^{2πiat}, bt mod 1)` (that is, `z ↦ (z^a, z^b)` on the unit circle) has winding
  number `b`, so it is null-homotopic in the solid torus if and only if `b = 0`.
* `meridian_homotopic_refl`: the meridian `t ↦ (e^{2πit}, 0)`, which bounds the disk
  `D² × {0}`, is null-homotopic.
* `not_longitude_homotopic_refl`: the longitude `t ↦ (1, t mod 1)` is not null-homotopic.

All loops are based at `(1, 0)`, so no free-homotopy statement is needed.

Proof of the converse direction of `homotopic_iff`. If `w(γ₀) = w(γ₁)`, the lifts of the
circle components start at the same point and end at the same point of `ℝ`. Since `ℝ` is
simply connected they are homotopic relative to the endpoints, and pushing the homotopy down
by `ℝ → ℝ/ℤ` gives a homotopy of the circle components
(`IsCoveringMap.homotopicRel_iff_comp`). The disk components are homotopic because the disk
is simply connected (`Convex.contractibleSpace`). A loop in a product is the product of its
components, and homotopies of components combine (`Path.Homotopic.prodHomotopy`).
-/

open unitInterval RicciFlow.Topology.CircleWinding

namespace RicciFlow.Topology.SolidTorusLoops

/-- The disk `D² = {z ∈ ℂ : |z| ≤ 1}` is contractible, because it is convex and nonempty (it
contains `0`). This is the only fact about the disk factor that is used. -/
instance : ContractibleSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
  (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩

/-- The point `1` of the closed unit disk `D²`. -/
def diskOne : ↥(Metric.closedBall (0 : ℂ) 1) := ⟨1, by simp⟩

/-- The base point `(1, 0)` of the solid torus `D² × S¹`; here `0 ∈ ℝ/ℤ` is the class of the
integers. -/
def basePoint : ↥(Metric.closedBall (0 : ℂ) 1) × AddCircle (1 : ℝ) := (diskOne, 0)

/-- The `(a, b)` boundary loop `t ↦ (e^{2πiat}, bt mod 1)`, `t ∈ [0,1]`, based at `(1, 0)`.
It lies on the boundary torus `∂D² × S¹` and is the curve `z ↦ (z^a, z^b)` read on the unit
circle. Its endpoints are `(1, 0)` because `e^{2πia} = 1` and `b ≡ 0 mod 1` for integers. -/
noncomputable def boundaryLoop (a b : ℤ) : Path basePoint basePoint where
  toFun t := (⟨Complex.exp ((2 * Real.pi * a * t : ℝ) * Complex.I), by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩,
    ((b * t : ℝ) : AddCircle (1 : ℝ)))
  continuous_toFun := by fun_prop
  source' := by
    simp only [Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      AddCircle.coe_zero]
    rfl
  target' := by
    have h : Complex.exp ((2 * Real.pi * a * 1 : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I a]
      push_cast
      ring_nf
    have h' : (((b : ℝ) * 1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [mul_one, AddCircle.coe_eq_zero_iff]
      exact ⟨b, by simp⟩
    simp only [Set.Icc.coe_one, h, h']
    rfl

/-- The meridian `t ↦ (e^{2πit}, 0)`: the boundary circle of the meridian disk `D² × {0}`. -/
noncomputable def meridian : Path basePoint basePoint := boundaryLoop 1 0

/-- The longitude `t ↦ (1, t mod 1)`: once around the core direction `S¹`. -/
noncomputable def longitude : Path basePoint basePoint := boundaryLoop 0 1

/-- The constant loop in the circle has winding number `0`: its lift is constant. -/
theorem windingNumber_refl (x : AddCircle (1 : ℝ)) : windingNumber (Path.refl x) = 0 := by
  have := windingNumber_eq_sub_of_lift (Path.refl x) (ContinuousMap.const _ (baseLift x))
    (fun _ => by simp [coe_baseLift])
  exact_mod_cast (by simpa using this : (windingNumber (Path.refl x) : ℝ) = 0)

/-- Converse of homotopy invariance in the circle: loops at `x` with the same winding number
are homotopic relative to the endpoints. Their lifts `Γ₀, Γ₁` from `baseLift x` end at the
same point (`Γᵢ(1) = Γᵢ(0) + w`), so they are homotopic rel endpoints in the simply connected
space `ℝ`; composing that homotopy with `ℝ → ℝ/ℤ` gives the homotopy of the loops. -/
theorem homotopic_of_windingNumber_eq {x : AddCircle (1 : ℝ)} {γ₀ γ₁ : Path x x}
    (h : windingNumber γ₀ = windingNumber γ₁) : γ₀.Homotopic γ₁ := by
  have h1 : lift γ₀ 1 = lift γ₁ 1 := by
    have e₀ := windingNumber_spec γ₀
    have e₁ := windingNumber_spec γ₁
    rw [lift_zero] at e₀ e₁
    rw [h] at e₀
    linarith
  let P₀ : Path (baseLift x) (lift γ₀ 1) := ⟨lift γ₀, lift_zero γ₀, rfl⟩
  let P₁ : Path (baseLift x) (lift γ₀ 1) := ⟨lift γ₁, lift_zero γ₁, h1.symm⟩
  have hP : P₀.Homotopic P₁ := SimplyConnectedSpace.paths_homotopic _ _
  have hc := (isCoveringMap_coe.homotopicRel_iff_comp (f₀ := lift γ₀) (f₁ := lift γ₁)
    (S := {0, 1}) ⟨0, by simp, by rw [lift_zero, lift_zero]⟩).mp hP
  have e : ∀ γ : Path x x,
      ContinuousMap.comp ⟨_, isCoveringMap_coe.continuous⟩ (lift γ) = γ.toContinuousMap :=
    fun γ => ContinuousMap.ext (coe_lift_apply γ)
  rw [e, e] at hc
  exact hc

/-- Classification of loops in the solid torus `D² × S¹`. Two loops `γ₀, γ₁` based at the
same point are homotopic relative to their endpoints if and only if their circle components
have the same winding number. Forward: project the homotopy to `S¹` and use homotopy
invariance of the winding number. Backward: the circle components are homotopic by
`homotopic_of_windingNumber_eq`, the disk components because `D²` is simply connected, and a
loop in a product is the product of its components. -/
theorem homotopic_iff {p : ↥(Metric.closedBall (0 : ℂ) 1) × AddCircle (1 : ℝ)}
    (γ₀ γ₁ : Path p p) :
    γ₀.Homotopic γ₁ ↔
      windingNumber (γ₀.map continuous_snd) = windingNumber (γ₁.map continuous_snd) := by
  constructor
  · intro h
    exact windingNumber_eq_of_homotopic (h.map ⟨Prod.snd, continuous_snd⟩)
  · intro h
    have hs := homotopic_of_windingNumber_eq h
    have hf : (γ₀.map continuous_fst).Homotopic (γ₁.map continuous_fst) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have hp := Nonempty.map2 Path.Homotopic.prodHomotopy hf hs
    have e : ∀ γ : Path p p, (γ.map continuous_fst).prod (γ.map continuous_snd) = γ :=
      fun γ => by ext t <;> rfl
    rw [e, e] at hp
    exact hp

/-- A loop in the solid torus is null-homotopic (homotopic rel endpoints to the constant
loop) if and only if its circle component has winding number `0`. -/
theorem homotopic_refl_iff {p : ↥(Metric.closedBall (0 : ℂ) 1) × AddCircle (1 : ℝ)}
    (γ : Path p p) :
    γ.Homotopic (Path.refl p) ↔ windingNumber (γ.map continuous_snd) = 0 := by
  rw [homotopic_iff]
  have hr : windingNumber ((Path.refl p).map continuous_snd) = 0 := by
    rw [← windingNumber_refl p.2]
    rfl
  rw [hr]

/-- The circle component `t ↦ bt mod 1` of the `(a, b)` boundary loop has winding number `b`:
its lift to `ℝ` is `t ↦ bt`, with displacement `b`. -/
theorem windingNumber_boundaryLoop (a b : ℤ) :
    windingNumber ((boundaryLoop a b).map continuous_snd) = b := by
  have := windingNumber_eq_sub_of_lift ((boundaryLoop a b).map continuous_snd)
    ⟨fun t => (b : ℝ) * t, by fun_prop⟩ (fun t => rfl)
  exact_mod_cast (by simpa using this : (windingNumber _ : ℝ) = b)

/-- The `(a, b)` boundary loop `z ↦ (z^a, z^b)` is null-homotopic in the solid torus if and
only if `b = 0`; the disk exponent `a` plays no role. -/
theorem boundaryLoop_homotopic_refl_iff (a b : ℤ) :
    (boundaryLoop a b).Homotopic (Path.refl basePoint) ↔ b = 0 := by
  rw [homotopic_refl_iff, windingNumber_boundaryLoop]

/-- The meridian is null-homotopic in the solid torus (it bounds the meridian disk). -/
theorem meridian_homotopic_refl : meridian.Homotopic (Path.refl basePoint) :=
  (boundaryLoop_homotopic_refl_iff 1 0).mpr rfl

/-- The longitude is not null-homotopic in the solid torus: its winding number is `1 ≠ 0`. -/
theorem not_longitude_homotopic_refl : ¬ longitude.Homotopic (Path.refl basePoint) :=
  fun h => one_ne_zero ((boundaryLoop_homotopic_refl_iff 0 1).mp h)

end RicciFlow.Topology.SolidTorusLoops
