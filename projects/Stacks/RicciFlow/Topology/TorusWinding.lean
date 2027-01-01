/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product
import RicciFlow.Topology.CircleWinding

/-! # Loops in the torus are classified by a pair of winding numbers

We model the torus as `T² = S¹ × S¹`, where `S¹ = ℝ/ℤ` is Mathlib's `AddCircle (1 : ℝ)`
(one full turn has length `1`, not `2π`). For a loop `γ` based at `p ∈ T²` its winding pair is

  `w(γ) = (deg(pr₁ ∘ γ), deg(pr₂ ∘ γ)) ∈ ℤ × ℤ`,

where `deg` is the winding number of a loop in the circle defined in
`RicciFlow.Topology.CircleWinding` (lift the loop to `ℝ`; take the displacement of the lift).

Main results (DG Stacks, lower-dimensional topology index, #meridian, #winding, #lift):

* `homotopic_iff`: two loops based at the same point are homotopic relative to their endpoints
  if and only if they have the same winding pair.
* `windingPair_torusLoop`: the loop `t ↦ p + (mt, nt) mod ℤ²`, that is
  `θ ↦ (e^{imθ}, e^{inθ})` up to the base point, has winding pair `(m, n)`. So every pair occurs.
* `exists_equiv`: hence `w` descends to a bijection from the homotopy classes of loops at `p`
  (the fundamental group `π₁(T², p)` as a set) onto `ℤ × ℤ`.
* `windingPair_trans`: the winding pair of a concatenation is the sum, so this bijection is a
  group isomorphism `π₁(T², p) ≅ ℤ²`.

Proof of the converse direction of `homotopic_iff`. In the circle, loops at `x` with the same
winding number are homotopic: their lifts start at the same point and end at the same point of
`ℝ`, so they are homotopic rel endpoints in the simply connected space `ℝ`, and the homotopy
pushes down by `ℝ → ℝ/ℤ` (`IsCoveringMap.homotopicRel_iff_comp`). A loop in a product is the
product of its components, and homotopies of the components combine
(`Path.Homotopic.prodHomotopy`).
-/

open unitInterval RicciFlow.Topology.CircleWinding

namespace RicciFlow.Topology.TorusWinding

/-- The winding pair of a loop `γ` at `p` in the torus `ℝ/ℤ × ℝ/ℤ`: the winding numbers of its
two circle components `pr₁ ∘ γ` and `pr₂ ∘ γ`. A full positive turn in a factor counts `+1`. -/
noncomputable def windingPair {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)} (γ : Path p p) :
    ℤ × ℤ :=
  (windingNumber (γ.map continuous_fst), windingNumber (γ.map continuous_snd))

/-- The `(m, n)` loop at `p`: `t ↦ (p₁ + mt mod 1, p₂ + nt mod 1)`, `t ∈ [0,1]`. In complex
notation, and with `p = 0`, it is `θ ↦ (e^{imθ}, e^{inθ})`. Its endpoints are both `p` because
`m, n` are integers. -/
def torusLoop (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) (m n : ℤ) : Path p p where
  toFun t := (p.1 + ((m * t : ℝ) : AddCircle (1 : ℝ)), p.2 + ((n * t : ℝ) : AddCircle (1 : ℝ)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    have h : ∀ k : ℤ, (((k : ℝ) * 1 : ℝ) : AddCircle (1 : ℝ)) = 0 := fun k => by
      rw [mul_one, AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩
    simp only [Set.Icc.coe_one, h, add_zero]

/-- Converse of homotopy invariance in the circle (the same argument as in the solid-torus
module of the DG Stacks Lean library): loops at `x` with the same winding number are homotopic
relative to the endpoints. Their lifts `Γ₀, Γ₁` from `baseLift x` end at the same point
`baseLift x + w`, so they are homotopic rel endpoints in the simply connected space `ℝ`;
composing that homotopy with `ℝ → ℝ/ℤ` gives the homotopy of the loops. -/
private theorem circle_homotopic_of_windingNumber_eq {x : AddCircle (1 : ℝ)} {γ₀ γ₁ : Path x x}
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

/-- Classification of loops in the torus `ℝ/ℤ × ℝ/ℤ`. Two loops `γ₀, γ₁` based at the same
point are homotopic relative to their endpoints if and only if they have the same winding pair.
Forward: project the homotopy to each factor and use homotopy invariance of the winding number
in the circle (`windingNumber_eq_of_homotopic`). Backward: the two pairs of circle components
are homotopic by the converse in the circle, and a loop in a product is the product of its
components, so the product homotopy (`Path.Homotopic.prodHomotopy`) joins `γ₀` to `γ₁`. -/
theorem homotopic_iff {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)} (γ₀ γ₁ : Path p p) :
    γ₀.Homotopic γ₁ ↔ windingPair γ₀ = windingPair γ₁ := by
  constructor
  · intro h
    exact Prod.ext (windingNumber_eq_of_homotopic (h.map ⟨Prod.fst, continuous_fst⟩))
      (windingNumber_eq_of_homotopic (h.map ⟨Prod.snd, continuous_snd⟩))
  · intro h
    have hf := circle_homotopic_of_windingNumber_eq (congrArg Prod.fst h)
    have hs := circle_homotopic_of_windingNumber_eq (congrArg Prod.snd h)
    have hp := Nonempty.map2 Path.Homotopic.prodHomotopy hf hs
    have e : ∀ γ : Path p p, (γ.map continuous_fst).prod (γ.map continuous_snd) = γ :=
      fun γ => by ext t <;> rfl
    rw [e, e] at hp
    exact hp

/-- The `(m, n)` loop has winding pair `(m, n)`: its first component lifts to
`t ↦ baseLift p₁ + mt`, with displacement `m`, and likewise for the second. In particular
every pair of integers is the winding pair of some loop at `p`. -/
theorem windingPair_torusLoop (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) (m n : ℤ) :
    windingPair (torusLoop p m n) = (m, n) := by
  have h₁ := windingNumber_eq_sub_of_lift ((torusLoop p m n).map continuous_fst)
    ⟨fun t => baseLift p.1 + (m : ℝ) * t, by fun_prop⟩
    (fun t => by simp [torusLoop, coe_baseLift])
  have h₂ := windingNumber_eq_sub_of_lift ((torusLoop p m n).map continuous_snd)
    ⟨fun t => baseLift p.2 + (n : ℝ) * t, by fun_prop⟩
    (fun t => by simp [torusLoop, coe_baseLift])
  refine Prod.ext ?_ ?_
  · exact_mod_cast (by simpa using h₁ : (windingNumber _ : ℝ) = m)
  · exact_mod_cast (by simpa using h₂ : (windingNumber _ : ℝ) = n)

/-- Additivity. The winding pair of the concatenation `γ.trans δ` is the sum of the winding
pairs, componentwise: projection commutes with concatenation (`Path.map_trans`), and the
winding number in the circle is additive (`windingNumber_trans`). -/
theorem windingPair_trans {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)} (γ δ : Path p p) :
    windingPair (γ.trans δ) = windingPair γ + windingPair δ := by
  simp only [windingPair, Path.map_trans, windingNumber_trans, Prod.mk_add_mk]

/-- The winding pair as a map on homotopy classes of loops at `p`. It is well defined by the
forward direction of `homotopic_iff`. -/
noncomputable def windingPairClass (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    Path.Homotopic.Quotient p p → ℤ × ℤ :=
  Quotient.lift (s := Path.Homotopic.setoid p p) windingPair
    (fun _ _ h => (homotopic_iff _ _).mp h)

/-- The winding pair is a bijection from homotopy classes of loops at `p` onto `ℤ × ℤ`.
Injective by the backward direction of `homotopic_iff`; surjective because the `(m, n)` loop
has winding pair `(m, n)` (`windingPair_torusLoop`). -/
theorem windingPairClass_bijective (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    Function.Bijective (windingPairClass p) := by
  refine ⟨fun a b hab => ?_, fun mn => ⟨Path.Homotopic.Quotient.mk (torusLoop p mn.1 mn.2), ?_⟩⟩
  · induction a with | mk γ₀ => ?_
    induction b with | mk γ₁ => ?_
    exact Path.Homotopic.Quotient.eq.mpr ((homotopic_iff γ₀ γ₁).mpr hab)
  · exact windingPair_torusLoop p mn.1 mn.2

/-- Classification of loops in the torus, packaged: the set `π₁(T², p)` of homotopy classes of
loops at `p` is in bijection with `ℤ × ℤ`, by an equivalence sending the class of `γ` to its
winding pair. -/
theorem exists_equiv (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    ∃ e : Path.Homotopic.Quotient p p ≃ ℤ × ℤ,
      ∀ γ : Path p p, e (Path.Homotopic.Quotient.mk γ) = windingPair γ :=
  ⟨Equiv.ofBijective _ (windingPairClass_bijective p), fun _ => rfl⟩

end RicciFlow.Topology.TorusWinding
