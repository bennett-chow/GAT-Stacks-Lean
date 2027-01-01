/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.ZMultiples

/-! # The winding number of a loop in the circle

We model the circle as `S¹ = ℝ/ℤ` (Mathlib's `AddCircle (1 : ℝ)`), so one full turn has
length `1`, not `2π`. The quotient map `ℝ → ℝ/ℤ` is a covering map. Hence a loop `γ` based at a
point `x` of the circle, parametrized by `[0,1]`, lifts to a continuous path `Γ : [0,1] → ℝ`
with `Γ(t) mod 1 = γ(t)`. Both endpoints of `Γ` lie over `x`, so `Γ(1) − Γ(0)` is an integer.
This integer is the winding number `windingNumber γ`. With the orientation of `ℝ`, the loop
`t ↦ t mod 1` goes once around in the positive direction.

Main results (DG Stacks, lower-dimensional topology index, #winding, #lift; used by
three-manifolds#cut):

* `windingNumber_eq_sub_of_lift`: every lift `Γ` gives the same number `Γ(1) − Γ(0)`; the
  choice of the starting point of the lift does not matter.
* `windingNumber_eq_of_homotopic`: loops homotopic relative to their endpoints have the same
  winding number.
* `windingNumber_trans`: the winding number of the concatenation `γ · δ` is the sum.
* `windingNumber_standardLoop`: the loop `t ↦ t mod 1` has winding number `1`.

The proofs use Mathlib's path lifting for covering maps (`IsCoveringMap.liftPath`) and its
homotopy invariance (`IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel`).
-/

open unitInterval

namespace RicciFlow.Topology.CircleWinding

/-- The quotient map `ℝ → ℝ/ℤ`, `s ↦ s mod 1`, is a covering map. This is the only
topological input: it gives existence and uniqueness of lifts of paths. -/
theorem isCoveringMap_coe : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  AddCircle.isCoveringMap_coe 1

/-- A chosen real number `s` with `s mod 1 = x`. It is the starting point of the lift used
to define the winding number; `windingNumber_eq_sub_of_lift` shows the choice is irrelevant. -/
noncomputable def baseLift (x : AddCircle (1 : ℝ)) : ℝ :=
  Classical.choose (QuotientAddGroup.mk_surjective x)

/-- The chosen real number `baseLift x` lies over `x`. -/
theorem coe_baseLift (x : AddCircle (1 : ℝ)) : ((baseLift x : ℝ) : AddCircle (1 : ℝ)) = x :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective x)

/-- The lift of a loop `γ` based at `x` to `ℝ`: the unique continuous `Γ : [0,1] → ℝ` with
`Γ(t) mod 1 = γ(t)` for all `t` and `Γ(0) = baseLift x`. -/
noncomputable def lift {x : AddCircle (1 : ℝ)} (γ : Path x x) : C(I, ℝ) :=
  isCoveringMap_coe.liftPath γ.toContinuousMap (baseLift x)
    (by simp [coe_baseLift])

/-- The lift lies over the loop: `lift γ t mod 1 = γ t`. -/
theorem coe_lift_apply {x : AddCircle (1 : ℝ)} (γ : Path x x) (t : I) :
    ((lift γ t : ℝ) : AddCircle (1 : ℝ)) = γ t :=
  congr_fun (isCoveringMap_coe.liftPath_lifts _ _ _) t

/-- The lift starts at the chosen point `baseLift x`. -/
theorem lift_zero {x : AddCircle (1 : ℝ)} (γ : Path x x) : lift γ 0 = baseLift x :=
  isCoveringMap_coe.liftPath_zero _ _ _

/-- The displacement `Γ(1) − Γ(0)` of the lift is an integer, because both endpoints of the
lift lie over the base point `x` (here `γ 0 = γ 1 = x` is used). -/
theorem lift_sub_mem (x : AddCircle (1 : ℝ)) (γ : Path x x) :
    ∃ n : ℤ, (n : ℝ) = lift γ 1 - lift γ 0 := by
  have h : ((lift γ 1 - lift γ 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, coe_lift_apply, coe_lift_apply, γ.source, γ.target, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  exact ⟨n, by simpa using hn⟩

/-- The winding number of a loop `γ` based at `x` in the circle `ℝ/ℤ`: the integer
`Γ(1) − Γ(0)`, where `Γ` is a lift of `γ` to `ℝ`. A full positive turn counts `+1`. -/
noncomputable def windingNumber {x : AddCircle (1 : ℝ)} (γ : Path x x) : ℤ :=
  Classical.choose (lift_sub_mem x γ)

/-- The winding number equals the displacement of the chosen lift, as a real number. -/
theorem windingNumber_spec {x : AddCircle (1 : ℝ)} (γ : Path x x) :
    (windingNumber γ : ℝ) = lift γ 1 - lift γ 0 :=
  Classical.choose_spec (lift_sub_mem x γ)

/-- The standard loop `t ↦ t mod 1` at `0`, going once around the circle in the positive
direction. -/
def standardLoop : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  source' := by simp
  target' := by simp

/-- Independence of the lift. If `Γ : [0,1] → ℝ` is any continuous path with
`Γ(t) mod 1 = γ(t)` for all `t`, then `windingNumber γ = Γ(1) − Γ(0)`. Proof: `Γ − Γ(0) +
baseLift x` is a lift starting at `baseLift x` (because `Γ(0) mod 1 = γ 0 = x`), so by
uniqueness of lifts it is the chosen lift, and it has the same displacement as `Γ`. -/
theorem windingNumber_eq_sub_of_lift {x : AddCircle (1 : ℝ)} (γ : Path x x) (Γ : C(I, ℝ))
    (hΓ : ∀ t, (Γ t : AddCircle (1 : ℝ)) = γ t) :
    (windingNumber γ : ℝ) = Γ 1 - Γ 0 := by
  let Γ' : C(I, ℝ) := ⟨fun t => Γ t - Γ 0 + baseLift x, by fun_prop⟩
  have hΓ' : Γ' = lift γ := by
    refine (isCoveringMap_coe.eq_liftPath_iff' _).mpr ⟨funext fun t => ?_, ?_⟩
    · simp only [Function.comp_apply, Γ', ContinuousMap.coe_mk, AddCircle.coe_add,
        AddCircle.coe_sub, hΓ, coe_baseLift, γ.source]
      simp
    · simp [Γ']
  rw [windingNumber_spec, ← hΓ']
  simp [Γ']

/-- Homotopy invariance. Loops at `x` that are homotopic relative to the endpoints `{0, 1}`
have equal winding numbers: lifts of homotopic paths with the same start have the same end
(`IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel`). -/
theorem windingNumber_eq_of_homotopic {x : AddCircle (1 : ℝ)} {γ₀ γ₁ : Path x x}
    (h : γ₀.Homotopic γ₁) : windingNumber γ₀ = windingNumber γ₁ := by
  have h1 : lift γ₀ 1 = lift γ₁ 1 :=
    isCoveringMap_coe.liftPath_apply_one_eq_of_homotopicRel h _ _ _
  have := windingNumber_spec γ₀
  rw [h1, lift_zero, ← lift_zero γ₁, ← windingNumber_spec] at this
  exact_mod_cast this

/-- Additivity. The concatenation `γ.trans δ` (first `γ`, then `δ`, each at double speed)
has winding number `windingNumber γ + windingNumber δ`. Proof: follow the lift `Γ` of `γ` by
the lift of `δ` translated by the integer `Γ(1) − lift δ 0`; this is a lift of `γ.trans δ`,
and its displacement is the sum of the two displacements. -/
theorem windingNumber_trans {x : AddCircle (1 : ℝ)} (γ δ : Path x x) :
    windingNumber (γ.trans δ) = windingNumber γ + windingNumber δ := by
  let P₁ : Path (lift γ 0) (lift γ 1) := ⟨lift γ, rfl, rfl⟩
  let c : ℝ := lift γ 1 - lift δ 0
  let P₂ : Path (lift γ 1) (lift δ 1 + c) :=
    ⟨⟨fun t => lift δ t + c, by fun_prop⟩, by simp [c], rfl⟩
  have key := windingNumber_eq_sub_of_lift (γ.trans δ) (P₁.trans P₂).toContinuousMap ?_
  · rw [← Int.cast_inj (α := ℝ)]
    push_cast
    rw [key, windingNumber_spec γ, windingNumber_spec δ, Path.coe_toContinuousMap,
      Path.source, Path.target]
    simp only [c]
    ring
  · intro t
    simp only [Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs with ht
    · exact coe_lift_apply γ _
    · simp only [P₂, c, Path.coe_mk', ContinuousMap.coe_mk, AddCircle.coe_add,
        AddCircle.coe_sub, coe_lift_apply, γ.target, δ.source, sub_self, add_zero]

/-- Normalization. The loop `t ↦ t mod 1` has winding number `1`: its lift is `t ↦ t`. -/
theorem windingNumber_standardLoop : windingNumber standardLoop = 1 := by
  have := windingNumber_eq_sub_of_lift standardLoop ⟨fun t => (t : ℝ), continuous_subtype_val⟩
    (fun t => rfl)
  exact_mod_cast (by simpa using this : (windingNumber standardLoop : ℝ) = 1)

end RicciFlow.Topology.CircleWinding
