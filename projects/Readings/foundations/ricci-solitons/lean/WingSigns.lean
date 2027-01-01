/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith

/-! # Recovering the tip representation from points moved by single sign changes

Use the inverse exponential of the smooth metric near the tip to obtain
vectors `v j`. Each is moved by exactly one generator. The result below
recovers a simultaneous orthonormal frame and a vanishing criterion for
mixed components of invariant bilinear forms. Extending the initial
isometries to the Ricci flow is a separate geometric input.
The last two statements compare distances through two
limits and establish surjectivity from estimates on a dense set of labels.
-/

open Module NormedSpace Filter
open scoped Topology

namespace RicciFlow.Geometry.WingSigns

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- BEGIN READER reversed
theorem reversed (A : E ≃ₗᵢ[ℝ] E) (v : E) (h : A (A v) = v) :
    A (normalize (v - A v)) = -normalize (v - A v) := by
  rw [NormedSpace.normalize, map_smul, map_sub, h, ← neg_sub v, smul_neg]
-- END READER reversed

-- BEGIN READER unchanged
theorem unchanged (A B : E ≃ₗᵢ[ℝ] E) (v : E)
    (h : A (B v) = B (A v)) (hv : A v = v) :
    A (normalize (v - B v)) = normalize (v - B v) := by
  rw [NormedSpace.normalize, map_smul, map_sub, h, hv]
-- END READER unchanged

-- BEGIN READER perpendicular
theorem perpendicular (A : E ≃ₗᵢ[ℝ] E) (x y : E) (hx : A x = -x) (hy : A y = y) :
    inner ℝ x y = 0 := by
  have h := A.inner_map_map x y
  rw [hx, hy, inner_neg_left] at h
  linarith
-- END READER perpendicular

-- BEGIN READER frame
theorem frame [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ E]
    (A : ι → E ≃ₗᵢ[ℝ] E) (v : ι → E)
    (hdim : Fintype.card ι = finrank ℝ E)
    (hsq : ∀ i x, A i (A i x) = x)
    (hcomm : ∀ i j x, A i (A j x) = A j (A i x))
    (hmove : ∀ i, A i (v i) ≠ v i)
    (hfix : ∀ i j, i ≠ j → A i (v j) = v j) :
    ∃ b : Basis ι ℝ E, Orthonormal ℝ b ∧
      (∀ i, b i = normalize (v i - A i (v i))) ∧
      (∀ i, A i (b i) = -b i) ∧
      (∀ i j, i ≠ j → A i (b j) = b j) := by
  let w (i : ι) := normalize (v i - A i (v i))
  have odd (i : ι) : A i (w i) = -w i :=
    reversed (A i) (v i) (hsq i _)
  have even (i j : ι) (h : i ≠ j) : A i (w j) = w j :=
    unchanged (A i) (A j) (v j) (hcomm i j _) (hfix i j h)
  have ortho : Orthonormal ℝ w := by
    refine ⟨fun i => norm_normalize (sub_ne_zero.mpr (hmove i).symm), ?_⟩
    intro i j hij
    exact perpendicular (A i) _ _ (odd i) (even i j hij)
  refine ⟨basisOfOrthonormalOfCardEqFinrank ortho hdim, ?_⟩
  rw [coe_basisOfOrthonormalOfCardEqFinrank]
  exact ⟨ortho, fun _ => rfl, odd, even⟩
-- END READER frame

-- BEGIN READER mixed
theorem mixed (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : E ≃ₗᵢ[ℝ] E)
    (hinv : ∀ v w, B (A v) (A w) = B v w)
    (x y : E) (hx : A x = -x) (hy : A y = y) : B x y = 0 := by
  have h := hinv x y
  rw [hx, hy, map_neg, LinearMap.neg_apply] at h
  linarith
-- END READER mixed

-- BEGIN READER two_limits
theorem two_limits (cone limitAt err : ℕ → ℝ) (flow : ℕ → ℕ → ℝ) (a b : ℝ)
    (hc : Tendsto cone atTop (𝓝 a))
    (hf : ∀ k, Tendsto (flow k) atTop (𝓝 (limitAt k)))
    (hl : Tendsto limitAt atTop (𝓝 b)) (he : Tendsto err atTop (𝓝 0))
    (hd : ∀ k j, flow k j ≤ cone j ∧ cone j ≤ flow k j + err k) :
    a = b := by
  have h₁ (k : ℕ) : limitAt k ≤ a :=
    le_of_tendsto_of_tendsto' (hf k) hc (fun j => (hd k j).1)
  have h₂ (k : ℕ) : a ≤ limitAt k + err k :=
    le_of_tendsto_of_tendsto' hc ((hf k).add tendsto_const_nhds) (fun j => (hd k j).2)
  have h₃ : a ≤ b + 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hl.add he) h₂
  exact le_antisymm (by simpa using h₃)
    (le_of_tendsto_of_tendsto' hl tendsto_const_nhds h₁)
-- END READER two_limits

-- BEGIN READER onto
theorem onto {C M : Type*} [MetricSpace C] [MetricSpace M]
    (I : C → M) (S : Set C) (hs : Dense S)
    (hm : ∀ a b, dist (I a) (I b) ≤ dist a b)
    (hc : ∀ z, ∃ a, ∀ b ∈ S, dist z (I b) ≤ dist a b) :
    Function.Surjective I := by
  intro z
  obtain ⟨a, ha⟩ := hc z
  refine ⟨a, ?_⟩
  by_contra h
  have hpos := dist_pos.mpr h
  obtain ⟨b, hb, hs'⟩ := Metric.dense_iff.mp hs a (dist (I a) z / 2) (by linarith)
  rw [Metric.mem_ball, dist_comm] at hb
  have htri := dist_triangle (I a) (I b) z
  rw [dist_comm (I b) z] at htri
  linarith only [htri, hm a b, ha b hs', hb]
-- END READER onto

end RicciFlow.Geometry.WingSigns
