import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! The native cone primitive on a star-shaped open set and its actual integral formula. -/
noncomputable section
open Set ContinuousAlternatingMap

namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regard insertion in the first slot as a continuous linear operation on forms. -/
noncomputable abbrev curryLeftCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  (curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := n)).toContinuousLinearMap

/-- Interior product with `u`: insert `u` as the first argument of an alternating form,
`A ↦ (v ↦ A (u, v₁, …, vₙ))`, as a continuous linear map. -/
def insertLeftCLM (u : E) (n : ℕ) :
    (E [⋀^Fin (n + 1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin n]→L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ (E [⋀^Fin n]→L[ℝ] ℝ) u).comp (curryLeftCLM E n)

@[simp]
theorem insertLeftCLM_apply (u : E) (n : ℕ) (A : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    insertLeftCLM u n A = A.curryLeft u :=
  rfl

/-- The integrand of the cone operator, as a function of `(x, t)`. -/
def coneIntegrand {n : ℕ} (c : E) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (p : E × ℝ) :
    E [⋀^Fin n]→L[ℝ] ℝ :=
  p.2 ^ n • (ω (c + p.2 • (p.1 - c))).curryLeft (p.1 - c)

/-- The cone (homotopy) operator with apex `c`:
`(K ω)(x)(v₁, …, vₙ) = ∫₀¹ tⁿ ω(c + t (x - c))(x - c, v₁, …, vₙ) dt`. -/
def coneOp {n : ℕ} (c : E) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (x : E) :
    E [⋀^Fin n]→L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, coneIntegrand c ω (x, t)

/-- Unfolded form of the cone operator. -/
theorem coneOp_apply {n : ℕ} (c : E) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (x : E) :
    coneOp c ω x = ∫ t in (0 : ℝ)..1, t ^ n • (ω (c + t • (x - c))).curryLeft (x - c) :=
  rfl

/-- The cone on the original model forms is exactly the pinned Poincaré homotopy. -/
theorem coneOp_eq_poincareHomotopy {n : ℕ} (c : E) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    coneOp c ω = TauCeti.poincareHomotopy c ω := by
  funext x
  rw [coneOp_apply, TauCeti.poincareHomotopy_apply]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [AffineMap.lineMap_apply_module', add_comm c]

theorem contDiffOn_coneOp {n : ℕ} {U : Set E} (hU : IsOpen U) {c : E} (hc : StarConvex ℝ c U)
    {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coneOp c ω) U := by
  rw [coneOp_eq_poincareHomotopy]
  exact StarConvex.contDiffOn_poincareHomotopy hc hU hω

theorem extDeriv_coneOp_add_coneOp_extDeriv {n : ℕ} {U : Set E} (hU : IsOpen U) {c : E}
    (hc : StarConvex ℝ c U) {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω U)
    {x : E} (hx : x ∈ U) :
    extDeriv (coneOp c ω) x + coneOp c (extDeriv ω) x = ω x := by
  rw [coneOp_eq_poincareHomotopy, coneOp_eq_poincareHomotopy]
  exact StarConvex.extDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv hc hU hω hx

section Main

/-- **Poincaré lemma** for model differential forms of positive degree on a star-shaped open
subset of a real normed space: a closed smooth `(k+1)`-form is exact, with a smooth primitive. -/
theorem exists_extDeriv_eq_of_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {c : E} (hc : StarConvex ℝ c U) {k : ℕ}
    (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv ω x = 0) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ (⊤ : ℕ∞) η U ∧ ∀ x ∈ U, extDeriv η x = ω x := by
  refine ⟨coneOp c ω, contDiffOn_coneOp hU hc hω, fun x hx => ?_⟩
  have h := extDeriv_coneOp_add_coneOp_extDeriv hU hc (hω.of_le (by simp)) hx
  have h0 : coneOp c (extDeriv ω) x = 0 := by
    rw [coneOp_apply]
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at ht
    simp [hclosed _ (hc.add_smul_sub_mem hx ht.1 ht.2)]
  rwa [h0, add_zero] at h

/-- **Poincaré lemma** on a convex open set (for instance a ball). -/
theorem exists_extDeriv_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) {k : ℕ}
    (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv ω x = 0) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ (⊤ : ℕ∞) η U ∧ ∀ x ∈ U, extDeriv η x = ω x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact exists_extDeriv_eq_of_starConvex hU (starConvex_empty 0) ω hω hclosed
  · exact exists_extDeriv_eq_of_starConvex hU (hconv.starConvex hc) ω hω hclosed

end Main

end IndexTheory.DeRham
