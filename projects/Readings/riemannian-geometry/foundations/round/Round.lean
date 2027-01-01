import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Lint

/-!
# Supporting spheres and the maximum argument

The two parts use real-variable second derivative tests. In the last part
the critical-point identity along two curves is an explicit input.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Filter Set
open scoped Topology RealInnerProductSpace

namespace RoundSurface

section Tests

variable {g : ℝ → ℝ} {t : ℝ}

theorem both (h : IsLocalMax g t) (l : IsLocalMin g t) :
    deriv (deriv g) t = 0 := by
  have e : g =ᶠ[𝓝 t] (fun _ => g t) := by
    filter_upwards [show ∀ᶠ y in 𝓝 t, g y ≤ g t from h,
      show ∀ᶠ y in 𝓝 t, g t ≤ g y from l] with y hu hl
    exact le_antisymm hu hl
  rw [e.deriv.deriv_eq]
  simp

theorem maximum (h : IsLocalMax g t) (hc : ContinuousAt g t) :
    deriv (deriv g) t ≤ 0 := by
  by_contra! hp
  have l := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  exact hp.ne' (both h l)

theorem minimum (h : IsLocalMin g t) (hc : ContinuousAt g t) :
    0 ≤ deriv (deriv g) t := by
  by_contra! hn
  have u := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  exact hn.ne (both u h)

theorem flat_top : IsLocalMax (fun x : ℝ => -(x^4)) 0 ∧
    deriv (deriv (fun x : ℝ => -(x^4))) 0 = 0 := by
  constructor
  · exact Eventually.of_forall (fun x => by simp; positivity)
  · have e : deriv (fun x : ℝ => -(x^4)) = fun x => -(4*x^3) := by
      funext x
      simp
    rw [e]
    simp

end Tests

section Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c v n : ℝ → E} {A W : E} {R : ℝ}

theorem acceleration (hv : HasDerivAt v A 0) (hn : HasDerivAt n W 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪n t, v t⟫ = 0) :
    ⟪n 0, A⟫ = -⟪W, v 0⟫ := by
  have e : (fun t => ⟪n t, v t⟫) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := he
  have h := (hn.inner ℝ hv).congr_of_eventuallyEq e.symm
  exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const _ _))

theorem radial (hc : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt c (v t) t)
    (hv : HasDerivAt v A 0) :
    deriv (deriv (fun t => ⟪c t, c t⟫)) 0 = 2*(⟪c 0, A⟫ + ⟪v 0, v 0⟫) := by
  have e : deriv (fun t => ⟪c t, c t⟫) =ᶠ[𝓝 0] fun t => 2*⟪c t, v t⟫ := by
    filter_upwards [hc] with t ht
    rw [(ht.inner ℝ ht).deriv, real_inner_comm (v t) (c t), two_mul]
  rw [e.deriv_eq]
  exact ((hc.self_of_nhds.inner ℝ hv).const_mul 2).deriv

theorem normal (hr : 0 < R) (hp : c 0 = R • n 0)
    (hc : HasDerivAt c (v 0) 0) (hm : IsLocalMax (fun t => ⟪c t, c t⟫) 0) :
    ⟪n 0, v 0⟫ = 0 := by
  have e := hm.hasDerivAt_eq_zero (hc.inner ℝ hc)
  rw [real_inner_comm (c 0) (v 0), hp, real_inner_smul_left, ← two_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))).resolve_left hr.ne'

theorem support (hr : 0 < R) (hp : c 0 = R • n 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt c (v t) t)
    (hv : HasDerivAt v A 0) (hn : HasDerivAt n W 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪n t, v t⟫ = 0)
    (hm : IsLocalMax (fun t => ⟪c t, c t⟫) 0) :
    ‖v 0‖^2 / R ≤ ⟪W, v 0⟫ := by
  have h := hc.self_of_nhds
  have q := maximum hm (h.inner ℝ h).continuousAt
  rw [radial hc hv, hp, real_inner_smul_left, acceleration hv hn he,
    real_inner_self_eq_norm_sq] at q
  rw [div_le_iff₀ hr]
  linarith

theorem principal {X : E} {k : ℝ} (hu : ‖X‖ = 1) (hw : W = k • X)
    (h : ‖X‖^2 / R ≤ ⟪W, X⟫) : 1 / R ≤ k := by
  rw [hw, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at h
  simpa using h

theorem positive_product {a b : ℝ} (hr : 0 < R) (ha : 1/R ≤ a) (hb : 1/R ≤ b) :
    0 < (1/R)^2 ∧ (1/R)^2 ≤ a*b := by
  have hp : 0 < 1/R := by positivity
  rw [sq]
  exact ⟨mul_pos hp hp, mul_le_mul ha hb hp.le (hp.le.trans ha)⟩

end Contact

section Extremum

variable {M : Type*} [TopologicalSpace M] {h k : M → ℝ} {p : M} {K : ℝ}

/-- Two curves through p along which the critical-point identity is available.
Only continuity at zero and the implication displayed below are assumed. -/
def CriticalLaw (h k : M → ℝ) (K : ℝ) (p : M) : Prop :=
  ∃ x y : ℝ → M, x 0 = p ∧ y 0 = p ∧ ContinuousAt x 0 ∧ ContinuousAt y 0 ∧
    (deriv (h ∘ x) 0 = 0 → deriv (k ∘ x) 0 = 0 →
      deriv (h ∘ y) 0 = 0 → deriv (k ∘ y) 0 = 0 →
      K = (deriv (deriv (h ∘ x)) 0 - deriv (deriv (k ∘ y)) 0) / (h p - k p))

omit [TopologicalSpace M] in
theorem lower (hp : ∀ q, 0 < k q) (he : ∀ q, k q * h q = K)
    (hle : ∀ q, k q ≤ h q) (hm : ∀ q, h q ≤ h p) (q : M) : k p ≤ k q := by
  apply le_of_mul_le_mul_right _ ((hp p).trans_le (hle p))
  rw [he p, ← he q]
  exact mul_le_mul_of_nonneg_left (hm q) (hp q).le

theorem hilbert (hh : Continuous h) (hk : Continuous k) (e : k p < h p)
    (hc : CriticalLaw h k K p) (hm : ∀ q, h q ≤ h p) (hl : ∀ q, k p ≤ k q) :
    K ≤ 0 := by
  obtain ⟨x,y,hx,hy,cx,cy,d⟩ := hc
  have hi (z : ℝ → M) (hz : z 0 = p) : IsLocalMax (h ∘ z) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), h (z t) ≤ h (z 0)
    rw [hz]
    exact Eventually.of_forall (fun t => hm (z t))
  have lo (z : ℝ → M) (hz : z 0 = p) : IsLocalMin (k ∘ z) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), k (z 0) ≤ k (z t)
    rw [hz]
    exact Eventually.of_forall (fun t => hl (z t))
  rw [d (hi x hx).deriv_eq_zero (lo x hx).deriv_eq_zero
    (hi y hy).deriv_eq_zero (lo y hy).deriv_eq_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr e.le)
  exact sub_nonpos.mpr ((maximum (hi x hx) (hh.continuousAt.comp cx)).trans
    (minimum (lo y hy) (hk.continuousAt.comp cy)))

theorem all_equal [CompactSpace M] [Nonempty M] (hh : Continuous h) (hk : Continuous k)
    (hp : ∀ q, 0 < k q) (he : ∀ q, k q * h q = K) (hle : ∀ q, k q ≤ h q)
    (hlaw : ∀ q, k q < h q → CriticalLaw h k K q) :
    ∃ a : ℝ, 0 < a ∧ a^2 = K ∧ ∀ q, h q = a ∧ k q = a := by
  obtain ⟨p,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hh.continuousOn
  have hm : ∀ q, h q ≤ h p := fun q => hmax (mem_univ q)
  have hl := lower hp he hle hm
  have eq : k p = h p := by
    by_contra hn
    have e := (hle p).lt_of_ne hn
    have bad := hilbert hh hk e (hlaw p e) hm hl
    exact (mul_pos (hp p) ((hp p).trans_le (hle p))).not_ge ((he p).trans_le bad)
  refine ⟨h p, (hp p).trans_le (hle p), ?_, fun q => ?_⟩
  · rw [sq, ← he p, eq]
  · have a : h p ≤ k q := eq ▸ hl q
    exact ⟨le_antisymm (hm q) (a.trans (hle q)), le_antisymm ((hle q).trans (hm q)) a⟩

end Extremum

end RoundSurface
