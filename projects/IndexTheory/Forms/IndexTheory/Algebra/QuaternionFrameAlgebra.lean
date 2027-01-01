import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Frame algebra of the odd signature operator on `S³`

Abstract setting: a real vector space `H` with three operators `X₀, X₁, X₂` satisfying the
commutation relations `[X_s, X_{s+1}] = -2 X_{s+2}` of the quaternionic frame of `S³` and with
Casimir `X₀² + X₁² + X₂² = c`. On `H³` we have `grad F = (X_s F)_s`, `div G = Σ X_s G_s` and
`curl G = (X_{s+1} G_{s+2} - X_{s+2} G_{s+1})_s`. These satisfy `div ∘ curl = -2 div`,
`curl ∘ grad = -2 grad`, `div ∘ grad = c` and `curl² = grad ∘ div - c - 2 curl`, hence the cubic
`curl³ + 4 curl² + (4 + c) curl + 2c = 0`.
-/

noncomputable section

open Module

namespace IndexTheory

namespace FrameAlgebra

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The frame relations: `[X_s, X_{s+1}] = -2 X_{s+2}`. -/
def IsQuatFrame (X : Fin 3 → Module.End ℝ H) : Prop :=
  ∀ s v, X s (X (s + 1) v) - X (s + 1) (X s v) = (-2 : ℝ) • X (s + 2) v

/-- `grad F = (X_s F)_s`. -/
def grad (X : Fin 3 → Module.End ℝ H) : H →ₗ[ℝ] (Fin 3 → H) :=
  LinearMap.pi fun s => X s

/-- `div G = Σ_s X_s G_s`. -/
def div (X : Fin 3 → Module.End ℝ H) : (Fin 3 → H) →ₗ[ℝ] H :=
  ∑ s, X s ∘ₗ LinearMap.proj s

/-- `curl G = (X_{s+1} G_{s+2} - X_{s+2} G_{s+1})_s`. -/
def curl (X : Fin 3 → Module.End ℝ H) : Module.End ℝ (Fin 3 → H) :=
  LinearMap.pi fun s => X (s + 1) ∘ₗ LinearMap.proj (s + 2) - X (s + 2) ∘ₗ LinearMap.proj (s + 1)

@[simp] theorem grad_apply (X : Fin 3 → Module.End ℝ H) (F : H) (s : Fin 3) :
    grad X F s = X s F := rfl

@[simp] theorem div_apply (X : Fin 3 → Module.End ℝ H) (G : Fin 3 → H) :
    div X G = X 0 (G 0) + X 1 (G 1) + X 2 (G 2) := by
  simp [div, Fin.sum_univ_three]

@[simp] theorem curl_apply (X : Fin 3 → Module.End ℝ H) (G : Fin 3 → H) (s : Fin 3) :
    curl X G s = X (s + 1) (G (s + 2)) - X (s + 2) (G (s + 1)) := rfl

variable {X : Fin 3 → Module.End ℝ H}

private theorem rel0 (hX : IsQuatFrame X) (v : H) :
    X 0 (X 1 v) - X 1 (X 0 v) = (-2 : ℝ) • X 2 v := hX 0 v

private theorem rel1 (hX : IsQuatFrame X) (v : H) :
    X 1 (X 2 v) - X 2 (X 1 v) = (-2 : ℝ) • X 0 v := hX 1 v

private theorem rel2 (hX : IsQuatFrame X) (v : H) :
    X 2 (X 0 v) - X 0 (X 2 v) = (-2 : ℝ) • X 1 v := hX 2 v

/-- `div ∘ curl = -2 div`. -/
theorem div_curl (hX : IsQuatFrame X) (G : Fin 3 → H) :
    div X (curl X G) = (-2 : ℝ) • div X G := by
  simp only [div_apply, curl_apply, map_sub]
  simp only [Fin.isValue, Fin.reduceAdd]
  linear_combination (norm := module) rel0 hX (G 2) + rel1 hX (G 0) + rel2 hX (G 1)

/-- `curl ∘ grad = -2 grad`. -/
theorem curl_grad (hX : IsQuatFrame X) (F : H) :
    curl X (grad X F) = (-2 : ℝ) • grad X F := by
  funext s
  simp only [curl_apply, grad_apply, Pi.smul_apply]
  fin_cases s <;> simp only [Fin.isValue, Fin.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact rel1 hX F
  · exact rel2 hX F
  · exact rel0 hX F

/-- `div ∘ grad` is the Casimir. -/
theorem div_grad (c : ℝ) (hC : ∀ v, X 0 (X 0 v) + X 1 (X 1 v) + X 2 (X 2 v) = c • v) (F : H) :
    div X (grad X F) = c • F := by
  simp only [div_apply, grad_apply]
  exact hC F

/-- `curl² = grad ∘ div - c - 2 curl`. -/
theorem curl_curl (hX : IsQuatFrame X) (c : ℝ)
    (hC : ∀ v, X 0 (X 0 v) + X 1 (X 1 v) + X 2 (X 2 v) = c • v) (G : Fin 3 → H) :
    curl X (curl X G) = grad X (div X G) - c • G - (2 : ℝ) • curl X G := by
  funext s
  simp only [curl_apply, div_apply, map_sub, map_add, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, grad_apply]
  fin_cases s <;> simp only [Fin.isValue, Fin.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (norm := module) -hC (G 0) - rel0 hX (G 1) + rel2 hX (G 2)
  · linear_combination (norm := module) -hC (G 1) - rel1 hX (G 2) + rel0 hX (G 0)
  · linear_combination (norm := module) -hC (G 2) - rel2 hX (G 0) + rel1 hX (G 1)


/-- `curl² + 2 curl + c = grad ∘ div`. -/
theorem curl_sq_add (hX : IsQuatFrame X) (c : ℝ)
    (hC : ∀ v, X 0 (X 0 v) + X 1 (X 1 v) + X 2 (X 2 v) = c • v) (G : Fin 3 → H) :
    curl X (curl X G) + (2 : ℝ) • curl X G + c • G = grad X (div X G) := by
  rw [curl_curl hX c hC]
  module

/-- **The cubic relation** `curl³ + 4 curl² + (4 + c) curl + 2c = 0`. -/
theorem curl_cubic (hX : IsQuatFrame X) (c : ℝ)
    (hC : ∀ v, X 0 (X 0 v) + X 1 (X 1 v) + X 2 (X 2 v) = c • v) (G : Fin 3 → H) :
    curl X (curl X (curl X G)) + (4 : ℝ) • curl X (curl X G) + (4 + c) • curl X G + (2 * c) • G
      = 0 := by
  have h1 : grad X (div X G) = curl X (curl X G) + c • G + (2 : ℝ) • curl X G := by
    rw [curl_curl hX c hC]
    module
  have h2 := curl_curl hX c hC (curl X G)
  rw [div_curl hX, map_smul] at h2
  rw [h2, h1]
  module

/-! ### Traces -/

/-- The componentwise extension of an operator on `H` to `H³`. -/
def lift3 (L : Module.End ℝ H) : Module.End ℝ (Fin 3 → H) :=
  LinearMap.pi fun s => L ∘ₗ LinearMap.proj s

@[simp] theorem lift3_apply (L : Module.End ℝ H) (G : Fin 3 → H) (s : Fin 3) :
    lift3 L G s = L (G s) := rfl

theorem lift3_curl (L : Module.End ℝ H) (hL : ∀ s v, L (X s v) = X s (L v)) (G : Fin 3 → H) :
    lift3 L (curl X G) = curl X (lift3 L G) := by
  funext s
  simp [hL]

variable [FiniteDimensional ℝ H]

/-- The trace of an endomorphism of `H³` is the sum of the traces of its diagonal blocks. -/
theorem trace_pi3 (f : Module.End ℝ (Fin 3 → H)) :
    LinearMap.trace ℝ _ f =
      ∑ s, LinearMap.trace ℝ H (LinearMap.proj s ∘ₗ f ∘ₗ LinearMap.single ℝ (fun _ => H) s) := by
  have hf : f = ∑ s, (f ∘ₗ LinearMap.single ℝ (fun _ => H) s) ∘ₗ LinearMap.proj s := by
    refine LinearMap.ext fun G => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← map_sum]
    congr 1
    simp only [LinearMap.coe_single]
    exact (Finset.univ_sum_single G).symm
  conv_lhs => rw [hf]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearMap.trace_comp_comm']

/-- `tr(L̃ ∘ curl) = 0`. -/
theorem trace_lift3_curl (L : Module.End ℝ H) :
    LinearMap.trace ℝ _ (lift3 L ∘ₗ curl X) = 0 := by
  rw [trace_pi3]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h : LinearMap.proj s ∘ₗ (lift3 L ∘ₗ curl X) ∘ₗ LinearMap.single ℝ (fun _ => H) s = 0 := by
    ext v
    fin_cases s <;> simp
  rw [h, map_zero]

/-- `tr(L̃ ∘ curl²) = -2c tr L`. -/
theorem trace_lift3_curl_sq (c : ℝ)
    (hC : ∀ v, X 0 (X 0 v) + X 1 (X 1 v) + X 2 (X 2 v) = c • v) (L : Module.End ℝ H) :
    LinearMap.trace ℝ _ (lift3 L ∘ₗ curl X ∘ₗ curl X) = (-2 * c) * LinearMap.trace ℝ H L := by
  rw [trace_pi3]
  have hb : ∀ s : Fin 3, LinearMap.proj s ∘ₗ (lift3 L ∘ₗ curl X ∘ₗ curl X) ∘ₗ
      LinearMap.single ℝ (fun _ => H) s =
      -(L ∘ₗ X (s + 1) ∘ₗ X (s + 1) + L ∘ₗ X (s + 2) ∘ₗ X (s + 2)) := by
    intro s
    ext v
    fin_cases s <;> simp <;> abel
  simp only [hb, map_neg, map_add, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd]
  have hsum : L ∘ₗ X 0 ∘ₗ X 0 + L ∘ₗ X 1 ∘ₗ X 1 + L ∘ₗ X 2 ∘ₗ X 2 = c • L := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply]
    rw [← map_add, ← map_add, hC, map_smul]
  have ht := congrArg (LinearMap.trace ℝ H) hsum
  rw [map_add, map_add, map_smul, smul_eq_mul] at ht
  linear_combination (-2 : ℝ) * ht


/-! ### Traces on eigenspaces of an operator with a split cubic relation -/

section Cubic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An operator commuting with `S` preserves the eigenspaces of `S`. -/
theorem mapsTo_ker_sub_smul (S T : Module.End ℝ V) (hST : ∀ v, T (S v) = S (T v)) (a : ℝ) :
    ∀ v ∈ LinearMap.ker (S - a • LinearMap.id), T v ∈ LinearMap.ker (S - a • LinearMap.id) := by
  intro v hv
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hv ⊢
  rw [← hST, hv, map_smul]

variable [FiniteDimensional ℝ V]

/-- The trace of the restriction to a subspace `p` equals `tr(T ∘ P)` for any `P` mapping into
`p` and fixing `p` pointwise. -/
theorem trace_restrict_eq_comp (p : Submodule ℝ V) (P T : Module.End ℝ V)
    (hPp : ∀ v, P v ∈ p) (hPid : ∀ v ∈ p, P v = v) (hT : ∀ v ∈ p, T v ∈ p) :
    LinearMap.trace ℝ p (T.restrict hT) = LinearMap.trace ℝ V (T ∘ₗ P) := by
  let P' : V →ₗ[ℝ] p := P.codRestrict p hPp
  have h1 : T ∘ₗ P = p.subtype ∘ₗ (T.restrict hT ∘ₗ P') := by
    ext v
    rfl
  have h2 : P' ∘ₗ p.subtype = LinearMap.id := by
    ext w
    exact hPid w w.2
  rw [h1, LinearMap.trace_comp_comm', LinearMap.comp_assoc, h2, LinearMap.comp_id]

/-- **Trace on an eigenspace from a split cubic.** If `S` satisfies
`(S - a)(S - b)(S - e) = 0` with `a ≠ b, a ≠ e` and `T` commutes with `S`, then
`tr(T | ker (S - a)) = (tr(T S²) - (b+e) tr(T S) + b e tr T) / ((a-b)(a-e))`. -/
theorem trace_restrict_ker_of_cubic (S T : Module.End ℝ V) (hST : ∀ v, T (S v) = S (T v))
    (a b e : ℝ) (hab : a ≠ b) (hae : a ≠ e)
    (hcub : ∀ v, S (S (S v)) - (a + b + e) • S (S v) + (a * b + a * e + b * e) • S v -
      (a * b * e) • v = 0) :
    LinearMap.trace ℝ _ (T.restrict (mapsTo_ker_sub_smul S T hST a)) =
      ((a - b) * (a - e))⁻¹ * (LinearMap.trace ℝ V (T ∘ₗ S ∘ₗ S) -
        (b + e) * LinearMap.trace ℝ V (T ∘ₗ S) + b * e * LinearMap.trace ℝ V T) := by
  have hk : (a - b) * (a - e) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hae)
  let P : Module.End ℝ V := ((a - b) * (a - e))⁻¹ •
    (S ∘ₗ S - (b + e) • S + (b * e) • LinearMap.id)
  have hPv : ∀ v, P v = ((a - b) * (a - e))⁻¹ • (S (S v) - (b + e) • S v + (b * e) • v) := by
    intro v
    rfl
  have hPp : ∀ v, P v ∈ LinearMap.ker (S - a • LinearMap.id) := by
    intro v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hPv, map_smul, map_sub, map_add]
    rw [smul_eq_zero]
    right
    linear_combination (norm := module) hcub v
  have hPid : ∀ v ∈ LinearMap.ker (S - a • LinearMap.id), P v = v := by
    intro v hv
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv
    rw [hPv, hv, map_smul, hv, smul_smul]
    have : (a * a - (b + e) * a + b * e) = (a - b) * (a - e) := by ring
    calc ((a - b) * (a - e))⁻¹ • ((a * a) • v - (b + e) • a • v + (b * e) • v)
        = ((a - b) * (a - e))⁻¹ • ((a * a - (b + e) * a + b * e) • v) := by
          congr 1
          module
      _ = v := by rw [this, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [trace_restrict_eq_comp _ P T hPp hPid]
  have hP : T ∘ₗ P = ((a - b) * (a - e))⁻¹ • (T ∘ₗ S ∘ₗ S - (b + e) • (T ∘ₗ S) +
      (b * e) • T) := by
    ext v
    simp only [LinearMap.coe_comp, Function.comp_apply, hPv, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, map_smul, map_sub, map_add]
  rw [hP, map_smul, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

end Cubic


/-! ### The spectrum of `curl` -/

section CurlSpectrum

theorem trace_lift3 (L : Module.End ℝ H) :
    LinearMap.trace ℝ _ (lift3 L) = 3 * LinearMap.trace ℝ H L := by
  rw [trace_pi3]
  have hb : ∀ s : Fin 3, LinearMap.proj s ∘ₗ lift3 L ∘ₗ LinearMap.single ℝ (fun _ => H) s = L := by
    intro s
    ext v
    simp
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

variable (hX : IsQuatFrame X) (d : ℝ)
  (hC : ∀ v, X 0 (X 0 v) + X 1 (X 1 v) + X 2 (X 2 v) = (-(d * (d + 2))) • v)
  (L : Module.End ℝ H) (hL : ∀ s v, L (X s v) = X s (L v))

omit [FiniteDimensional ℝ H] in
include hX hC in
private theorem curl_cubic_roots (a b e : ℝ) (hsum : a + b + e = -4)
    (hpair : a * b + a * e + b * e = 4 - d * (d + 2)) (hprod : a * b * e = 2 * d * (d + 2))
    (G : Fin 3 → H) :
    curl X (curl X (curl X G)) - (a + b + e) • curl X (curl X G) +
      (a * b + a * e + b * e) • curl X G - (a * b * e) • G = 0 := by
  rw [hsum, hpair, hprod]
  linear_combination (norm := module) curl_cubic hX _ hC G

omit [FiniteDimensional ℝ H] in
include hL in
private theorem lift3_comm (G : Fin 3 → H) : lift3 L (curl X G) = curl X (lift3 L G) :=
  lift3_curl L hL G

include hX hC hL in
/-- On `ker (curl - d)`: `tr = (d+3)/(d+1) tr L`. -/
theorem trace_ker_curl_sub_d (hd1 : d + 1 ≠ 0) (hd2 : d + 2 ≠ 0) :
    LinearMap.trace ℝ _ ((lift3 L).restrict
      (mapsTo_ker_sub_smul (curl X) (lift3 L) (lift3_comm L hL) d)) =
      (d + 3) / (d + 1) * LinearMap.trace ℝ H L := by
  rw [trace_restrict_ker_of_cubic (curl X) (lift3 L) (lift3_comm L hL) d (-d - 2) (-2)
    (by intro h; apply hd1; linarith) (by intro h; apply hd2; linarith)
    (curl_cubic_roots hX d hC _ _ _ (by ring) (by ring) (by ring)),
    trace_lift3_curl_sq _ hC, trace_lift3_curl, trace_lift3]
  rw [show (d - (-d - 2)) * (d - -2) = 2 * (d + 1) * (d + 2) by ring]
  field_simp
  ring

include hX hC hL in
/-- On `ker (curl + d + 2)`: `tr = (d-1)/(d+1) tr L`. -/
theorem trace_ker_curl_add_d (hd0 : d ≠ 0) (hd1 : d + 1 ≠ 0) :
    LinearMap.trace ℝ _ ((lift3 L).restrict
      (mapsTo_ker_sub_smul (curl X) (lift3 L) (lift3_comm L hL) (-d - 2))) =
      (d - 1) / (d + 1) * LinearMap.trace ℝ H L := by
  rw [trace_restrict_ker_of_cubic (curl X) (lift3 L) (lift3_comm L hL) (-d - 2) d (-2)
    (by intro h; apply hd1; linarith) (by intro h; apply hd0; linarith)
    (curl_cubic_roots hX d hC _ _ _ (by ring) (by ring) (by ring)),
    trace_lift3_curl_sq _ hC, trace_lift3_curl, trace_lift3]
  rw [show (-d - 2 - d) * (-d - 2 - -2) = 2 * d * (d + 1) by ring]
  field_simp
  ring

include hX hC hL in
/-- On `ker (curl + 2)` (the gradients): `tr = tr L`. -/
theorem trace_ker_curl_add_two (hd0 : d ≠ 0) (hd2 : d + 2 ≠ 0) :
    LinearMap.trace ℝ _ ((lift3 L).restrict
      (mapsTo_ker_sub_smul (curl X) (lift3 L) (lift3_comm L hL) (-2))) =
      LinearMap.trace ℝ H L := by
  rw [trace_restrict_ker_of_cubic (curl X) (lift3 L) (lift3_comm L hL) (-2) d (-d - 2)
    (by intro h; apply hd2; linarith) (by intro h; apply hd0; linarith)
    (curl_cubic_roots hX d hC _ _ _ (by ring) (by ring) (by ring)),
    trace_lift3_curl_sq _ hC, trace_lift3_curl, trace_lift3]
  rw [show (-2 - d) * (-2 - (-d - 2)) = -(d * (d + 2)) by ring]
  field_simp
  ring

omit [FiniteDimensional ℝ H] in
include hX hC in
/-- Off the three roots, `curl - λ` is injective. -/
theorem ker_curl_sub_eq_bot (lam : ℝ) (h1 : lam ≠ d) (h2 : lam ≠ -d - 2) (h3 : lam ≠ -2) :
    LinearMap.ker (curl X - lam • LinearMap.id) = ⊥ := by
  rw [eq_bot_iff]
  intro G hG
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hG
  have hc := curl_cubic_roots hX d hC d (-d - 2) (-2) (by ring) (by ring) (by ring) G
  simp only [hG, map_smul, smul_smul] at hc
  have hk : ((lam - d) * (lam - (-d - 2)) * (lam - (-2))) • G = 0 := by
    rw [← hc]
    module
  rcases smul_eq_zero.mp hk with h | h
  · exfalso
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact h1 (sub_eq_zero.mp h'')
      · exact h2 (sub_eq_zero.mp h'')
    · exact h3 (sub_eq_zero.mp h')
  · exact (Submodule.mem_bot ℝ).mpr h

end CurlSpectrum


/-! ### The frame operator `B` on `H × H³` -/

section FrameB

/-- The frame form of the odd signature operator:
`B(F, G) = (-div G, grad F + 2 G + curl G)`. -/
def frameB (X : Fin 3 → Module.End ℝ H) : Module.End ℝ (H × (Fin 3 → H)) :=
  LinearMap.prod (-(div X ∘ₗ LinearMap.snd ℝ H (Fin 3 → H)))
    (grad X ∘ₗ LinearMap.fst ℝ H (Fin 3 → H) + (2 : ℝ) • LinearMap.snd ℝ H (Fin 3 → H) +
      curl X ∘ₗ LinearMap.snd ℝ H (Fin 3 → H))

omit [FiniteDimensional ℝ H] in
@[simp] theorem frameB_apply (F : H) (G : Fin 3 → H) :
    frameB X (F, G) = (-div X G, grad X F + (2 : ℝ) • G + curl X G) := rfl

/-- The componentwise extension of `L` to `H × H³`. -/
def liftW (L : Module.End ℝ H) : Module.End ℝ (H × (Fin 3 → H)) :=
  LinearMap.prodMap L (lift3 L)

omit [FiniteDimensional ℝ H] in
@[simp] theorem liftW_apply (L : Module.End ℝ H) (F : H) (G : Fin 3 → H) :
    liftW L (F, G) = (L F, lift3 L G) := rfl

omit [FiniteDimensional ℝ H] in
theorem liftW_frameB (L : Module.End ℝ H) (hL : ∀ s v, L (X s v) = X s (L v))
    (u : H × (Fin 3 → H)) : liftW L (frameB X u) = frameB X (liftW L u) := by
  obtain ⟨F, G⟩ := u
  simp only [frameB_apply, liftW_apply, Prod.mk.injEq]
  constructor
  · simp [hL]
  · funext s
    simp [hL]

/-- Transfer of traces along an intertwining linear equivalence. -/
theorem trace_eq_of_intertwine {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (e : M ≃ₗ[ℝ] N) (f : Module.End ℝ M) (g : Module.End ℝ N)
    (h : ∀ m, g (e m) = e (f m)) : LinearMap.trace ℝ N g = LinearMap.trace ℝ M f := by
  have : g = e.conj f := by
    ext n
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
    rw [← h, LinearEquiv.apply_symm_apply]
  rw [this, LinearMap.trace_conj']

theorem trace_restrict_of_eq_bot {M : Type*} [AddCommGroup M] [Module ℝ M] (T : Module.End ℝ M)
    {p : Submodule ℝ M} (hp : p = ⊥) (hT : ∀ v ∈ p, T v ∈ p) :
    LinearMap.trace ℝ p (T.restrict hT) = 0 := by
  subst hp
  have : T.restrict hT = 0 := Subsingleton.elim _ _
  rw [this, map_zero]

end FrameB


/-! ### Eigenspaces of `B` -/

section FrameBSpectrum

variable (hX : IsQuatFrame X) (d : ℝ)
  (hC : ∀ v, X 0 (X 0 v) + X 1 (X 1 v) + X 2 (X 2 v) = (-(d * (d + 2))) • v)
  (L : Module.End ℝ H) (hL : ∀ s v, L (X s v) = X s (L v))

omit [FiniteDimensional ℝ H] in
include hX hC in
/-- Away from `μ = 0` and `μ² = d(d+2)`, the `μ`-eigenvectors of `B` are `(0, G)` with
`curl G = (μ - 2) G`. -/
theorem frameB_eigen_iff (μ : ℝ) (hμ0 : μ ≠ 0) (hμ : μ ^ 2 ≠ d * (d + 2)) (F : H)
    (G : Fin 3 → H) :
    frameB X (F, G) = μ • (F, G) ↔ F = 0 ∧ curl X G = (μ - 2) • G := by
  constructor
  · intro h
    simp only [frameB_apply, Prod.smul_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hdiv := congrArg (div X) h2
    rw [map_add, map_add, div_grad (-(d * (d + 2))) hC, map_smul, div_curl hX, map_smul] at hdiv
    have hdG : div X G = -(μ • F) := by rw [← h1, neg_neg]
    rw [hdG] at hdiv
    have hF : (μ ^ 2 - d * (d + 2)) • F = 0 := by
      linear_combination (norm := module) hdiv
    have hF0 : F = 0 := by
      rcases smul_eq_zero.mp hF with h | h
      · exact absurd (sub_eq_zero.mp h) hμ
      · exact h
    refine ⟨hF0, ?_⟩
    rw [hF0, map_zero, zero_add] at h2
    linear_combination (norm := module) h2
  · rintro ⟨rfl, hG⟩
    have hdiv := div_curl hX G
    rw [hG, map_smul] at hdiv
    have hd0 : div X G = 0 := by
      have : μ • div X G = 0 := by linear_combination (norm := module) hdiv
      rcases smul_eq_zero.mp this with h | h
      · exact absurd h hμ0
      · exact h
    simp only [frameB_apply, hd0, neg_zero, map_zero, zero_add, hG, Prod.smul_mk, smul_zero,
      Prod.mk.injEq, true_and]
    module

omit [FiniteDimensional ℝ H] in
include hX hC hL in
/-- Traces on generic eigenspaces of `B` are traces on eigenspaces of `curl`. -/
theorem trace_ker_frameB_eq_curl (μ lam : ℝ) (hlam : lam + 2 = μ) (hμ0 : μ ≠ 0)
    (hμ : μ ^ 2 ≠ d * (d + 2)) :
    LinearMap.trace ℝ _ ((liftW L).restrict
      (mapsTo_ker_sub_smul (frameB X) (liftW L) (liftW_frameB L hL) μ)) =
      LinearMap.trace ℝ _ ((lift3 L).restrict
        (mapsTo_ker_sub_smul (curl X) (lift3 L) (lift3_comm L hL) lam)) := by
  have hmem : ∀ G : LinearMap.ker (curl X - lam • LinearMap.id),
      ((0 : H), (G : Fin 3 → H)) ∈ LinearMap.ker (frameB X - μ • LinearMap.id) := by
    intro G
    have hG := G.2
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hG ⊢
    exact (frameB_eigen_iff hX d hC μ hμ0 hμ 0 G).mpr ⟨rfl, by rw [hG, ← hlam]; congr 1; ring⟩
  let f : LinearMap.ker (curl X - lam • LinearMap.id) →ₗ[ℝ]
      LinearMap.ker (frameB X - μ • LinearMap.id) :=
    { toFun := fun G => ⟨(0, G), hmem G⟩
      map_add' := fun G G' => by ext <;> simp
      map_smul' := fun r G => by ext <;> simp }
  have hbij : Function.Bijective f := by
    constructor
    · intro G G' h
      apply Subtype.ext
      exact congrArg (fun u : LinearMap.ker (frameB X - μ • LinearMap.id) => u.1.2) h
    · rintro ⟨⟨F, G⟩, hFG⟩
      have hFG' := hFG
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hFG'
      obtain ⟨hF, hG⟩ := (frameB_eigen_iff hX d hC μ hμ0 hμ F G).mp hFG'
      refine ⟨⟨G, ?_⟩, ?_⟩
      · simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero]
        rw [hG, ← hlam]
        congr 1
        ring
      · apply Subtype.ext
        simp [f, hF]
  have := trace_eq_of_intertwine (LinearEquiv.ofBijective f hbij)
    ((lift3 L).restrict (mapsTo_ker_sub_smul (curl X) (lift3 L) (lift3_comm L hL) lam))
    ((liftW L).restrict (mapsTo_ker_sub_smul (frameB X) (liftW L) (liftW_frameB L hL) μ))
    (fun G => by apply Subtype.ext; simp [f])
  exact this


omit [FiniteDimensional ℝ H] in
include hX hC hL in
/-- On the eigenspaces `μ² = d(d+2)`, `F ↦ (F, μ⁻¹ grad F)` is an isomorphism `H ≅ ker(B - μ)`,
so the trace is `tr L`. -/
theorem trace_ker_frameB_sq (μ : ℝ) (hμ : μ ^ 2 = d * (d + 2)) (hd0 : d ≠ 0) (hd2 : d + 2 ≠ 0) :
    LinearMap.trace ℝ _ ((liftW L).restrict
      (mapsTo_ker_sub_smul (frameB X) (liftW L) (liftW_frameB L hL) μ)) =
      LinearMap.trace ℝ H L := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hd0 hd2 (by rw [← hμ]; ring)
  have hroot : LinearMap.ker (curl X - (μ - 2) • LinearMap.id) = ⊥ := by
    refine ker_curl_sub_eq_bot hX d hC (μ - 2) ?_ ?_ ?_
    · intro h
      apply hd2
      have : μ = d + 2 := by linarith
      rw [this] at hμ
      linear_combination hμ / 2
    · intro h
      apply hd0
      have : μ = -d := by linarith
      rw [this] at hμ
      linear_combination -hμ / 2
    · intro h
      exact hμ0 (by linarith)
  have hmem : ∀ F : H, (F, μ⁻¹ • grad X F) ∈ LinearMap.ker (frameB X - μ • LinearMap.id) := by
    intro F
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, frameB_apply, map_smul, div_grad _ hC, curl_grad hX, Prod.smul_mk,
      Prod.mk.injEq]
    constructor
    · rw [smul_smul, ← neg_smul]
      congr 1
      field_simp
      linear_combination -hμ
    · have h' : μ • μ⁻¹ • grad X F = grad X F := by
        rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
      rw [h']
      module
  let f : H →ₗ[ℝ] LinearMap.ker (frameB X - μ • LinearMap.id) :=
    { toFun := fun F => ⟨(F, μ⁻¹ • grad X F), hmem F⟩
      map_add' := fun F F' => by ext <;> simp [smul_add]
      map_smul' := fun r F => by ext <;> simp [smul_comm r μ⁻¹] }
  have hbij : Function.Bijective f := by
    constructor
    · intro F F' h
      exact congrArg (fun u : LinearMap.ker (frameB X - μ • LinearMap.id) => u.1.1) h
    · rintro ⟨⟨F, G⟩, hFG⟩
      refine ⟨F, ?_⟩
      have hd := Submodule.sub_mem _ hFG (hmem F)
      simp only [Prod.mk_sub_mk, sub_self, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, frameB_apply, map_zero, zero_add,
        Prod.smul_mk, smul_zero] at hd
      have hd2' := (Prod.mk_eq_zero.mp hd).2
      have hG' : G - μ⁻¹ • grad X F ∈ LinearMap.ker (curl X - (μ - 2) • LinearMap.id) := by
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply]
        linear_combination (norm := module) hd2'
      rw [hroot, Submodule.mem_bot, sub_eq_zero] at hG'
      apply Subtype.ext
      simp [f, hG']
  have := trace_eq_of_intertwine (LinearEquiv.ofBijective f hbij) L
    ((liftW L).restrict (mapsTo_ker_sub_smul (frameB X) (liftW L) (liftW_frameB L hL) μ))
    (fun F => by
      apply Subtype.ext
      simp only [LinearMap.coe_restrict_apply, LinearEquiv.ofBijective_apply, f,
        LinearMap.coe_mk, AddHom.coe_mk, liftW_apply, Prod.mk.injEq, true_and]
      funext s
      simp [hL])
  exact this

omit [FiniteDimensional ℝ H] in
include hX hC in
/-- `B` is injective when `d(d+2) ≠ 0`. -/
theorem ker_frameB_eq_bot (hd0 : d ≠ 0) (hd2 : d + 2 ≠ 0) :
    LinearMap.ker (frameB X - (0 : ℝ) • LinearMap.id) = ⊥ := by
  have hc : -(d * (d + 2)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hd0 hd2)
  rw [eq_bot_iff]
  rintro ⟨F, G⟩ h
  simp only [zero_smul, sub_zero, LinearMap.mem_ker, frameB_apply, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have hdG : div X G = 0 := neg_eq_zero.mp h1
  have hdiv := congrArg (div X) h2
  rw [map_add, map_add, div_grad _ hC, map_smul, div_curl hX, hdG, map_zero] at hdiv
  have hF : F = 0 := by
    have : (-(d * (d + 2))) • F = 0 := by linear_combination (norm := module) hdiv
    exact (smul_eq_zero.mp this).resolve_left hc
  rw [hF, map_zero, zero_add] at h2
  have hcG : curl X G = (-2 : ℝ) • G := by linear_combination (norm := module) h2
  have hsq := curl_sq_add hX _ hC G
  rw [hdG, map_zero, hcG, map_smul, hcG] at hsq
  have hG : (-(d * (d + 2))) • G = 0 := by linear_combination (norm := module) hsq
  rw [Submodule.mem_bot, hF, (smul_eq_zero.mp hG).resolve_left hc]
  rfl

include hX hC hL in
/-- **The spectrum of `B` on `H × H³` with traces.** For `d ∉ {0, -1, -2}` (Casimir
`-d(d+2)`), the trace of `L` on the `μ`-eigenspace of `B` is `(d+3)/(d+1) tr L` at `μ = d+2`,
`(d-1)/(d+1) tr L` at `μ = -d`, `tr L` at `μ = ±√(d(d+2))`, and `0` otherwise. -/
theorem trace_ker_frameB (hd0 : d ≠ 0) (hd1 : d + 1 ≠ 0) (hd2 : d + 2 ≠ 0) (μ : ℝ) :
    LinearMap.trace ℝ _ ((liftW L).restrict
      (mapsTo_ker_sub_smul (frameB X) (liftW L) (liftW_frameB L hL) μ)) =
      if μ = d + 2 then (d + 3) / (d + 1) * LinearMap.trace ℝ H L
      else if μ = -d then (d - 1) / (d + 1) * LinearMap.trace ℝ H L
      else if μ ^ 2 = d * (d + 2) then LinearMap.trace ℝ H L else 0 := by
  split_ifs with h1 h2 h3
  · subst h1
    rw [trace_ker_frameB_eq_curl hX d hC L hL (d + 2) d rfl hd2
      (by intro h; apply hd2; linear_combination h / 2)]
    exact trace_ker_curl_sub_d hX d hC L hL hd1 hd2
  · subst h2
    rw [trace_ker_frameB_eq_curl hX d hC L hL (-d) (-d - 2) (by ring) (neg_ne_zero.mpr hd0)
      (by intro h; apply hd0; linear_combination -h / 2)]
    exact trace_ker_curl_add_d hX d hC L hL hd0 hd1
  · exact trace_ker_frameB_sq hX d hC L hL μ h3 hd0 hd2
  · by_cases h0 : μ = 0
    · subst h0
      exact trace_restrict_of_eq_bot _ (ker_frameB_eq_bot hX d hC hd0 hd2) _
    · rw [trace_ker_frameB_eq_curl hX d hC L hL μ (μ - 2) (by ring) h0 h3]
      exact trace_restrict_of_eq_bot _ (ker_curl_sub_eq_bot hX d hC (μ - 2)
        (fun h => h1 (by linarith)) (fun h => h2 (by linarith)) (fun h => h0 (by linarith))) _

end FrameBSpectrum

end FrameAlgebra

end IndexTheory
