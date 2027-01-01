import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.Linter

/-!
# S03 products and Peetre steps: the abstract algebra

Small statements over abstract spaces, instantiated later on Codex's literal carriers (so that no
algebra lemma is rewritten on a Codex H3/H4 term):

* `le_of_denseRange`: a closed inequality between two continuous functions on `X × Y` passes from a
  dense product image (the `ResidualBoundDenseExtension` pattern);
* `peetre_bound`, `peetre_bound_of_eq_zero`: a Peetre lift theorem for a reference weak graph, applied
  to `(u, D₀ψ)` with `D₀ψ = Gψ - Vψ`;
* `young_chain`: the H2 step, `x ≤ K (P + B)` and `P ≤ c n (S + √(S x))` give an explicit bound
  on `x` (Young absorption of the square root);
* `h3_chain`: the H3 step, `x ≤ K (P + B)` and `P ≤ c n y`.

Instance arguments that must agree with Codex's stored dictionaries are implicit (`{_ : …}`), so
they are read off the explicit maps by unification rather than synthesized.
-/
noncomputable section
namespace IndexTheory.Index.S03Products

/-- **Density transfer.** A closed inequality `L ≤ R` between continuous functions on `X × Y` holds
everywhere once it holds on the image of two dense maps. -/
theorem le_of_denseRange {S T X Y : Type*} {_ : TopologicalSpace X} {_ : TopologicalSpace Y}
    {e : S → X} {f : T → Y} (he : DenseRange e) (hf : DenseRange f)
    {L R : X → Y → ℝ} (hL : Continuous fun p : X × Y => L p.1 p.2)
    (hR : Continuous fun p : X × Y => R p.1 p.2)
    (h : ∀ s t, L (e s) (f t) ≤ R (e s) (f t)) (x : X) (y : Y) : L x y ≤ R x y :=
  isClosed_property (he.prodMap hf) (isClosed_le hL hR) (fun p => h p.1 p.2) (x, y)

/-- `le_of_denseRange` with the two functions explicit (for kernel-checked assembly with
`kapp%`). -/
theorem le_of_denseRange' {S T X Y : Type*} {_ : TopologicalSpace X} {_ : TopologicalSpace Y}
    {e : S → X} {f : T → Y} (L R : X → Y → ℝ) (he : DenseRange e) (hf : DenseRange f)
    (hL : Continuous fun p : X × Y => L p.1 p.2) (hR : Continuous fun p : X × Y => R p.1 p.2)
    (h : ∀ s t, L (e s) (f t) ≤ R (e s) (f t)) : ∀ x y, L x y ≤ R x y :=
  fun x y => le_of_denseRange he hf hL hR h x y

/-- **Abstract Peetre step.** `graph` is the reference weak graph, `iN`, `iW` the L² inclusions of
the right-hand-side space `N` and of `W`, and `p : W → N` a projection compatible with them. If the
graph contains `(iP v, iW z - iW w)`, the Peetre lift theorem bounds `v` by `p z`, `p w` and `iP v`. -/
theorem peetre_bound {Lp Ln N W P : Type*}
    {_ : NormedAddCommGroup N} {_ : NormedSpace ℂ N}
    {_ : NormedAddCommGroup W} {_ : NormedSpace ℂ W}
    {_ : NormedAddCommGroup Ln} {_ : NormedSpace ℂ Ln}
    {_ : Norm P} {_ : Norm Lp}
    (graph : Lp → Ln → Prop) (iN : N →L[ℂ] Ln) (iW : W →L[ℂ] Ln) (p : W →L[ℂ] N)
    (hp : ∀ w, iN (p w) = iW w) (iP : P → Lp) (hiP : Function.Injective iP) (K : ℝ)
    (hK : 0 ≤ K)
    (hpeetre : ∀ (u : Lp) (f : N), graph u (iN f) → ∃ v : P, iP v = u ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖))
    (v : P) (z w : W) (hg : graph (iP v) (iW z - iW w)) :
    ‖v‖ ≤ K * (‖p z‖ + ‖p w‖ + ‖iP v‖) := by
  have hf : iN (p (z - w)) = iW z - iW w := by rw [hp, map_sub]
  obtain ⟨v', hv', hb⟩ := hpeetre (iP v) (p (z - w)) (hf ▸ hg)
  rw [hiP hv'] at hb
  have hs : ‖p (z - w)‖ ≤ ‖p z‖ + ‖p w‖ := by
    rw [map_sub]; exact norm_sub_le _ _
  calc ‖v‖ ≤ K * (‖p (z - w)‖ + ‖iP v‖) := hb
    _ ≤ K * (‖p z‖ + ‖p w‖ + ‖iP v‖) := by gcongr

/-- The Peetre step at a zero `z = 0` of the perturbed operator. -/
theorem peetre_bound_of_eq_zero {Lp Ln N W P : Type*}
    {_ : NormedAddCommGroup N} {_ : NormedSpace ℂ N}
    {_ : NormedAddCommGroup W} {_ : NormedSpace ℂ W}
    {_ : NormedAddCommGroup Ln} {_ : NormedSpace ℂ Ln}
    {_ : Norm P} {_ : Norm Lp}
    (graph : Lp → Ln → Prop) (iN : N →L[ℂ] Ln) (iW : W →L[ℂ] Ln) (p : W →L[ℂ] N)
    (hp : ∀ w, iN (p w) = iW w) (iP : P → Lp) (hiP : Function.Injective iP) (K : ℝ)
    (hK : 0 ≤ K)
    (hpeetre : ∀ (u : Lp) (f : N), graph u (iN f) → ∃ v : P, iP v = u ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖))
    (v : P) (z w : W) (hg : graph (iP v) (iW z - iW w)) (hz : z = 0) :
    ‖v‖ ≤ K * (‖p w‖ + ‖iP v‖) := by
  have h := peetre_bound graph iN iW p hp iP hiP K hK hpeetre v z w hg
  rwa [hz, map_zero, norm_zero, zero_add] at h

/-- **The H2 step.** From the Peetre bound `x ≤ K (P + B)` and the product bound
`P ≤ c n (S + √(S x))`, Young's inequality absorbs the square root:
`x ≤ A (n S + B) + A² n² S` with `A = 2 K (c + 1)`. -/
theorem young_chain {x K c n S B P : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hn : 0 ≤ n) (hS : 0 ≤ S)
    (hB : 0 ≤ B) (hx : 0 ≤ x) (h1 : x ≤ K * (P + B)) (h2 : P ≤ c * n * (S + √(S * x))) :
    x ≤ (2 * K * (c + 1)) * (n * S + B) + (2 * K * (c + 1)) ^ 2 * n ^ 2 * S := by
  have h : x ≤ K * (c * n * (S + √(S * x)) + B) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  set m := K * c * n with hm
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg hK hc) hn
  have hsq : √(S * x) = √S * √x := Real.sqrt_mul hS x
  have hSs : √S ^ 2 = S := Real.sq_sqrt hS
  have hxs : √x ^ 2 = x := Real.sq_sqrt hx
  have hyoung : 2 * (m * (√S * √x)) ≤ m ^ 2 * S + x := by
    nlinarith [sq_nonneg (m * √S - √x), Real.sqrt_nonneg S, Real.sqrt_nonneg x]
  have h1' : x ≤ 2 * m * S + 2 * K * B + m ^ 2 * S := by
    rw [hsq] at h
    nlinarith
  have hmA : m ≤ 2 * K * (c + 1) * n := by
    rw [hm]; nlinarith [mul_nonneg hK hn, mul_nonneg (mul_nonneg hK hc) hn]
  have hm2 : m ^ 2 ≤ (2 * K * (c + 1)) ^ 2 * n ^ 2 := by
    have := pow_le_pow_left₀ hm0 hmA 2
    nlinarith [this]
  have hKB : 2 * K * B ≤ 2 * K * (c + 1) * B := by nlinarith [mul_nonneg hK hB]
  have hmS : 2 * m * S ≤ 2 * K * (c + 1) * (n * S) := by
    rw [hm]; nlinarith [mul_nonneg (mul_nonneg hK hn) hS,
      mul_nonneg (mul_nonneg (mul_nonneg hK hc) hn) hS]
  nlinarith [mul_le_mul_of_nonneg_right hm2 hS]

/-- **The H3 step.** From `x ≤ K (P + B)` and `P ≤ c n y`: `x ≤ K (c + 1) (n y + B)`. -/
theorem h3_chain {x K c n y B P : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (h1 : x ≤ K * (P + B)) (h2 : P ≤ c * n * y) (hn : 0 ≤ n) (hy : 0 ≤ y) (hB : 0 ≤ B) :
    x ≤ (K * (c + 1)) * (n * y + B) := by
  have hny : 0 ≤ n * y := mul_nonneg hn hy
  nlinarith [mul_le_mul_of_nonneg_left h2 hK, mul_nonneg hK hny, mul_nonneg hK hB,
    mul_nonneg (mul_nonneg hK hc) hB]

/-- The diagonal of a symmetric tame bound: `c ((S + h) y + y (S + h)) = 2 c (S + h) y`. -/
theorem tame_diagonal {c S h y z : ℝ} (hz : z ≤ c * ((S + h) * y + y * (S + h))) :
    z ≤ (2 * c) * (S + h) * y := by
  linarith

/-- Rewrite both sides of a real inequality by equations (used instead of `rw` on large goals). -/
theorem le_of_eqs {x x' r r' : ℝ} (hx : x = x') (hr : r = r') (h : x' ≤ r') : x ≤ r :=
  hx ▸ hr ▸ h

/-- Select the unique family of a Codex `∃ K, 0 ≤ K ∧ ∃! V, P K V` statement through a generic
projection (as Codex's `RoughH4CompletedOperator4.choose_family` does), so that the large statement
is never unfolded by field notation. -/
def chooseFamily {X : Type*} {P : ℝ → X → Prop} (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! V : X, P K V) : X :=
  h.choose_spec.2.choose

theorem chooseFamily_spec {X : Type*} {P : ℝ → X → Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! V : X, P K V) : P h.choose (chooseFamily h) :=
  h.choose_spec.2.choose_spec.1

end IndexTheory.Index.S03Products
#lint- only unusedArguments simpNF checkType synTaut
