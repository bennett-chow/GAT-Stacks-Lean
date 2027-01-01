/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.CausalFactorial

/-!
# Actual causal chains with different endpoint factors

An actual left-recursive integral chain may have a final seed different from
its intermediate kernel. Its factorial bound retains the separate constants.
A different first factor is handled by one further actual integral.

Both estimates compare to actual iterates of the unit causal kernel and reuse
the existing factorial theorem. No coefficient division, density-proof
duplication, convolution reassociation, or derivative identification is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- Actual left-recursive kernel integrals with a separately specified final seed. -/
def leftKernelIterateWithSeed {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (E C : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => C
  | n + 1 => fun p q => ∫ z, E p z * leftKernelIterateWithSeed ν E C n z q ∂ν

/-- Self-seeding recovers exactly the existing actual integral-kernel iterates. -/
theorem leftKernelIterateWithSeed_self {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (E : X → X → ℝ) (n : ℕ) : leftKernelIterateWithSeed ν E E n = leftKernelIterate ν E n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [leftKernelIterateWithSeed, leftKernelIterate, ih]

/-- Actual seeded integral chains preserve causal support for any measure and time map. -/
theorem leftKernelIterateWithSeed_causal {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (τ : X → ℝ) (E C : X → X → ℝ)
    (hEc : ∀ p q, τ p ≤ τ q → E p q = 0)
    (hCc : ∀ p q, τ p ≤ τ q → C p q = 0)
    (n : ℕ) (p q : X) (hpq : τ p ≤ τ q) : leftKernelIterateWithSeed ν E C n p q = 0 := by
  induction n generalizing p q with
  | zero => exact hCc p q hpq
  | succ n ih =>
    change (∫ z, E p z * leftKernelIterateWithSeed ν E C n z q ∂ν) = 0
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro z
    by_cases hpz : τ p ≤ τ z
    · simp [hEc p z hpz]
    · have hzq : τ z ≤ τ q := (le_of_not_ge hpz).trans hpq
      simp [ih z q hzq]

/-- Joint measurability and a coarse finite-measure bound for actual seeded chains. -/
theorem leftKernelIterateWithSeed_measurable_norm_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (E C : X → X → ℝ)
    (hEm : Measurable (Function.uncurry E)) (hCm : Measurable (Function.uncurry C))
    (e c : ℝ) (he : 0 ≤ e) (hEb : ∀ p q, ‖E p q‖ ≤ e)
    (hCb : ∀ p q, ‖C p q‖ ≤ c) (n : ℕ) :
    Measurable (Function.uncurry (leftKernelIterateWithSeed ν E C n)) ∧
      ∀ p q, ‖leftKernelIterateWithSeed ν E C n p q‖ ≤ c * (e * ν.real univ) ^ n := by
  induction n with
  | zero => exact ⟨hCm, by simpa [leftKernelIterateWithSeed] using hCb⟩
  | succ n ih =>
    have hm : Measurable (fun p : (X × X) × X =>
        E p.1.1 p.2 * leftKernelIterateWithSeed ν E C n p.2 p.1.2) :=
      (hEm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (ih.1.comp (measurable_snd.prodMk measurable_fst.snd))
    refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable, ?_⟩
    intro p q
    have hb : ∀ z, ‖E p z * leftKernelIterateWithSeed ν E C n z q‖ ≤
        e * (c * (e * ν.real univ) ^ n) := by
      intro z
      rw [norm_mul]
      exact mul_le_mul (hEb p z) (ih.2 z q) (norm_nonneg _) he
    calc
      ‖leftKernelIterateWithSeed ν E C (n + 1) p q‖ ≤
          (e * (c * (e * ν.real univ) ^ n)) * ν.real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hb)
      _ = c * (e * ν.real univ) ^ (n + 1) := by ring

private theorem kernel_product_integrable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (E C : X → X → ℝ)
    (hEm : Measurable (Function.uncurry E)) (hCm : Measurable (Function.uncurry C))
    (e c : ℝ) (he : 0 ≤ e) (hEb : ∀ p q, ‖E p q‖ ≤ e)
    (hCb : ∀ p q, ‖C p q‖ ≤ c) (p q : X) :
    Integrable (fun z => E p z * C z q) ν := by
  have hm : Measurable (fun z => E p z * C z q) :=
    (hEm.comp (measurable_const.prodMk measurable_id)).mul
      (hCm.comp (measurable_id.prodMk measurable_const))
  apply (integrable_const (e * c)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [norm_mul]
    exact mul_le_mul (hEb p z) (hCb z q) (norm_nonneg _) he

/-- The actual unit kernel on the strict causal time order. -/
private def causalUnit {X : Type*} (τ : X → ℝ) (p q : X) : ℝ :=
  if τ q < τ p then 1 else 0

private theorem causalUnit_measurable {X : Type*} [MeasurableSpace X]
    (τ : X → ℝ) (hτ : Measurable τ) : Measurable (Function.uncurry (causalUnit τ)) := by
  exact Measurable.ite (measurableSet_lt (hτ.comp measurable_snd) (hτ.comp measurable_fst))
    measurable_const measurable_const

private theorem causalUnit_nonneg {X : Type*} (τ : X → ℝ) (p q : X) :
    0 ≤ causalUnit τ p q := by unfold causalUnit; split <;> norm_num

private theorem causalUnit_bound {X : Type*} (τ : X → ℝ) (p q : X) :
    ‖causalUnit τ p q‖ ≤ 1 := by unfold causalUnit; split <;> norm_num

private theorem causalUnit_causal {X : Type*} (τ : X → ℝ) (p q : X)
    (h : τ p ≤ τ q) : causalUnit τ p q = 0 := by
  simp [causalUnit, not_lt.mpr h]

private theorem norm_le_mul_causalUnit {X : Type*} (τ : X → ℝ)
    (E : X → X → ℝ) (e : ℝ) (hEb : ∀ p q, ‖E p q‖ ≤ e)
    (hEc : ∀ p q, τ p ≤ τ q → E p q = 0) (p q : X) :
    ‖E p q‖ ≤ e * causalUnit τ p q := by
  by_cases h : τ q < τ p
  · simpa [causalUnit, h] using hEb p q
  · simp [causalUnit, h, hEc p q (le_of_not_gt h)]

private theorem seededIterate_unit_comparison {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (τ : X → ℝ) (hτ : Measurable τ)
    (E C : X → X → ℝ)
    (hEm : Measurable (Function.uncurry E)) (hCm : Measurable (Function.uncurry C))
    (e c : ℝ) (he : 0 ≤ e) (hEb : ∀ p q, ‖E p q‖ ≤ e)
    (hCb : ∀ p q, ‖C p q‖ ≤ c)
    (hEc : ∀ p q, τ p ≤ τ q → E p q = 0)
    (hCc : ∀ p q, τ p ≤ τ q → C p q = 0)
    (n : ℕ) (p q : X) :
    ‖leftKernelIterateWithSeed ν E C n p q‖ ≤
      e ^ n * c * leftKernelIterate ν (causalUnit τ) n p q := by
  induction n generalizing p q with
  | zero =>
    simpa [leftKernelIterateWithSeed, leftKernelIterate] using
      norm_le_mul_causalUnit τ C c hCb hCc p q
  | succ n ih =>
    obtain ⟨hQm, hQb⟩ := leftKernelIterateWithSeed_measurable_norm_le ν E C hEm hCm e c he hEb hCb n
    obtain ⟨hKm, hKb⟩ := leftKernelIterate_measurable_norm_le ν (causalUnit τ)
      (causalUnit_measurable τ hτ) 1 zero_le_one (causalUnit_bound τ) n
    have hprod := kernel_product_integrable ν E (leftKernelIterateWithSeed ν E C n)
      hEm hQm e _ he hEb hQb p q
    have hmajor := kernel_product_integrable ν (causalUnit τ)
      (leftKernelIterate ν (causalUnit τ) n) (causalUnit_measurable τ hτ) hKm 1 _
      zero_le_one (causalUnit_bound τ) hKb p q
    have hb (z : X) : ‖E p z * leftKernelIterateWithSeed ν E C n z q‖ ≤
        (e ^ (n + 1) * c) * (causalUnit τ p z * leftKernelIterate ν (causalUnit τ) n z q) := by
      rw [norm_mul]
      calc
        ‖E p z‖ * ‖leftKernelIterateWithSeed ν E C n z q‖ ≤
            (e * causalUnit τ p z) * (e ^ n * c * leftKernelIterate ν (causalUnit τ) n z q) :=
          mul_le_mul (norm_le_mul_causalUnit τ E e hEb hEc p z) (ih z q)
            (norm_nonneg _) (mul_nonneg he (causalUnit_nonneg τ p z))
        _ = _ := by ring
    change ‖∫ z, E p z * leftKernelIterateWithSeed ν E C n z q ∂ν‖ ≤ _
    calc
      ‖∫ z, E p z * leftKernelIterateWithSeed ν E C n z q ∂ν‖ ≤
          ∫ z, ‖E p z * leftKernelIterateWithSeed ν E C n z q‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, (e ^ (n + 1) * c) *
          (causalUnit τ p z * leftKernelIterate ν (causalUnit τ) n z q) ∂ν :=
        integral_mono_ae hprod.norm (hmajor.const_mul _) (Eventually.of_forall hb)
      _ = e ^ (n + 1) * c * leftKernelIterate ν (causalUnit τ) (n + 1) p q :=
        integral_const_mul _ _

private theorem firstFactor_unit_comparison {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (τ : X → ℝ) (hτ : Measurable τ)
    (B E C : X → X → ℝ) (hBm : Measurable (Function.uncurry B))
    (hEm : Measurable (Function.uncurry E)) (hCm : Measurable (Function.uncurry C))
    (d e c : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hBb : ∀ p q, ‖B p q‖ ≤ d) (hEb : ∀ p q, ‖E p q‖ ≤ e)
    (hCb : ∀ p q, ‖C p q‖ ≤ c)
    (hBc : ∀ p q, τ p ≤ τ q → B p q = 0)
    (hEc : ∀ p q, τ p ≤ τ q → E p q = 0)
    (hCc : ∀ p q, τ p ≤ τ q → C p q = 0)
    (n : ℕ) (p q : X) :
    ‖∫ z, B p z * leftKernelIterateWithSeed ν E C n z q ∂ν‖ ≤
      d * e ^ n * c * leftKernelIterate ν (causalUnit τ) (n + 1) p q := by
  obtain ⟨hQm, hQb⟩ := leftKernelIterateWithSeed_measurable_norm_le ν E C hEm hCm e c he hEb hCb n
  obtain ⟨hKm, hKb⟩ := leftKernelIterate_measurable_norm_le ν (causalUnit τ)
    (causalUnit_measurable τ hτ) 1 zero_le_one (causalUnit_bound τ) n
  have hprod := kernel_product_integrable ν B (leftKernelIterateWithSeed ν E C n)
    hBm hQm d _ hd hBb hQb p q
  have hmajor := kernel_product_integrable ν (causalUnit τ)
    (leftKernelIterate ν (causalUnit τ) n) (causalUnit_measurable τ hτ) hKm 1 _
    zero_le_one (causalUnit_bound τ) hKb p q
  have hb (z : X) : ‖B p z * leftKernelIterateWithSeed ν E C n z q‖ ≤
      (d * e ^ n * c) * (causalUnit τ p z * leftKernelIterate ν (causalUnit τ) n z q) := by
    rw [norm_mul]
    calc
      ‖B p z‖ * ‖leftKernelIterateWithSeed ν E C n z q‖ ≤
          (d * causalUnit τ p z) * (e ^ n * c * leftKernelIterate ν (causalUnit τ) n z q) :=
        mul_le_mul (norm_le_mul_causalUnit τ B d hBb hBc p z)
          (seededIterate_unit_comparison ν τ hτ E C hEm hCm e c he hEb hCb hEc hCc n z q)
          (norm_nonneg _) (mul_nonneg hd (causalUnit_nonneg τ p z))
      _ = _ := by ring
  calc
    ‖∫ z, B p z * leftKernelIterateWithSeed ν E C n z q ∂ν‖ ≤
        ∫ z, ‖B p z * leftKernelIterateWithSeed ν E C n z q‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (d * e ^ n * c) *
        (causalUnit τ p z * leftKernelIterate ν (causalUnit τ) n z q) ∂ν :=
      integral_mono_ae hprod.norm (hmajor.const_mul _) (Eventually.of_forall hb)
    _ = d * e ^ n * c * leftKernelIterate ν (causalUnit τ) (n + 1) p q :=
      integral_const_mul _ _

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (a b V : ℝ) (hV : 0 ≤ V) (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    (E C : (ℝ × M) → (ℝ × M) → ℝ)
    (hEm : Measurable (Function.uncurry E)) (hCm : Measurable (Function.uncurry C))
    (e c : ℝ) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hEb : ∀ p q, ‖E p q‖ ≤ e) (hCb : ∀ p q, ‖C p q‖ ≤ c)
    (hEc : ∀ p q, p.1 ≤ q.1 → E p q = 0)
    (hCc : ∀ p q, p.1 ≤ q.1 → C p q = 0)

include hV hρ hmass hEm hCm he hc hEb hCb hEc hCc in
/-- Factorial bound for actual causal chains with a separate final seed.
The constants retain the intermediate-kernel and seed bounds separately. -/
theorem leftKernelIterateWithSeed_norm_le_factorial (n : ℕ) (p q : ℝ × M) (hqp : q.1 < p.1) :
    ‖leftKernelIterateWithSeed (spacetimeMeasure μ a b ρ) E C n p q‖ ≤
      e ^ n * c * V ^ n * (p.1 - q.1) ^ n / (n.factorial : ℝ) := by
  let ν := spacetimeMeasure μ a b ρ
  let : IsFiniteMeasure ν := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  have hm := causalUnit_measurable (X := ℝ × M) Prod.fst measurable_fst
  have hf := leftKernelIterate_norm_le_factorial μ a b V hV ρ hρ hmass
    (causalUnit Prod.fst) hm 1 zero_le_one (causalUnit_bound Prod.fst)
    (causalUnit_causal Prod.fst) n p q hqp
  have hmul : 0 ≤ e ^ n * c := mul_nonneg (pow_nonneg he _) hc
  calc
    ‖leftKernelIterateWithSeed ν E C n p q‖ ≤
        e ^ n * c * leftKernelIterate ν (causalUnit Prod.fst) n p q :=
      seededIterate_unit_comparison ν Prod.fst measurable_fst E C hEm hCm e c he
        hEb hCb hEc hCc n p q
    _ ≤ e ^ n * c * ‖leftKernelIterate ν (causalUnit Prod.fst) n p q‖ :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hmul
    _ ≤ e ^ n * c * (1 ^ (n + 1) * V ^ n * (p.1 - q.1) ^ n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hf hmul
    _ = _ := by ring

include hV hρ hmass hEm hCm he hc hEb hCb hEc hCc in
/-- Factorial bound with separate first, intermediate, and last kernel factors.
At index zero the actual integral is B*C, with no intermediate E factor. -/
theorem norm_integral_mul_leftKernelIterateWithSeed_le_factorial
    (B : (ℝ × M) → (ℝ × M) → ℝ) (hBm : Measurable (Function.uncurry B))
    (d : ℝ) (hd : 0 ≤ d) (hBb : ∀ p q, ‖B p q‖ ≤ d)
    (hBc : ∀ p q, p.1 ≤ q.1 → B p q = 0)
    (n : ℕ) (p q : ℝ × M) (hqp : q.1 < p.1) :
    ‖∫ z, B p z * leftKernelIterateWithSeed (spacetimeMeasure μ a b ρ) E C n z q
      ∂spacetimeMeasure μ a b ρ‖ ≤
      d * e ^ n * c * V ^ (n + 1) * (p.1 - q.1) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let ν := spacetimeMeasure μ a b ρ
  let : IsFiniteMeasure ν := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  have hm := causalUnit_measurable (X := ℝ × M) Prod.fst measurable_fst
  have hf := leftKernelIterate_norm_le_factorial μ a b V hV ρ hρ hmass
    (causalUnit Prod.fst) hm 1 zero_le_one (causalUnit_bound Prod.fst)
    (causalUnit_causal Prod.fst) (n + 1) p q hqp
  have hmul : 0 ≤ d * e ^ n * c := mul_nonneg (mul_nonneg hd (pow_nonneg he _)) hc
  calc
    ‖∫ z, B p z * leftKernelIterateWithSeed ν E C n z q ∂ν‖ ≤
        d * e ^ n * c * leftKernelIterate ν (causalUnit Prod.fst) (n + 1) p q :=
      firstFactor_unit_comparison ν Prod.fst measurable_fst B E C hBm hEm hCm d e c hd he
        hBb hEb hCb hBc hEc hCc n p q
    _ ≤ d * e ^ n * c * ‖leftKernelIterate ν (causalUnit Prod.fst) (n + 1) p q‖ :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hmul
    _ ≤ d * e ^ n * c *
        (1 ^ ((n + 1) + 1) * V ^ (n + 1) * (p.1 - q.1) ^ (n + 1) /
          ((n + 1).factorial : ℝ)) := mul_le_mul_of_nonneg_left hf hmul
    _ = _ := by ring

end MeasureTheory
