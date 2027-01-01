/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothProductJetContinuity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import RicciFlow.Analysis.IntegralKernel.EndpointJets

/-!
# Joint finite endpoint jets of actual integral iterates

Separate input endpoint families and their continuous actual jets give full
joint regularity at every positive iteration order. The full tensor equals
an actual compact-parameter integral. A bounded measurable nonnegative input
majorant gives an operator-norm comparison with its actual integral iterates.

Only one product derivative is estimated, so its binomial factor depends on
tensor order and not on iteration order. The causal factorial specialization
uses the existing spacetime measure and measure-transfer results separately.
The zero iterate is the original seed, whose joint regularity is a separate
input. No infinite-series or heat-equation conclusion is asserted here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace MeasureTheory
variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {n : ℕ} {f : E → X → F}

private theorem parametric_within_jets
    (hU : IsOpen U) (k : ℕ)
    (hj : ContinuousOn
      (fun a : E × X => iteratedFDeriv ℝ k (fun x => f x a.2) a.1) (U ×ˢ univ)) :
    Continuous (fun a : X × U => iteratedFDerivWithin ℝ k (fun x => f x a.1) U a.2) := by
  have hc := hj.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    (fun a : X × U => ⟨a.2.property, mem_univ a.1⟩)
  apply hc.congr
  intro a
  exact (iteratedFDerivWithin_of_isOpen k hU a.2.property).symm

private theorem continuousOn_mul_jets {f h : E → X → ℝ}
    (hU : IsOpen U) (hf : ∀ z, ContDiffOn ℝ n (fun x => f x z) U)
    (hh : ∀ z, ContDiffOn ℝ n (fun x => h x z) U)
    (hjf : ∀ k ≤ n, ContinuousOn
      (fun a : E × X => iteratedFDeriv ℝ k (fun x => f x a.2) a.1) (U ×ˢ univ))
    (hjh : ∀ k ≤ n, ContinuousOn
      (fun a : E × X => iteratedFDeriv ℝ k (fun x => h x a.2) a.1) (U ×ˢ univ))
    (k : ℕ) (hk : k ≤ n) :
    ContinuousOn (fun a : E × X => iteratedFDeriv ℝ k
      (fun x => f x a.2 * h x a.2) a.1) (U ×ˢ univ) := by
  have hc := continuous_iteratedFDerivWithin_mul_of_le (n : ℕ∞) hU hf hh
    (fun j hj => parametric_within_jets hU j (hjf j (by exact_mod_cast hj)))
    (fun j hj => parametric_within_jets hU j (hjh j (by exact_mod_cast hj)))
    k (by exact_mod_cast hk)
  rw [continuousOn_iff_continuous_domRestrict]
  have hd := hc.comp (continuous_subtype_val.snd.prodMk
    (continuous_subtype_val.fst.subtype_mk (fun a : U ×ˢ (univ : Set X) => a.property.1)))
  apply hd.congr
  intro a
  exact iteratedFDerivWithin_of_isOpen k hU a.property.1

private theorem continuousOn_linear_precomp_jets {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] E) (hU : IsOpen U)
    (hf : ∀ z, ContDiffOn ℝ n (fun x => f x z) U)
    (hj : ∀ k ≤ n, ContinuousOn
      (fun a : E × X => iteratedFDeriv ℝ k (fun x => f x a.2) a.1) (U ×ˢ univ))
    (k : ℕ) (hk : k ≤ n) :
    ContinuousOn (fun a : W × X => iteratedFDeriv ℝ k
      (fun w => f (L w) a.2) a.1) ((L ⁻¹' U) ×ˢ univ) := by
  have hpre : ContinuousOn (fun a : W × X =>
      iteratedFDeriv ℝ k (fun x => f x a.2) (L a.1)) ((L ⁻¹' U) ×ˢ univ) :=
    (hj k hk).comp (L.continuous.continuousOn.comp continuousOn_fst
      (fun _ _ => mem_univ _) |>.prodMk continuousOn_snd) (fun a ha => ha)
  apply ((ContinuousMultilinearMap.compContinuousLinearMapL
    (F := F) (fun _ : Fin k => L)).continuous.comp_continuousOn hpre).congr
  intro a ha
  have h := L.iteratedFDerivWithin_comp_right (hf a.2) hU.uniqueDiffOn
    (hU.preimage L.continuous).uniqueDiffOn ha.1 (by exact_mod_cast hk)
  change _ = (iteratedFDeriv ℝ k (fun x => f x a.2) (L a.1)).compContinuousLinearMap _
  simpa only [iteratedFDerivWithin_of_isOpen k (hU.preimage L.continuous) ha.1,
    iteratedFDerivWithin_of_isOpen k hU ha.1, Function.comp_def] using h

private theorem norm_linear_precomp {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] E) (hL : ‖L‖ ≤ 1) (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ n f U)
    (k : ℕ) (hk : k ≤ n) (w : W) (hw : L w ∈ U) :
    ‖iteratedFDeriv ℝ k (f ∘ L) w‖ ≤ ‖iteratedFDeriv ℝ k f (L w)‖ := by
  have h := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn
    (hU.preimage L.continuous).uniqueDiffOn hw (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k (hU.preimage L.continuous) hw,
    iteratedFDerivWithin_of_isOpen k hU hw] at h
  rw [h]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k f (L w)‖ * ∏ _ : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k f (L w)‖ * ∏ _ : Fin k, (1 : ℝ) := by
      gcongr
    _ = _ := by simp

section Majorant
open MeasureTheory
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
  (H : Y → Y → ℝ) (hHm : Measurable (Function.uncurry H))
  (B : ℝ) (hB : 0 ≤ B) (hHb : ∀ x y, ‖H x y‖ ≤ B)
  (hHp : ∀ x y, 0 ≤ H x y)

omit [IsFiniteMeasure ν] in
include hHp in
private theorem majorant_nonneg (n : ℕ) (x y : Y) :
    0 ≤ leftKernelIterate ν H n x y := by
  induction n generalizing x y with
  | zero => exact hHp x y
  | succ n ih => exact integral_nonneg (fun z => mul_nonneg (hHp x z) (ih z y))

include hHm hB hHb in
private theorem majorant_integrable (n : ℕ) (x y : Y) :
    Integrable (fun z => H x z * leftKernelIterate ν H n z y) ν := by
  obtain ⟨hm, hb⟩ := leftKernelIterate_measurable_norm_le ν H hHm B hB hHb n
  have hmeas : Measurable (fun z => H x z * leftKernelIterate ν H n z y) :=
    (hHm.comp (measurable_const.prodMk measurable_id)).mul
      (hm.comp (measurable_id.prodMk measurable_const))
  apply (integrable_const (B * (B * (B * ν.real univ) ^ n))).mono'
    hmeas.aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    rw [norm_mul]
    exact mul_le_mul (hHb x z) (hb z y) (norm_nonneg _) hB)

include hHm hB hHb hHp in
private theorem column_comparison (A D : Y → Y → ℝ)
    (e c : ℝ) (he : 0 ≤ e)
    (hAb : ∀ x z, ‖A x z‖ ≤ e * H x z) (y : Y)
    (hDb : ∀ z, ‖D z y‖ ≤ c * H z y) (n : ℕ) (x : Y) :
    ‖leftKernelIterateWithSeed ν A D n x y‖ ≤
      e ^ n * c * leftKernelIterate ν H n x y := by
  induction n generalizing x with
  | zero => simpa [leftKernelIterateWithSeed, leftKernelIterate] using hDb x
  | succ n ih =>
    change ‖∫ z, A x z * leftKernelIterateWithSeed ν A D n z y ∂ν‖ ≤ _
    calc
      _ ≤ ∫ z, (e ^ (n + 1) * c) * (H x z * leftKernelIterate ν H n z y) ∂ν := by
        apply norm_integral_le_of_norm_le
          ((majorant_integrable ν H hHm B hB hHb n x y).const_mul _)
        apply Eventually.of_forall
        intro z
        rw [norm_mul]
        calc
          _ ≤ (e * H x z) * (e ^ n * c * leftKernelIterate ν H n z y) :=
            mul_le_mul (hAb x z) (ih z) (norm_nonneg _) (mul_nonneg he (hHp x z))
          _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; rfl
end Majorant

section Kernel
open MeasureTheory DifferentialGeometry.Integral.Measure
variable {Y V W : Type*}
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [T2Space Y] [SecondCountableTopology Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (ν : Measure Y) [IsFiniteMeasure ν]
  (A C : Y → Y → ℝ) (hA : Continuous (Function.uncurry A))
  (p : W → Y) (q : V → Y) {T : Set W} {S : Set V}
  (hT : IsOpen T) (hS : IsOpen S) (m : ℕ)
  (hleft : ∀ z, ContDiffOn ℝ m (fun u => A (p u) z) T)
  (hjl : ∀ k ≤ m, ContinuousOn
    (fun a : W × Y => iteratedFDeriv ℝ k (fun u => A (p u) a.2) a.1) (T ×ˢ univ))
  (hright : ∀ z, ContDiffOn ℝ m (fun v => C z (q v)) S)
  (hjr : ∀ k ≤ m, ContinuousOn
    (fun a : V × Y => iteratedFDeriv ℝ k (fun v => C a.2 (q v)) a.1) (S ×ˢ univ))

include hA hT hS hleft hjl hright hjr
private theorem joint_integrand (n : ℕ) :
    (∀ z, ContDiffOn ℝ m (fun a : W × V =>
      A (p a.1) z * leftKernelIterateWithSeed ν A C n z (q a.2)) (T ×ˢ S)) ∧
    ∀ k ≤ m, ContinuousOn (fun a : (W × V) × Y => iteratedFDeriv ℝ k
      (fun w : W × V => A (p w.1) a.2 *
        leftKernelIterateWithSeed ν A C n a.2 (q w.2)) a.1) ((T ×ˢ S) ×ˢ univ) := by
  obtain ⟨hr, hj⟩ := leftKernelIterateWithSeed_right_regularity ν A C hA q hS m hright hjr n
  let L : W × V →L[ℝ] W := ContinuousLinearMap.fst ℝ W V
  let R : W × V →L[ℝ] V := ContinuousLinearMap.snd ℝ W V
  have hl' (z : Y) : ContDiffOn ℝ m (fun a : W × V => A (p a.1) z) (T ×ˢ S) :=
    ((hleft z).comp_continuousLinearMap L).mono (fun _ ha => ha.1)
  have hr' (z : Y) : ContDiffOn ℝ m
      (fun a : W × V => leftKernelIterateWithSeed ν A C n z (q a.2)) (T ×ˢ S) :=
    ((hr z).comp_continuousLinearMap R).mono (fun _ ha => ha.2)
  refine ⟨fun z => (hl' z).mul (hr' z), fun k hk => ?_⟩
  apply continuousOn_mul_jets (hT.prod hS) hl' hr' _ _ k hk
  · intro i hi
    exact (continuousOn_linear_precomp_jets L hT hleft hjl i hi).mono
      (fun a ha => ⟨ha.1.1, ha.2⟩)
  · intro i hi
    exact (continuousOn_linear_precomp_jets R hS hr hj i hi).mono
      (fun a ha => ⟨ha.1.2, ha.2⟩)

/-- Positive seeded iteration orders are jointly C^m in the two endpoint parameters.
Every differentiability and jet-continuity hypothesis concerns the input factors. -/
theorem contDiffOn_leftKernelIterateWithSeed_joint (n : ℕ) :
    ContDiffOn ℝ m (fun a : W × V =>
      leftKernelIterateWithSeed ν A C (n + 1) (p a.1) (q a.2)) (T ×ˢ S) := by
  obtain ⟨hr, hj⟩ := joint_integrand ν A C hA p q hT hS m hleft hjl hright hjr n
  exact contDiffOn_integral_of_continuous_iteratedFDeriv (hT.prod hS) hr hj

/-- Every full joint endpoint tensor is the integral of the actual tensor of the outer
integrand. The formula includes tensor order zero; iteration order is positive. -/
theorem iteratedFDeriv_leftKernelIterateWithSeed_joint (n k : ℕ)
    (hk : k ≤ m) {a : W × V} (ha : a ∈ T ×ˢ S) :
    iteratedFDeriv ℝ k (fun a : W × V =>
      leftKernelIterateWithSeed ν A C (n + 1) (p a.1) (q a.2)) a =
    ∫ z, iteratedFDeriv ℝ k (fun w : W × V =>
      A (p w.1) z * leftKernelIterateWithSeed ν A C n z (q w.2)) a ∂ν := by
  obtain ⟨hr, hj⟩ := joint_integrand ν A C hA p q hT hS m hleft hjl hright hjr n
  exact iteratedFDeriv_integral_of_continuous_iteratedFDeriv (hT.prod hS) hr hj hk ha

omit hT hleft hjl in
include hA hS hright hjr in
private theorem right_norm (H : Y → Y → ℝ) (hHm : Measurable (Function.uncurry H))
    (B : ℝ) (hB : 0 ≤ B) (hHb : ∀ x y, ‖H x y‖ ≤ B)
    (hHp : ∀ x y, 0 ≤ H x y)
    (e c : ℝ) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hAb : ∀ x z, ‖A x z‖ ≤ e * H x z)
    (hCb : ∀ j ≤ m, ∀ v ∈ S, ∀ z,
      ‖iteratedFDeriv ℝ j (fun u => C z (q u)) v‖ ≤ c * H z (q v))
    (n k : ℕ) (hk : k ≤ m) (v : V) (hv : v ∈ S) (x : Y) :
    ‖iteratedFDeriv ℝ k (fun u => leftKernelIterateWithSeed ν A C n x (q u)) v‖ ≤
      e ^ n * c * leftKernelIterate ν H n x (q v) := by
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg (pow_nonneg he _) hc) (majorant_nonneg ν H hHp n x (q v)))
  intro w
  let D : Y → Y → ℝ := fun z _ => iteratedFDeriv ℝ k (fun u => C z (q u)) v w
  rw [iteratedFDeriv_leftKernelIterateWithSeed_right_apply
    ν A C hA q hS m hright hjr n k hk v hv w D (fun _ => rfl) x]
  have hb (z : Y) : ‖D z (q v)‖ ≤ (c * ∏ i, ‖w i‖) * H z (q v) := by
    have h := ContinuousMultilinearMap.le_of_opNorm_le (hCb k hk v hv z) w
    dsimp only [D]
    nlinarith only [h]
  have h := column_comparison ν H hHm B hB hHb hHp A D e
    (c * ∏ i, ‖w i‖) he hAb (q v) hb n x
  convert h using 1
  ring

/-- A nonnegative input kernel majorant bounds the actual full joint tensor norm.
The factor 2^k comes from one product derivative and is independent of iteration order. -/
theorem norm_iteratedFDeriv_leftKernelIterateWithSeed_joint_le
    (H : Y → Y → ℝ) (hHm : Measurable (Function.uncurry H))
    (B : ℝ) (hB : 0 ≤ B) (hHb : ∀ x y, ‖H x y‖ ≤ B)
    (hHp : ∀ x y, 0 ≤ H x y)
    (d e c : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hAb : ∀ x z, ‖A x z‖ ≤ e * H x z)
    (hLb : ∀ j ≤ m, ∀ u ∈ T, ∀ z,
      ‖iteratedFDeriv ℝ j (fun w => A (p w) z) u‖ ≤ d * H (p u) z)
    (hCb : ∀ j ≤ m, ∀ v ∈ S, ∀ z,
      ‖iteratedFDeriv ℝ j (fun w => C z (q w)) v‖ ≤ c * H z (q v))
    (n k : ℕ) (hk : k ≤ m) {a : W × V} (ha : a ∈ T ×ˢ S) :
    ‖iteratedFDeriv ℝ k (fun w : W × V =>
      leftKernelIterateWithSeed ν A C (n + 1) (p w.1) (q w.2)) a‖ ≤
      2 ^ k * d * e ^ n * c * leftKernelIterate ν H (n + 1) (p a.1) (q a.2) := by
  obtain ⟨hr, _hj⟩ := leftKernelIterateWithSeed_right_regularity ν A C hA q hS m hright hjr n
  let L : W × V →L[ℝ] W := ContinuousLinearMap.fst ℝ W V
  let R : W × V →L[ℝ] V := ContinuousLinearMap.snd ℝ W V
  have hl' (z : Y) : ContDiffOn ℝ m (fun w : W × V => A (p w.1) z) (T ×ˢ S) :=
    ((hleft z).comp_continuousLinearMap L).mono (fun _ hw => hw.1)
  have hr' (z : Y) : ContDiffOn ℝ m
      (fun w : W × V => leftKernelIterateWithSeed ν A C n z (q w.2)) (T ×ˢ S) :=
    ((hr z).comp_continuousLinearMap R).mono (fun _ hw => hw.2)
  have hln (j : ℕ) (hj : j ≤ m) (z : Y) :
      ‖iteratedFDeriv ℝ j (fun w : W × V => A (p w.1) z) a‖ ≤ d * H (p a.1) z :=
    (norm_linear_precomp L (ContinuousLinearMap.norm_fst_le ..) hT
      (hleft z) j hj a ha.1).trans (hLb j hj a.1 ha.1 z)
  have hrn (j : ℕ) (hj : j ≤ m) (z : Y) :
      ‖iteratedFDeriv ℝ j
        (fun w : W × V => leftKernelIterateWithSeed ν A C n z (q w.2)) a‖ ≤
      e ^ n * c * leftKernelIterate ν H n z (q a.2) :=
    (norm_linear_precomp R (ContinuousLinearMap.norm_snd_le ..) hS
      (hr z) j hj a ha.2).trans (right_norm ν A C hA q hS m hright hjr H hHm B hB hHb hHp
        e c he hc hAb hCb n j hj a.2 ha.2 z)
  have hpoint (z : Y) :
      ‖iteratedFDeriv ℝ k (fun w : W × V =>
        A (p w.1) z * leftKernelIterateWithSeed ν A C n z (q w.2)) a‖ ≤
      (2 ^ k * d * e ^ n * c) * (H (p a.1) z * leftKernelIterate ν H n z (q a.2)) := by
    have h := norm_iteratedFDerivWithin_mul_le (hl' z) (hr' z)
      (hT.prod hS).uniqueDiffOn ha (by exact_mod_cast hk)
    simp only [iteratedFDerivWithin_of_isOpen _ (hT.prod hS) ha] at h
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun w : W × V => A (p w.1) z) a‖ *
          ‖iteratedFDeriv ℝ (k - i)
            (fun w : W × V => leftKernelIterateWithSeed ν A C n z (q w.2)) a‖ := h
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          (d * H (p a.1) z) * (e ^ n * c * leftKernelIterate ν H n z (q a.2)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        gcongr
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hd (hHp _ _))
        · exact hln i (hik.trans hk) z
        · exact hrn (k - i) ((Nat.sub_le k i).trans hk) z
      _ = _ := by
        simp_rw [mul_assoc, ← Finset.sum_mul]
        have hs : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hs]
        ring
  rw [iteratedFDeriv_leftKernelIterateWithSeed_joint ν A C hA p q hT hS m hleft hjl
    hright hjr n k hk ha]
  calc
    _ ≤ ∫ z, (2 ^ k * d * e ^ n * c) *
        (H (p a.1) z * leftKernelIterate ν H n z (q a.2)) ∂ν :=
      norm_integral_le_of_norm_le
        ((majorant_integrable ν H hHm B hB hHb n (p a.1) (q a.2)).const_mul _)
        (Eventually.of_forall hpoint)
    _ = _ := by rw [integral_const_mul]; rfl

end Kernel

end MeasureTheory
