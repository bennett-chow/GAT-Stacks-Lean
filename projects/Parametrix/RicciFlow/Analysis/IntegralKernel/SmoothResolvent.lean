/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.JointJets
import RicciFlow.Analysis.IntegralKernel.MeasureTransfer
import RicciFlow.Analysis.IntegralKernel.CausalResolvent
import RicciFlow.Analysis.Calculus.LocalJetLimits

/-!
# Smooth causal integral-kernel resolvents

Actual finite endpoint jets on a compact carrier yield joint regularity and
termwise full Fréchet tensors of the alternating causal resolvent. A genuine
pushforward to a weighted spacetime measure supplies factorial majorants.

The original zero iterate has a separate joint regularity hypothesis, but
needs no uniform joint-jet bound. All positive iterates are bounded by an
exponential summable majorant derived from the actual kernel and input jets.
The parameter domains are open; time may be among the endpoint coordinates.
No heat equation or geometric residual producer is assumed or concluded.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Analysis

namespace MeasureTheory
section Series
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
private theorem local_series {U : Set E} {n : ℕ} {f : ℕ → E → F} {v : ℕ → ℕ → ℝ}
    (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ n (f i) U)
    (hv : ∀ q ≤ n, Summable (v q))
    (hb : ∀ q ≤ n, ∀ i x, x ∈ U → ‖iteratedFDeriv ℝ q (f i) x‖ ≤ v q i) :
    ContDiffOn ℝ n (fun x => ∑' i, f i x) U ∧
      ∀ q ≤ n, ∀ x ∈ U,
        iteratedFDeriv ℝ q (fun y => ∑' i, f i y) x =
          ∑' i, iteratedFDeriv ℝ q (f i) x := by
  let S : ℕ → E → F := fun N x => ∑ i ∈ Finset.range N, f i x
  have hS : ∀ N, ContDiffOn ℝ n (S N) U := fun _ => (ContDiffOn.sum fun i _ => hf i)
  have hfg : ∀ x ∈ U, Tendsto (fun N => S N x) atTop (𝓝 (∑' i, f i x)) := by
    intro x hx
    apply (tendstoUniformlyOn_tsum_nat (hv 0 (Nat.zero_le n)) ?_).tendsto_at hx
    intro i z hz
    simpa only [norm_iteratedFDeriv_zero] using hb 0 (Nat.zero_le n) i z hz
  have hjet (q : ℕ) (hq : q ≤ n) : TendstoLocallyUniformlyOn
      (fun N x => iteratedFDeriv ℝ q (S N) x)
      (fun x => ∑' i, iteratedFDeriv ℝ q (f i) x) atTop U := by
    have h := tendstoUniformlyOn_tsum_nat (hv q hq) (hb q hq)
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply h.congr
    filter_upwards [] with N x hx
    exact (iteratedFDeriv_fun_sum_apply (fun i _ =>
      ((hf i).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hq))).symm
  exact ⟨contDiffOn_of_tendstoLocallyUniformlyOn_iteratedFDeriv hU hS hfg hjet,
    fun q hq x hx => iteratedFDeriv_eq_of_tendstoLocallyUniformlyOn hU hS hfg hjet hq hx⟩

private theorem local_series_tail {U : Set E} {m : ℕ} {f : ℕ → E → F}
    {v : ℕ → ℕ → ℝ} (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ m (f i) U)
    (hv : ∀ k ≤ m, Summable (v k))
    (hb : ∀ k ≤ m, ∀ i x, x ∈ U → ‖iteratedFDeriv ℝ k (f (i + 1)) x‖ ≤ v k i) :
    ContDiffOn ℝ m (fun x => ∑' i, f i x) U ∧
      ∀ k ≤ m, ∀ x ∈ U, HasSum (fun i => iteratedFDeriv ℝ k (f i) x)
        (iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x) := by
  have htail := local_series hU (fun i => hf (i + 1)) hv hb
  have hs (k : ℕ) (hk : k ≤ m) (x : E) (hx : x ∈ U) :
      Summable (fun i => iteratedFDeriv ℝ k (f (i + 1)) x) :=
    Summable.of_norm_bounded (hv k hk) (fun i => hb k hk i x hx)
  have heq : EqOn (fun x => ∑' i, f i x) (fun x => f 0 x + ∑' i, f (i + 1) x) U := by
    intro x hx
    have hsum : Summable (fun i => f (i + 1) x) := by
      apply Summable.of_norm_bounded (hv 0 (Nat.zero_le m))
      intro i
      simpa only [norm_iteratedFDeriv_zero] using hb 0 (Nat.zero_le m) i x hx
    exact (hsum.hasSum.zero_add (f := fun i => f i x)).tsum_eq
  refine ⟨((hf 0).add htail.1).congr (fun x hx => heq hx), ?_⟩
  intro k hk x hx
  have hder : iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x =
      ∑' i, iteratedFDeriv ℝ k (f i) x := by
    have he := heq.eventuallyEq_of_mem (hU.mem_nhds hx)
    rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    change iteratedFDeriv ℝ k (f 0 + fun x => ∑' i, f (i + 1) x) x = _
    rw [iteratedFDeriv_add_apply
      (((hf 0).of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds hx))
      ((htail.1.of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds hx)),
      htail.2 k hk x hx]
    exact ((hs k hk x hx).hasSum.zero_add
      (f := fun i => iteratedFDeriv ℝ k (f i) x)).tsum_eq.symm
  rw [hder]
  exact ((summable_nat_add_iff (f := fun i => iteratedFDeriv ℝ k (f i) x) 1).mp
    (hs k hk x hx)).hasSum

end Series

section Reference
variable {Y M : Type*} [MeasurableSpace Y] [MeasurableSpace M]
  (ν : Measure Y) [IsFiniteMeasure ν] (μ : Measure M) [SFinite μ]
  (a b mass : ℝ) (hmass0 : 0 ≤ mass) (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
  (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal mass)
  (ι : Y → ℝ × M) (hι : Measurable ι)
  (hpush : ν.map ι = spacetimeMeasure μ a b ρ)

private def unitCausal (x y : ℝ × M) : ℝ := if y.1 < x.1 then 1 else 0

private theorem unitCausal_measurable : Measurable (Function.uncurry (unitCausal (M := M))) := by
  exact Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.fst)
    measurable_const measurable_const

omit [MeasurableSpace M] in
private theorem unitCausal_bound (x y : ℝ × M) : ‖unitCausal x y‖ ≤ 1 := by
  unfold unitCausal
  split_ifs <;> norm_num

omit [MeasurableSpace M] in
private theorem unitCausal_nonneg (x y : ℝ × M) : 0 ≤ unitCausal x y := by
  unfold unitCausal
  split_ifs <;> norm_num

include hmass0 hρ hmass hι hpush in
private theorem actual_reference_horizon (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (x y : Y) (hxy : (ι x).1 - (ι y).1 ≤ T) :
    ‖leftKernelIterate ν (fun x y => unitCausal (ι x) (ι y)) n x y‖ ≤
      mass ^ n * T ^ n / (n.factorial : ℝ) := by
  have heq : leftKernelIterate ν (fun x y => unitCausal (ι x) (ι y)) n x y =
      leftKernelIterate (spacetimeMeasure μ a b ρ) unitCausal n (ι x) (ι y) := by
    have h := leftKernelIterateWithSeed_map ν ι hι unitCausal unitCausal
      unitCausal_measurable unitCausal_measurable n x y
    rw [hpush] at h
    simpa only [leftKernelIterateWithSeed_self] using h.symm
  rw [heq]
  by_cases hyx : (ι y).1 < (ι x).1
  · have h := leftKernelIterate_norm_le_factorial μ a b mass hmass0 ρ hρ hmass
      unitCausal unitCausal_measurable 1 zero_le_one unitCausal_bound
      (fun p q hpq => by simp [unitCausal, not_lt.mpr hpq]) n (ι x) (ι y) hyx
    simp only [one_pow, one_mul] at h
    calc
      _ ≤ mass ^ n * ((ι x).1 - (ι y).1) ^ n / (n.factorial : ℝ) := h
      _ ≤ _ := by gcongr
  · rw [leftKernelIterate_causal (spacetimeMeasure μ a b ρ) Prod.fst unitCausal
      (fun p q hpq => by simp [unitCausal, not_lt.mpr hpq]) n (ι x) (ι y)
      (le_of_not_gt hyx), norm_zero]
    positivity
end Reference

section Kernel
variable {Y M V W : Type*}
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (ν : Measure Y) [IsFiniteMeasure ν] (μ : Measure M) [SFinite μ]
  (a b mass : ℝ) (hmass0 : 0 ≤ mass) (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
  (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal mass)
  (ι : Y → ℝ × M) (hι : Measurable ι)
  (hpush : ν.map ι = spacetimeMeasure μ a b ρ)
  (E : Y → Y → ℝ) (hE : Continuous (Function.uncurry E))
  (p : W → Y) (q : V → Y) {T : Set W} {S : Set V}
  (hT : IsOpen T) (hS : IsOpen S) (m : ℕ)
  (hleft : ∀ z, ContDiffOn ℝ m (fun u => E (p u) z) T)
  (hjl : ∀ k ≤ m, ContinuousOn
    (fun w : W × Y => iteratedFDeriv ℝ k (fun u => E (p u) w.2) w.1) (T ×ˢ univ))
  (hright : ∀ z, ContDiffOn ℝ m (fun v => E z (q v)) S)
  (hjr : ∀ k ≤ m, ContinuousOn
    (fun w : V × Y => iteratedFDeriv ℝ k (fun v => E w.2 (q v)) w.1) (S ×ˢ univ))
  (A : ℝ) (hA : 0 ≤ A)
  (hEb : ∀ x z, ‖E x z‖ ≤ A * (if (ι z).1 < (ι x).1 then 1 else 0))
  (hLb : ∀ j ≤ m, ∀ u ∈ T, ∀ z,
    ‖iteratedFDeriv ℝ j (fun w => E (p w) z) u‖ ≤
      A * (if (ι z).1 < (ι (p u)).1 then 1 else 0))
  (hRb : ∀ j ≤ m, ∀ v ∈ S, ∀ z,
    ‖iteratedFDeriv ℝ j (fun w => E z (q w)) v‖ ≤
      A * (if (ι (q v)).1 < (ι z).1 then 1 else 0))
  (Horizon : ℝ) (hHorizon : 0 ≤ Horizon)
  (htime : ∀ u ∈ T, ∀ v ∈ S, (ι (p u)).1 - (ι (q v)).1 ≤ Horizon)

include hmass0 hρ hmass hι hpush hE hT hS hleft hjl hright hjr hA hEb hLb hRb
  hHorizon htime in
private theorem positive_jet_majorant (n k : ℕ) (hk : k ≤ m)
    (w : W × V) (hw : w ∈ T ×ˢ S) :
    ‖iteratedFDeriv ℝ k (fun z : W × V =>
      leftKernelIterate ν E (n + 1) (p z.1) (q z.2)) w‖ ≤
      (2 ^ k * A ^ 2 * mass * Horizon) * (A * mass * Horizon) ^ n / (n.factorial : ℝ) := by
  let H : Y → Y → ℝ := fun x y => unitCausal (ι x) (ι y)
  have hHm : Measurable (Function.uncurry H) :=
    unitCausal_measurable.comp ((hι.comp measurable_fst).prodMk (hι.comp measurable_snd))
  have ht := norm_iteratedFDeriv_leftKernelIterateWithSeed_joint_le ν E E hE p q hT hS m
    hleft hjl hright hjr H hHm 1 zero_le_one
    (fun x y => unitCausal_bound (ι x) (ι y))
    (fun x y => unitCausal_nonneg (ι x) (ι y)) A A A hA hA hA hEb hLb hRb n k hk hw
  simp only [leftKernelIterateWithSeed_self] at ht
  have hb := actual_reference_horizon ν μ a b mass hmass0 ρ hρ hmass ι hι hpush
    Horizon hHorizon (n + 1) (p w.1) (q w.2) (htime w.1 hw.1 w.2 hw.2)
  have hconst : 0 ≤ (2 : ℝ) ^ k * A * A ^ n * A := by positivity
  calc
    _ ≤ _ := ht
    _ ≤ (2 ^ k * A * A ^ n * A) * ‖leftKernelIterate ν H (n + 1) (p w.1) (q w.2)‖ :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hconst
    _ ≤ (2 ^ k * A * A ^ n * A) *
        (mass ^ (n + 1) * Horizon ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hb hconst
    _ ≤ (2 ^ k * A * A ^ n * A) *
        (mass ^ (n + 1) * Horizon ^ (n + 1) / (n.factorial : ℝ)) := by
      gcongr
      exact Nat.le_succ n
    _ = _ := by simp only [mul_pow, pow_succ]; ring

include hmass0 hρ hmass hι hpush hE hT hS hleft hjl hright hjr hA hEb hLb hRb
  hHorizon htime in
private theorem smooth_resolvent
    (hjoint : ContDiffOn ℝ m (fun w : W × V => E (p w.1) (q w.2)) (T ×ˢ S)) :
    ContDiffOn ℝ m (fun w : W × V => leftKernelResolvent ν E (p w.1) (q w.2)) (T ×ˢ S) ∧
    ∀ k ≤ m, ∀ w ∈ T ×ˢ S,
      HasSum (fun n => iteratedFDeriv ℝ k (fun z : W × V =>
        (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν E n (p z.1) (q z.2)) w)
        (iteratedFDeriv ℝ k
          (fun z : W × V => leftKernelResolvent ν E (p z.1) (q z.2)) w) := by
  have hi (n : ℕ) : ContDiffOn ℝ m (fun w : W × V =>
      leftKernelIterate ν E n (p w.1) (q w.2)) (T ×ˢ S) := by
    cases n with
    | zero => exact hjoint
    | succ n =>
      simpa only [leftKernelIterateWithSeed_self] using
        contDiffOn_leftKernelIterateWithSeed_joint ν E E hE p q hT hS m
          hleft hjl hright hjr n
  apply local_series_tail (v := fun k n =>
    (2 ^ k * A ^ 2 * mass * Horizon) * (A * mass * Horizon) ^ n / (n.factorial : ℝ))
      (hT.prod hS)
  · intro n
    simpa only [smul_eq_mul] using (hi n).const_smul ((-1 : ℝ) ^ (n + 1))
  · intro k _hk
    simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (A * mass * Horizon)).mul_left
        (2 ^ k * A ^ 2 * mass * Horizon)
  · intro k hk n w hw
    have h := iteratedFDeriv_const_smul_apply'
      (a := (-1 : ℝ) ^ ((n + 1) + 1))
      (((hi (n + 1)).of_le (by exact_mod_cast hk)).contDiffAt ((hT.prod hS).mem_nhds hw))
    simp only [smul_eq_mul] at h
    rw [h, norm_smul]
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact positive_jet_majorant ν μ a b mass hmass0 ρ hρ hmass ι hι hpush E hE p q
      hT hS m hleft hjl hright hjr A hA hEb hLb hRb Horizon hHorizon htime n k hk w hw

include hmass0 hρ hmass hι hpush hE hT hS hleft hjl hright hjr hA hEb hLb hRb
  hHorizon htime in
/-- Actual causal input jets and a genuine spacetime density give finite joint
regularity of the canonical alternating integral-kernel resolvent. -/
theorem contDiffOn_leftKernelResolvent_joint
    (hjoint : ContDiffOn ℝ m (fun w : W × V => E (p w.1) (q w.2)) (T ×ˢ S)) :
    ContDiffOn ℝ m (fun w : W × V => leftKernelResolvent ν E (p w.1) (q w.2)) (T ×ˢ S) :=
  (smooth_resolvent ν μ a b mass hmass0 ρ hρ hmass ι hι hpush E hE p q
    hT hS m hleft hjl hright hjr A hA hEb hLb hRb Horizon hHorizon htime hjoint).1

include hmass0 hρ hmass hι hpush hE hT hS hleft hjl hright hjr hA hEb hLb hRb
  hHorizon htime in
/-- Every actual finite joint tensor of the canonical resolvent is the sum of
the actual tensors of its signed integral iterates. -/
theorem hasSum_iteratedFDeriv_leftKernelResolvent_joint
    (hjoint : ContDiffOn ℝ m (fun w : W × V => E (p w.1) (q w.2)) (T ×ˢ S))
    (k : ℕ) (hk : k ≤ m) (w : W × V) (hw : w ∈ T ×ˢ S) :
    HasSum (fun n => iteratedFDeriv ℝ k (fun z : W × V =>
      (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν E n (p z.1) (q z.2)) w)
      (iteratedFDeriv ℝ k
        (fun z : W × V => leftKernelResolvent ν E (p z.1) (q z.2)) w) :=
  (smooth_resolvent ν μ a b mass hmass0 ρ hρ hmass ι hι hpush E hE p q
    hT hS m hleft hjl hright hjr A hA hEb hLb hRb Horizon hHorizon htime hjoint).2 k hk w hw

include hmass0 hρ hmass hι hpush hE hT hS hleft hjl hright hjr hA hEb hLb hRb
  hHorizon htime in
/-- The actual derivative series of the signed finite iterates converges
uniformly on the retained endpoint coordinate domain to the corresponding
derivative of the actual resolvent. No uniform bound on the zero iterate's
joint derivative is needed: the factorial bound controls the entire tail. -/
theorem tendstoUniformlyOn_iteratedFDeriv_leftKernelResolvent_joint
    (hjoint : ContDiffOn ℝ m (fun w : W × V => E (p w.1) (q w.2)) (T ×ˢ S))
    (k : ℕ) (hk : k ≤ m) :
    TendstoUniformlyOn
      (fun N w => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ k (fun z : W × V =>
        (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν E n (p z.1) (q z.2)) w)
      (fun w => iteratedFDeriv ℝ k
        (fun z : W × V => leftKernelResolvent ν E (p z.1) (q z.2)) w)
      atTop (T ×ˢ S) := by
  let B := (2 : ℝ) ^ k * A ^ 2 * mass * Horizon
  let R := A * mass * Horizon
  let u (n : ℕ) := B * R ^ (n - 1) / ((n - 1).factorial : ℝ)
  have hu : Summable u := by
    apply (summable_nat_add_iff (f := u) 1).mp
    simpa only [u, Nat.add_sub_cancel, mul_div_assoc] using
      (Real.summable_pow_div_factorial R).mul_left B
  have hb : ∀ᶠ n in atTop, ∀ w ∈ T ×ˢ S,
      ‖iteratedFDeriv ℝ k (fun z : W × V =>
        (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν E n (p z.1) (q z.2)) w‖ ≤ u n := by
    filter_upwards [eventually_ge_atTop 1] with n hn w hw
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hc : ContDiffOn ℝ m (fun z : W × V =>
        leftKernelIterate ν E (j + 1) (p z.1) (q z.2)) (T ×ˢ S) := by
      simpa only [leftKernelIterateWithSeed_self] using
        contDiffOn_leftKernelIterateWithSeed_joint ν E E hE p q hT hS m
          hleft hjl hright hjr j
    have he := iteratedFDeriv_const_smul_apply' (a := (-1 : ℝ) ^ ((j + 1) + 1))
      ((hc.of_le (by exact_mod_cast hk)).contDiffAt ((hT.prod hS).mem_nhds hw))
    simp only [smul_eq_mul] at he
    rw [he, norm_smul]
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact positive_jet_majorant ν μ a b mass hmass0 ρ hρ hmass ι hι hpush E hE p q
      hT hS m hleft hjl hright hjr A hA hEb hLb hRb Horizon hHorizon htime j k hk w hw
  have h := tendstoUniformlyOn_tsum_nat_eventually hu hb
  apply h.congr_right
  intro w hw
  exact (hasSum_iteratedFDeriv_leftKernelResolvent_joint ν μ a b mass hmass0 ρ hρ hmass
    ι hι hpush E hE p q hT hS m hleft hjl hright hjr A hA hEb hLb hRb
      Horizon hHorizon htime hjoint k hk w hw).tsum_eq

end Kernel

end MeasureTheory
