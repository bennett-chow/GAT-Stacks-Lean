/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceFatou
import OriginalStaticTraceSources

/-! # The joint bound from proper geometry -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- F is frozen at b. W approximates twice the terminal trace. The
nonpositive compact trials Z recover measurability of the time integral.
Only Z is dominated by the terminal trace. -/
def nativeFrozenLimitContract {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  IsSolutionOn S → nativeFixedPoleHeat a T ν P →
  ∀ (s n B : ℝ) (b d : ℕ → ℝ), a ≤ s → s < T →
    (∀ j, s < b j ∧ b j < d j ∧ d j ≤ T) → Tendsto b atTop (𝓝 T) →
    (∀ j, nativeForcingSlab S s (b j) (d j) ∧ nativeForcingHeat S s (b j) (d j) P) →
    ∀ (F W Z : ℕ → ℝ → C^∞⟮I, M; ℝ⟯) (E : M → ℝ) (τ : ℝ → M → ℝ),
    (∀ j, nativeBoundedTrial s (b j) (d j) (F j) ∧
      nativeBoundedTrial s (b j) (d j) (W j) ∧ nativeBoundedTrial s (b j) (d j) (Z j)) →
    (∀ j, ∀ x, F j (b j) x = 0) →
    (∀ j, ∀ r ∈ Ioc s (b j), ∀ x,
      W j r x - 2 * n ≤ deriv (fun t => F j t x) r - ΔG (S.family.metric r) (F j r) x ∧
      0 ≤ W j r x ∧ Z j r x ≤ 0) →
    (∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s (b j), ∀ x,
      |deriv (fun t => W j t x) r - ΔG (S.family.metric r) (W j r) x| ≤ C ∧
      |deriv (fun t => Z j t x) r - ΔG (S.family.metric r) (Z j r) x| ≤ C) →
    (∃ L : ℝ, ∀ j, ∀ᵐ x ∂ν s, 0 ≤ F j s x + B * (b j - s) ^ 2 ∧ F j s x + B * (b j - s) ^ 2 ≤ L) →
    (∀ᵐ x ∂ν s, Tendsto (fun j => F j s x + B * (b j - s) ^ 2) atTop (𝓝 (E x))) →
    (∀ r ∈ Ioo s T, Integrable (τ r) (ν r) ∧
      (∀ j, r ≤ b j → ∀ᵐ x ∂ν r, |Z j r x| ≤ τ r x) ∧
      ∀ᵐ x ∂ν r, Tendsto (fun j => W j r x) atTop (𝓝 (2 * τ r x)) ∧
        Tendsto (fun j => Z j r x) atTop (𝓝 (-τ r x))) →
      nativeJointTraceBound s T n B ν E τ

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
private lemma trial_integral {s b d r : ℝ} {Y : ℝ → Sc} (h : nativeBoundedTrial s b d Y)
    (hr : r ∈ Icc s b) (μ : Measure M) [IsFiniteMeasure μ] : Integrable (Y r) μ := by
  obtain ⟨L, hL⟩ := h.2.2
  exact (integrable_const L).mono' (Y r).contMDiff.continuous.aestronglyMeasurable
    (ae_of_all _ (hL r hr))

private lemma negative_trial {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a T s b d : ℝ} {ν : ℝ → Measure M}
    {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ} (hν : nativeFixedPoleHeat a T ν P)
    (hs : a ≤ s) (hb : s < b) (hd : b < d) (ht : d ≤ T)
    (hg : nativeForcingSlab S s b d) (hp : nativeForcingHeat S s b d P)
    {Z : ℝ → Sc} (hz : nativeBoundedTrial s b d Z)
    (hn : ∀ r ∈ Ioc s b, ∀ x, Z r x ≤ 0)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x,
      |deriv (fun t => Z t x) r - ΔG (S.family.metric r) (Z r) x| ≤ C) :
    ContinuousOn (fun r => -(∫ x, Z r x ∂ν r)) (Icc s b) := by
  let Y : ℝ → Sc := fun _ => ContMDiffMap.const 0
  have hy : nativeBoundedTrial s b d Y :=
    ⟨continuousOn_const, contMDiffOn_const, 0, fun _ _ _ => (abs_zero.le)⟩
  have h := native_smooth_forcing S a T ν P hS hν s b d hs hb hd ht hg hp Y Z hy hz
    (fun r hr x => by
      change Z r x ≤ deriv (fun _ : ℝ => (0 : ℝ)) r - ΔG _ (ContMDiffMap.const 0) x
      rw [deriv_const, Δ_g_const, sub_zero]
      exact hn r hr x) hc
  exact h.1.neg

/-- Apply the proper endpoint comparison before the cutoffs change.
A second, dominated family is used only for measurability. -/
theorem native_frozen_limit {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) :
    nativeFrozenLimitContract S a T ν P := by
  intro hS hν s n B b d hs hst hbd ht hg F W Z E τ hf h0 hl hc hu he hτ
  have hb (j) : b j ∈ Ioo s T := ⟨(hbd j).1, (hbd j).2.1.trans_le (hbd j).2.2⟩
  have hm : IsProbabilityMeasure (ν s) := hν.1 s ⟨hs, hst⟩
  apply native_trace_fatou s T ν hst hm n B b hb ht
    (fun j x => F j s x + B * (b j - s) ^ 2) E (fun j r x => W j r x / 2) τ _ hu he
  · intro j r hr
    have hpr := hν.1 r ⟨hs.trans hr.1.le, hr.2.trans_lt (hb j).2⟩
    exact ⟨(trial_integral (hf j).2.1 (Ioc_subset_Icc_self hr) _).div_const 2,
      ae_of_all _ fun x => div_nonneg (hl j r hr x).2.1 zero_le_two⟩
  · intro r hr
    filter_upwards [(hτ r hr).2.2] with x hx
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx.1.div_const 2
  · refine ⟨fun j r => -(∫ x, Z j r x ∂ν r), ?_, ?_⟩
    · intro j
      obtain ⟨C, hC, hres⟩ := hc j
      exact negative_trial S hS hν hs (hb j).1 (hbd j).2.1 (hbd j).2.2
        (hg j).1 (hg j).2 (hf j).2.2 (fun r hr x => (hl j r hr x).2.2)
        ⟨C, hC, fun r hr x => (hres r hr x).2⟩
    intro r hr
    have hlim : Tendsto (fun j => ∫ x, Z j r x ∂ν r) atTop
        (𝓝 (∫ x, -τ r x ∂ν r)) := by
      apply tendsto_integral_filter_of_dominated_convergence (τ r) _ _ (hτ r hr).1
      · exact (hτ r hr).2.2.mono fun _ hx => hx.2
      · exact Eventually.of_forall fun j =>
          (Z j r).contMDiff.continuous.aestronglyMeasurable
      filter_upwards [ht.eventually (Ioi_mem_nhds hr.2)] with j hj
      exact (hτ r hr).2.1 j (le_of_lt hj)
    simpa only [integral_neg, neg_neg] using hlim.neg
  · intro j
    obtain ⟨C, hC, hres⟩ := hc j
    have h := native_frozen_forcing S a T ν P hS hν s (b j) (d j) (2 * n) B hs
      (hb j).1 (hbd j).2.1 (hbd j).2.2 (hg j).1 (hg j).2 (F j) (W j)
      (hf j).1 (hf j).2.1 (h0 j) (fun r hr x => (hl j r hr x).1)
      ⟨C, hC, fun r hr x => (hres r hr x).1⟩
    dsimp only
    simp_rw [integral_div]
    refine ⟨h.2.1.div_const 2, ?_⟩
    rw [intervalIntegral.integral_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact h.2.2
  intro j
  exact (trial_integral (hf j).1 (left_mem_Icc.mpr (hb j).1.le) _).add (integrable_const _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_frozen_limit))

end DifferentialGeometry.PDE.RicciFlow
end
