/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactTrials
import OriginalIntrinsicTestsSources

/-! # Cut traces at a fixed terminal pole -/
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

/-- H j is the uncut mixed trace with the metric frozen at b j.
The moving trace τ is smooth only on O and has no global cap. -/
def nativeCutTraceActionContract {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  IsSolutionOn S → nativeFixedPoleHeat a T ν P →
  ∀ (s n B : ℝ) (b : ℕ → ℝ), a ≤ s → s < T →
    (∀ j, b j ∈ Ioo s T) → Tendsto b atTop (𝓝 T) →
    (∀ j, nativeForcingSlab S s (b j) T ∧ nativeForcingHeat S s (b j) T P) →
    ∀ (O : TopologicalSpace.Opens M) (F : ℕ → ℝ → C^∞⟮I, M; ℝ⟯)
        (H : ℕ → ℝ → M → ℝ) (E₀ : M → ℝ) (τ : ℝ → M → ℝ),
    (∀ j, nativeBoundedTrial s (b j) T (F j)) →
    (∀ j, ∀ x, F j (b j) x = 0) →
    (∀ j, ∀ r ∈ Ioc s (b j), ∀ x, 0 ≤ H j r x ∧
      2 * H j r x - 2 * n ≤ deriv (fun t => F j t x) r - ΔG (S.family.metric r) (F j r) x) →
    (∃ L : ℝ, ∀ j, ∀ᵐ x ∂ν s, 0 ≤ F j s x + B * (b j - s) ^ 2 ∧ F j s x + B * (b j - s) ^ 2 ≤ L) →
    (∀ᵐ x ∂ν s, Tendsto (fun j => F j s x + B * (b j - s) ^ 2) atTop (𝓝 (E₀ x))) →
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => H j p.1 p.2) (D.regular ×ˢ (O : Set M))) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => τ p.1 p.2) (D.regular ×ˢ (O : Set M)) →
    (∀ r ∈ Ioo s T, Integrable (τ r) (ν r) ∧ (∀ᵐ x ∂ν r, x ∈ (O : Set M)) ∧
      ∀ x ∈ (O : Set M), Tendsto (fun j => H j r x) atTop (𝓝 (τ r x))) →
      nativeJointTraceBound s T n B ν E₀ τ

/-- Cut the two signs with the same exhaustion. Only the negative
trial needs domination by τ. No global upper bound for H is used. -/
theorem native_cut_trace_action {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) :
    nativeCutTraceActionContract S a T ν P := by
  intro hS hν s n B b hs hst hb ht hg O F V E₀ τ hf h0 hl hu he hv hτ hi
  obtain ⟨χ, hχ, hlim, hcut⟩ := native_compact_trials S O hS
  choose W hw hw' using fun j => hcut j (fun t x => 2 * V j t x) (contMDiffOn_const.mul (hv j))
  choose Z hz hz' using fun j => hcut j (fun t x => -τ t x) hτ.neg
  have hr : Ico s T ⊆ D.regular := (hg 0).1.1
  have hr' (r : ℝ) (h : r ∈ Ioo s T) : r ∈ D.regular := hr ⟨h.1.le, h.2⟩
  have hn (r : ℝ) (h : r ∈ Ioo s T) (x : M) (hx : x ∈ (O : Set M)) : 0 ≤ τ r x := by
    apply ge_of_tendsto ((hi r h).2.2 x hx)
    filter_upwards [ht.eventually (lt_mem_nhds h.2)] with j hj
    exact (hl j r ⟨h.1, hj.le⟩ x).1
  have hc (r : ℝ) (h : r ∈ Ioo s T) (j : ℕ) (x : M) : Z j r x ≤ 0 := by
    rw [hz j r (hr' r h)]
    by_cases hx : x ∈ (O : Set M)
    · exact mul_nonpos_of_nonneg_of_nonpos ((hχ j).2.2 x).1 (neg_nonpos.mpr (hn r h x hx))
    rw [image_eq_zero_of_notMem_tsupport (mt (@(hχ j).2.1 x) hx), zero_mul]
  have hW (j : ℕ) := hw' j s (b j) T (hb j).2 hr
  have hZ (j : ℕ) := hz' j s (b j) T (hb j).2 hr
  refine native_frozen_limit S a T ν P hS hν s n B b (fun _ => T) hs hst
    (fun j => ⟨(hb j).1, (hb j).2, le_rfl⟩) ht hg F W Z E₀ τ
    (fun j => ⟨hf j, (hW j).1, (hZ j).1⟩) h0 ?_ ?_ hu he ?_
  · intro j r h x
    have hrt : r ∈ Ioo s T := ⟨h.1, h.2.trans_lt (hb j).2⟩
    obtain ⟨hp, hd⟩ := hl j r h x
    refine ⟨?_, ?_, hc r hrt j x⟩
    · rw [hw j r (hr' r hrt)]
      exact (sub_le_sub (mul_le_of_le_one_left
        (mul_nonneg zero_le_two hp) ((hχ j).2.2 x).2) le_rfl).trans hd
    rw [hw j r (hr' r hrt)]
    exact mul_nonneg ((hχ j).2.2 x).1 (mul_nonneg zero_le_two hp)
  · intro j
    obtain ⟨A, hA, hA'⟩ := (hW j).2
    obtain ⟨C, _, hC⟩ := (hZ j).2
    exact ⟨max A C, hA.trans (le_max_left _ _), fun r h x =>
      ⟨(hA' r h x).trans (le_max_left _ _), (hC r h x).trans (le_max_right _ _)⟩⟩
  intro r h
  obtain ⟨hint, ho, hpt⟩ := hi r h
  refine ⟨hint, fun j _ => ?_, ?_⟩
  · filter_upwards [ho] with x hx
    rw [abs_of_nonpos (hc r h j x), hz j r (hr' r h), mul_neg, neg_neg]
    exact mul_le_of_le_one_left (hn r h x hx) ((hχ j).2.2 x).2
  filter_upwards [ho] with x hx
  constructor
  · apply ((hpt x hx).const_mul 2).congr'
    filter_upwards [hlim x hx] with j hj
    rw [hw j r (hr' r h), hj, one_mul]
  apply tendsto_const_nhds.congr'
  filter_upwards [hlim x hx] with j hj
  rw [hz j r (hr' r h), hj, one_mul]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_cut_trace_action))

end DifferentialGeometry.PDE.RicciFlow
end
