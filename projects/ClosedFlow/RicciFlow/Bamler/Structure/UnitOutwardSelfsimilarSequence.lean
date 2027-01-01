/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitOutwardSelfsimilarScale
import RicciFlow.Analysis.Sequences.FiniteTestDepth
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Expanding simultaneous scales on every late original row

Countable finite-depth selection converts the actual quantitative unit-budget
producer into radii tending to infinity and tolerances tending to zero. The
source index, coordinates, solution and supplied kernel are unchanged. The
product of tolerance and radius also tends to infinity, preserving strict
bad-radius/tolerance comparisons after the eventual blow-down. Only
an arbitrary positive scale is assigned to exceptional initial rows; all three
geometric tests hold on every sufficiently late ORIGINAL row.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Actual deep-entropy-bounded unit bad rows yield expanding radii with all
three tests and vanishing tolerances, below ANY supplied divergent ceiling
`U`, on the SAME ORIGINAL row sequence.
No good radii, almost-selfsimilarity, or near-maximal entropy is an input. -/
theorem exists_expanding_two_split_static_selfsimilar_scales_below
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (U : ℕ → ℝ) (hU : Tendsto U atTop atTop)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart (X i).time (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      (X i).time (δ i) 1 (X i).data.basepoint (y i))
    (hst : ∀ i, (X i).almostStatic (δ i))
    (hN : ∀ i, -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - (δ i)⁻¹) (X i).time (X i).data.basepoint) :
    ∃ η s : ℕ → ℝ,
      (∀ i, η i ∈ Ioo (0 : ℝ) 1 ∧ 0 < s i) ∧
      Tendsto η atTop (𝓝 0) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun i => η i * s i) atTop atTop ∧
      ∀ᶠ i in atTop,
        s i ≤ U i ∧ δ i * s i ^ 2 ≤ η i ∧
        -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
          ((X i).time - s i ^ 2) (X i).time (X i).data.basepoint ∧
        (X i).kernelStart ≤ splittingStart (X i).time (η i) (s i) ∧
        Icc (splittingStart (X i).time (η i) (s i)) (X i).time ⊆ (X i).domain.regular ∧
        IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
          (X i).time (η i) (s i) (X i).data.basepoint (y i) ∧
        IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel
          (X i).time (η i) (s i) (X i).data.basepoint ∧
        IsAlmostSelfsimilar (X i).data.S (X i).kernel
          (X i).time (η i) (s i) (X i).data.basepoint := by
  classical
  let e : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2)
  let L : ℕ → ℝ := fun j => ((j : ℝ) + 2) ^ 2
  let R : ℕ → ℝ := fun j => L j / outwardSelfsimilarScaleFraction Y (e j)
  have he (j : ℕ) : e j ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [e]
    constructor
    · positivity
    · apply (div_lt_one (by positivity : (0 : ℝ) < (j : ℝ) + 2)).mpr
      linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
  have hLlower (j : ℕ) : (j : ℝ) + 1 ≤ L j := by
    dsimp only [L]
    nlinarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ)), sq_nonneg (j : ℝ)]
  have hL (j : ℕ) : 1 ≤ L j := by
    calc
      1 ≤ (j : ℝ) + 1 := by
        linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
      _ ≤ L j := hLlower j
  have heL (j : ℕ) : e j * L j = (j : ℝ) + 2 := by
    dsimp only [e, L]
    rw [one_div, pow_two, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (j : ℝ) + 2 ≠ 0), one_mul]
  let P := fun j i => δ i * R j ^ 2 ≤ e j ∧ R j ≤ U i
  have hP (j : ℕ) : ∀ᶠ i in atTop, P j i := by
    have ht : Tendsto (fun i => δ i * R j ^ 2) atTop (𝓝 0) := by
      simpa only [zero_mul] using hδ.mul_const (R j ^ 2)
    filter_upwards [ht.eventually (isOpen_Iio.mem_nhds (he j).1),
      hU.eventually (eventually_ge_atTop (R j))] with i hi hUi
    exact ⟨hi.le, hUi⟩
  obtain ⟨d, hd, hdi⟩ := RicciFlow.Analysis.exists_finite_test_depth_tendsto_atTop P hP
  have hgood : ∀ᶠ i in atTop, P (d i) i := hdi.mono fun i hi => hi (d i) le_rfl
  have hpick (i : ℕ) (hi : P (d i) i) :=
    exists_outward_two_split_static_selfsimilar_scale hdim Y (he (d i)) (hL (d i))
      (X i) (ha i) (hJ i) (y i) (hy i) (hst i) (hN i) hi.1
  let s : ℕ → ℝ := fun i => if hi : P (d i) i then (hpick i hi).choose else 1
  let η : ℕ → ℝ := fun i => e (d i)
  have hlower (i : ℕ) (hi : P (d i) i) : L (d i) ≤ s i := by
    dsimp only [s]
    rw [dite_eq_left hi]
    exact (hpick i hi).choose_spec.1.1
  have hs0 (i : ℕ) : 0 < s i := by
    by_cases hi : P (d i) i
    · exact lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (hL (d i))) (hlower i hi)
    · simp only [s, dite_eq_right hi]
      norm_num
  have hezero : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hnatLarge : Tendsto (fun i => (d i : ℝ) + 2) atTop atTop := by
    have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      ((tendsto_add_atTop_nat 2).comp hd)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using hn
  have hprodLarge : Tendsto (fun i => η i * s i) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ hnatLarge
    filter_upwards [hgood] with i hi
    have hm := mul_le_mul_of_nonneg_left (hlower i hi) (he (d i)).1.le
    change (d i : ℝ) + 2 ≤ e (d i) * s i
    simpa only [heL] using hm
  have hsLarge : Tendsto s atTop atTop := by
    apply tendsto_atTop_mono' atTop (Eventually.of_forall fun i => ?_) hprodLarge
    change e (d i) * s i ≤ s i
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (he (d i)).2.le (hs0 i).le
  refine ⟨η, s, fun i => ⟨he (d i), hs0 i⟩, hezero.comp hd, hsLarge, hprodLarge, ?_⟩
  filter_upwards [hgood] with i hi
  have hh := (hpick i hi).choose_spec.2
  dsimp only [η, s]
  rw [dite_eq_left hi]
  exact ⟨(hpick i hi).choose_spec.1.2.trans hi.2, hh⟩

/-- Actual deep-entropy-bounded unit bad rows yield expanding radii with all
three tests and vanishing tolerances, on the SAME ORIGINAL row sequence.
No good radii, almost-selfsimilarity, or near-maximal entropy is an input. -/
theorem exists_expanding_two_split_static_selfsimilar_scales
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart (X i).time (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      (X i).time (δ i) 1 (X i).data.basepoint (y i))
    (hst : ∀ i, (X i).almostStatic (δ i))
    (hN : ∀ i, -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - (δ i)⁻¹) (X i).time (X i).data.basepoint) :
    ∃ η s : ℕ → ℝ,
      (∀ i, η i ∈ Ioo (0 : ℝ) 1 ∧ 0 < s i) ∧
      Tendsto η atTop (𝓝 0) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun i => η i * s i) atTop atTop ∧
      ∀ᶠ i in atTop,
        δ i * s i ^ 2 ≤ η i ∧
        -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
          ((X i).time - s i ^ 2) (X i).time (X i).data.basepoint ∧
        (X i).kernelStart ≤ splittingStart (X i).time (η i) (s i) ∧
        Icc (splittingStart (X i).time (η i) (s i)) (X i).time ⊆ (X i).domain.regular ∧
        IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
          (X i).time (η i) (s i) (X i).data.basepoint (y i) ∧
        IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel
          (X i).time (η i) (s i) (X i).data.basepoint ∧
        IsAlmostSelfsimilar (X i).data.S (X i).kernel
          (X i).time (η i) (s i) (X i).data.basepoint := by
  have hU : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨η, s, hpos, hηzero, hsLarge, hprodLarge, hprofiles⟩ :=
    exists_expanding_two_split_static_selfsimilar_scales_below hdim Y X δ hδ
      (fun i : ℕ => (i : ℝ) + 1) hU ha hJ y hy hst hN
  exact ⟨η, s, hpos, hηzero, hsLarge, hprodLarge, hprofiles.mono fun _ hi => hi.2⟩

end RicciFlow.Bamler.Structure
