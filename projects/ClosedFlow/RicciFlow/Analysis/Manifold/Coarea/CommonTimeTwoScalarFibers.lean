/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TimeTwoScalarFiber
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarRegularity
import RicciFlow.Analysis.Sequences.FiniteTestDepth
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # One actual regular fiber on every original row

Successive scalar coarea constructs every fiber, including any initial rows
where the finite bad-image budget fails. Increasing finite depth is used only
for eventual avoidance. A uniformly bounded transverse image witness ensures
that one fixed finite potential sublevel meets every selected fiber.

The quantitative small projected bad-image estimates remain explicit inputs;
this module does not assert their geometric production.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.Analysis.Manifold.Coarea
universe u
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 2))) H} [I.Boundaryless]

section OneRow
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (s : ℝ) : MeasurableSpace {x : M // f x = s} := borel _
private local instance (f : M → ℝ) (s : ℝ) : BorelSpace {x : M // f x = s} := ⟨rfl⟩

/-- An actual realized regular fiber, equipped with the induced first-level
geometry used by scalar coarea and a bound for its original-Gram energy. -/
structure RegularTimeTwoScalarFiber
    (g : ℝ → SmoothRiemannianMetric I M) (f h : ℝ → M → ℝ)
    (w : ℝ → M → ℝ≥0∞) (T : ℝ) (L : ℝ≥0∞) where
  time : ℝ
  time_mem : time ∈ Ioo (T - 2) (T - 1)
  first : ℝ
  first_mem : first ∈ Ioo (-1 : ℝ) 1
  second : ℝ
  second_mem : second ∈ Ioo (-1 : ℝ) 1
  firstSmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f time)
  secondSmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h time)
  firstRegular : ∀ x, f time x = first → mfderiv I 𝓘(ℝ, ℝ) (f time) x ≠ 0
  nonempty : ∃ x : M, f time x = first ∧ h time x = second
  secondRegular :
    let _ := regularLevelChartedSpace firstSmooth first firstRegular
    let _ := regularLevelIsManifold firstSmooth first firstRegular
    ∀ x : {x : M // f time x = first}, h time x.1 = second →
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ)
        (h time ∘ Subtype.val) x ≠ 0
  energy_lt :
    let _ := regularLevelChartedSpace firstSmooth first firstRegular
    let _ := regularLevelIsManifold firstSmooth first firstRegular
    let _ : CompactSpace {x : M // f time x = first} :=
      isCompact_iff_compactSpace.mp (isClosed_eq firstSmooth.continuous continuous_const).isCompact
    let gL := regularLevelMetric (g time) firstSmooth first firstRegular
    (∫⁻ x in {x : {x : M // f time x = first} | h time x.1 = second},
      w time x.1 / ENNReal.ofReal
        (Real.sqrt (spatialTwoScalarGram (g time) (f time) (h time) x.1).det)
        ∂riemannianHausdorffMeasure gL n) < L

/-- Successive regularity in the selected object gives surjectivity of the
original pair differential at EVERY point of its actual nonempty fiber. -/
theorem RegularTimeTwoScalarFiber.pair_surjective
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber g f h w T L) (x : M)
    (hx₁ : f z.time x = z.first) (hx₂ : h z.time x = z.second) :
    Function.Surjective (mfderiv I ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (fun y => (f z.time y, h z.time y)) x) :=
  mfderiv_pair_surjective_of_successive_regular z.firstSmooth z.secondSmooth
    z.first z.firstRegular ⟨x, hx₁⟩ (z.secondRegular ⟨x, hx₁⟩ hx₂)

/-- One-row constructor from actual coarea. No chosen regular fiber is an input. -/
theorem exists_regularTimeTwoScalarFiber_avoiding
    (g : ℝ → SmoothRiemannianMetric I M) {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ}
    (hf : ∀ τ ∈ Ioo (T - 2) (T - 1), ContMDiff I 𝓘(ℝ, ℝ) ∞ (f τ))
    (hh : ∀ τ ∈ Ioo (T - 2) (T - 1), ContMDiff I 𝓘(ℝ, ℝ) ∞ (h τ))
    (hw : ∀ τ ∈ Ioo (T - 2) (T - 1), Measurable (w τ))
    (himage : ∀ τ ∈ Ioo (T - 2) (T - 1), ∀ s ∈ Ioo (-1 : ℝ) 1,
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ x : M, f τ x = s ∧ h τ x = t)
    {B : Set (ℝ × (ℝ × ℝ))} (hB : MeasurableSet B)
    (hsmall : volume.prod (volume.prod volume) B < 1 / 2)
    (hE : AEMeasurable (fun τ => ∫⁻ x, w τ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g τ))
        (volume.restrict (Ioo (T - 2) (T - 1))))
    {C : ℝ≥0} (henergy : (∫⁻ τ in Ioo (T - 2) (T - 1), ∫⁻ x, w τ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g τ)) ≤ C) :
    ∃ z : RegularTimeTwoScalarFiber g f h w T (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
      (z.time, (z.first, z.second)) ∉ B := by
  obtain ⟨τ, hτ, s, hs, t, ht, hreg, havoid, hne, htreg, hbound⟩ :=
    exists_time_nonempty_regular_two_scalar_fiber_avoiding_with_energy
      g hf hh hw himage hB hsmall hE henergy
  exact ⟨⟨τ, hτ, s, hs, t, ht, hf τ hτ, hh τ hτ, hreg, hne, htreg, hbound⟩, havoid⟩
end OneRow

section AllRows
variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- A SINGLE regular, nonempty, bounded-energy fiber on EVERY presented row.
Each fixed test holds eventually on this same sequence. Every selected fiber
also meets the one fixed finite potential sublevel supplied by disk coverage.
There is no test-dependent subsequence and no joint fiber-energy measurability. -/
theorem exists_all_row_regular_fibers_eventually_good
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (M i))
    (f h potential : ∀ i, ℝ → M i → ℝ) (w : ∀ i, ℝ → M i → ℝ≥0∞)
    (T : ℕ → ℝ) (Good : ∀ i, ℕ → ℝ → M i → Prop) (F₀ : ℝ)
    (hf : ∀ i τ, τ ∈ Ioo (T i - 2) (T i - 1) → ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i τ))
    (hh : ∀ i τ, τ ∈ Ioo (T i - 2) (T i - 1) → ContMDiff I 𝓘(ℝ, ℝ) ∞ (h i τ))
    (hw : ∀ i τ, τ ∈ Ioo (T i - 2) (T i - 1) → Measurable (w i τ))
    (hdisk : ∀ i τ, τ ∈ Ioo (T i - 2) (T i - 1) → ∀ s ∈ Ioo (-1 : ℝ) 1,
      ∀ t ∈ Ioo (-1 : ℝ) 1,
      ∃ x : M i, f i τ x = s ∧ h i τ x = t ∧ potential i τ x ≤ F₀)
    (B : ℕ → ℕ → Set (ℝ × (ℝ × ℝ)))
    (hB : ∀ i m, MeasurableSet (B i m))
    (hsmall : ∀ m, Tendsto (fun i => (volume.prod (volume.prod volume)) (B i m))
      atTop (𝓝 0))
    (hbad : ∀ i m τ, τ ∈ Ioo (T i - 2) (T i - 1) → ∀ x,
      f i τ x ∈ Ioo (-1 : ℝ) 1 → h i τ x ∈ Ioo (-1 : ℝ) 1 →
      ¬ Good i m τ x → (τ, (f i τ x, h i τ x)) ∈ B i m)
    (hE : ∀ i, AEMeasurable (fun τ => ∫⁻ x, w i τ x
      ∂riemannianVolumeMeasure (I := I) (M := M i) (g i τ))
        (volume.restrict (Ioo (T i - 2) (T i - 1))))
    {C : ℝ≥0} (henergy : ∀ i, (∫⁻ τ in Ioo (T i - 2) (T i - 1), ∫⁻ x, w i τ x
      ∂riemannianVolumeMeasure (I := I) (M := M i) (g i τ)) ≤ C) :
    ∃ z : ∀ i, RegularTimeTwoScalarFiber (g i) (f i) (h i) (w i) (T i)
        (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
      (∀ i, ∃ x : M i, f i (z i).time x = (z i).first ∧
        h i (z i).time x = (z i).second ∧ potential i (z i).time x ≤ F₀) ∧
      ∀ m, ∀ᶠ i in atTop, ∀ x : M i,
        f i (z i).time x = (z i).first → h i (z i).time x = (z i).second →
          Good i m (z i).time x := by
  classical
  let μ : Measure (ℝ × (ℝ × ℝ)) := volume.prod (volume.prod volume)
  have hfinite (j : ℕ) : ∀ᶠ i in atTop,
      (∑ m ∈ Finset.range (j + 1), μ (B i m)) < 1 / 2 := by
    have ht := tendsto_finsetSum (Finset.range (j + 1)) (fun m _ => hsmall m)
    have ht' : Tendsto (fun i => ∑ m ∈ Finset.range (j + 1), μ (B i m))
        atTop (𝓝 0) := by simpa only [Finset.sum_const_zero] using ht
    exact ht'.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨d, hd, hdi⟩ := RicciFlow.Analysis.exists_finite_test_depth_tendsto_atTop
    (fun j i => (∑ m ∈ Finset.range (j + 1), μ (B i m)) < 1 / 2) hfinite
  let U (i : ℕ) := ⋃ m ∈ Finset.range (d i + 1), B i m
  have hUm (i : ℕ) : MeasurableSet (U i) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) (fun m _ => hB i m)
  have hUi (i : ℕ) : μ (U i) ≤ ∑ m ∈ Finset.range (d i + 1), μ (B i m) :=
    measure_biUnion_finset_le _ _
  have hchoose (i : ℕ) (A : Set (ℝ × (ℝ × ℝ))) (hA : MeasurableSet A)
      (hAs : μ A < 1 / 2) :=
    exists_regularTimeTwoScalarFiber_avoiding (g i) (hf i) (hh i) (hw i)
      (fun τ hτ s hs t ht => (hdisk i τ hτ s hs t ht).imp fun x hx => ⟨hx.1, hx.2.1⟩)
      hA hAs (hE i) (henergy i)
  let z (i : ℕ) := if hi : μ (U i) < 1 / 2
    then (hchoose i (U i) (hUm i) hi).choose
    else (hchoose i ∅ MeasurableSet.empty (by simp)).choose
  refine ⟨z, ?_, ?_⟩
  · intro i
    exact hdisk i (z i).time (z i).time_mem (z i).first (z i).first_mem
      (z i).second (z i).second_mem
  · intro m
    have hg : ∀ᶠ i in atTop, μ (U i) < 1 / 2 :=
      hdi.mono fun i hi => (hUi i).trans_lt (hi (d i) le_rfl)
    filter_upwards [hg, hd.eventually (eventually_ge_atTop m)] with i hi hmi x hx₁ hx₂
    have havoid : ((z i).time, ((z i).first, (z i).second)) ∉ U i := by
      dsimp only [z]
      rw [dite_eq_left hi]
      exact (hchoose i (U i) (hUm i) hi).choose_spec
    by_contra hn
    apply havoid
    apply mem_iUnion₂.mpr
    refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    simpa only [hx₁, hx₂] using hbad i m (z i).time (z i).time_mem x
      (by rw [hx₁]; exact (z i).first_mem) (by rw [hx₂]; exact (z i).second_mem) hn
end AllRows

end RicciFlow.Analysis.Manifold.Coarea
