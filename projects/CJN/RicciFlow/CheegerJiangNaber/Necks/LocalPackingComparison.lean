/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingComparison
import RicciFlow.MeasureTheory.Measure.VagueBallGrowth
import RicciFlow.MeasureTheory.Measure.DirectedRestriction

/-! A direct packing comparison using compact-test convergence and a
countable exhaustion by interior windows. Neither global finite weak
convergence nor one observation radius for the whole center set is assumed.
Actual common-ambient convergence, local growth, support and atom inputs still
require geometric proofs. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology CompactlySupported

namespace CheegerJiangNaber.NeckGeometry
variable {X ι : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {L : Filter ι} [NeBot L]

/-- Interior windows suffice for the zero-center comparison; their admissible
observation radii may decrease to zero toward the outer boundary. -/
theorem zeroCenters_le_hausdorff_of_compactTest_tendsto (N : NeckGeometry n k δ η p)
    {ν : Measure X} {νs : ι → Measure X}
    [IsFiniteMeasureOnCompacts ν] [∀ i, IsFiniteMeasureOnCompacts (νs i)]
    (hν : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂νs i) L
      (𝓝 (∫⁻ x, f x ∂ν))) (C : ℝ≥0) (hC : 0 < C)
    (hzero : ∀ ρ : ℝ, ρ < 2 → ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ zeroRadiusCenters N.centers N.radius ∩ closedBall p ρ,
        ∃ (xs : ι → X) (rs : ι → ℝ), Tendsto xs L (𝓝 x) ∧ Tendsto rs L (𝓝 0) ∧
          ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
            νs i (ball (xs i) s) ≤ (C : ℝ≥0∞) * ENNReal.ofReal s ^ k) :
    ν.restrict (zeroRadiusCenters N.centers N.radius) ≤
      (C : ℝ≥0∞) • (μH[(k : ℝ)]).restrict (zeroRadiusCenters N.centers N.radius) := by
  let Z := zeroRadiusCenters N.centers N.radius
  let S := fun q : {q : ℚ // (q : ℝ) < 2} => Z ∩ closedBall p (q.1 : ℝ)
  have heq : Z = ⋃ q, S q := by
    ext x
    constructor
    · intro hx
      have hx2 : dist x p < 2 := by
        obtain ⟨y, _, rfl⟩ := hx
        exact N.centers_subset y.property
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hx2
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hx, hxq.le⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact hq.1
  have hdir : Directed (· ⊆ ·) S := by
    intro q q'
    rcases le_total (q.1 : ℝ) (q'.1 : ℝ) with h | h
    · exact ⟨q', inter_subset_inter_right _ (closedBall_subset_closedBall h), Subset.rfl⟩
    · exact ⟨q, Subset.rfl, inter_subset_inter_right _ (closedBall_subset_closedBall h)⟩
  have hlocal : ∀ q, ν.restrict (S q) ≤ ((C : ℝ≥0∞) • μH[(k : ℝ)]).restrict (S q) := by
    intro q
    obtain ⟨R, hR, happrox⟩ := hzero q.1 q.property
    rw [Measure.restrict_smul]
    exact restrict_le_hausdorffMeasure_of_compactTest_tendsto hν k
      (N.measurable_zeroRadiusCenters.inter isClosed_closedBall.measurableSet) C hC hR happrox
  have h := Measure.restrict_iUnion_le_of_directed hdir hlocal
  rw [← heq, Measure.restrict_smul] at h
  exact h

/-- Compact-test convergence and interior-window growth give direct comparison
with the actual packing measure. Positive-atom and support inputs remain explicit. -/
theorem localLimit_le_packing (N : NeckGeometry n k δ η p)
    {ν : Measure X} {νs : ι → Measure X}
    [IsFiniteMeasureOnCompacts ν] [∀ i, IsFiniteMeasureOnCompacts (νs i)]
    (hν : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂νs i) L
      (𝓝 (∫⁻ x, f x ∂ν)))
    (A C : ℝ≥0) (hC : 0 < C) (hCA : C ≤ A * hausdorffVolumeNormalization k)
    (hsupport : ν N.centersᶜ = 0)
    (hzero : ∀ ρ : ℝ, ρ < 2 → ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ zeroRadiusCenters N.centers N.radius ∩ closedBall p ρ,
        ∃ (xs : ι → X) (rs : ι → ℝ), Tendsto xs L (𝓝 x) ∧ Tendsto rs L (𝓝 0) ∧
          ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
            νs i (ball (xs i) s) ≤ (C : ℝ≥0∞) * ENNReal.ofReal s ^ k)
    (hatom : ∀ x : PositiveRadiusCenter N.centers N.radius,
      ν {(x.1 : X)} ≤ (A : ℝ≥0∞) * (N.radius x.1 : ℝ≥0∞) ^ k) :
    ν ≤ (A : ℝ≥0∞) • neckPackingMeasure k N.centers N.radius := by
  apply N.measure_le_packing_of_zero_and_atoms ν A hsupport ?_ hatom
  apply (N.zeroCenters_le_hausdorff_of_compactTest_tendsto hν C hC hzero).trans
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.smul_apply, Measure.restrict_apply hS, normalizedHausdorffMeasure]
  change (C : ℝ≥0∞) * μH[(k : ℝ)] (S ∩ zeroRadiusCenters N.centers N.radius) ≤
    (A : ℝ≥0∞) * ((hausdorffVolumeNormalization k : ℝ≥0∞) *
      μH[(k : ℝ)] (S ∩ zeroRadiusCenters N.centers N.radius))
  rw [← mul_assoc]
  gcongr
  exact_mod_cast hCA

end CheegerJiangNaber.NeckGeometry
