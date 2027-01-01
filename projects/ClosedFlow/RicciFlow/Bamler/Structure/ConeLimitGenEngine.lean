/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineConeGen
import RicciFlow.Bamler.Structure.ConeLimitEngineTimeShift

/-! # The cone-limit engine in dimension `n`, closed over its children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5777, proof lines 5779–5856).
This is the dimension-`n` mirror of `ConeLimitEngineChildren` and
`ConeLimitEngineTimeShift`, over the frozen `SplitConeLimitGen` of
`ConeLimitEngineConeGen`:

* `SplitConeLimitZeroStatementGen`: the engine for rows with pole time zero;
* `splitConeLimitTimeShiftGen` (proved): time normalization, the proof of
  `splitConeLimitTimeShift` with `𝓡 4` replaced by `𝓡 n`;
* `SplitConeLimitOfPairLimitStatementGen`: the almost-cone child over an actual
  `𝔽`-limit of the kernel-slab pairs, on the compact-link diagonal `k + Δ = n` and for
  link dimension `m ≤ 3` (the sectional-curvature-one field of `SplitConeLimitGen` comes
  from an Einstein link only in link dimension at most three);
* `splitConeLimitStatementGen_of_children` (proved), the dimension-`n` mirror of
  `splitConeLimitStatement_of_children` with `k + Δ = n` and `m + k + 1 = n` in place of
  `k + Δ = 4` and `m + k = 3`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The dimension-`n` engine statement restricted to rows with pole time zero. -/
def SplitConeLimitZeroStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m Δ : ℕ) : Prop :=
  Module.finrank ℝ E = n → m + k = n - 1 → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ),
  SplitStaticRows k A X δ y → (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    Nonempty (SplitConeLimitGen n k m X y t)

/-- **Child 1 in dimension `n` (time normalization).** The engine for rows with pole time
zero gives the engine for all rows. -/
def SplitConeLimitTimeShiftStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m Δ : ℕ) : Prop :=
  SplitConeLimitZeroStatementGen.{u} E n k m Δ → SplitConeLimitStatementGen.{u} E n k m Δ

/-- **Child 1 in dimension `n`, proved for `n ≠ 0`.** The proof of
`splitConeLimitTimeShift`, with the model `𝓡 n`: translate each source to pole time zero,
apply the engine at the shifted slices, and transport the cone limit back with the same
limit, charts, link and cone map. -/
theorem splitConeLimitTimeShiftGen {n k m Δ : ℕ} (hn : n ≠ 0) :
    SplitConeLimitTimeShiftStatementGen.{u} E n k m Δ := by
  intro hzero hdim hmk hWA A X δ y hrows hself t hage
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hslab := hrows.hasRegularKernelSlab
  have hstart : ∀ i, (X i).kernelStart ≤ (X i).time - 1 := fun i => by
    have h1 := hrows.kernel_start i
    have h2 : 4 ≤ (δ i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (hrows.tolerance_pos i)]
      simpa only [one_div] using hrows.tolerance_le i
    simp only [splittingStart, one_pow, mul_one] at h1
    linarith only [h1, h2]
  have hε : ∀ i, δ i ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨hrows.tolerance_pos i, (hrows.tolerance_le i).trans_lt (by norm_num)⟩
  let Z : ℕ → ClosedUnitRicciSource.{u} E := fun i => (X i).timeShift (hslab i)
  let y' : ∀ i, Fin k → ℝ → (Z i).data.M → ℝ := fun i =>
    rescaledSplittingCoordinates 1 (X i).time (y i)
  let t' : ℕ → ℝ := fun i => t i - (X i).time
  have hrowsZ : SplitStaticRows k A Z δ y' :=
    { tolerance_pos := hrows.tolerance_pos
      tolerance_tendsto := hrows.tolerance_tendsto
      tolerance_le := hrows.tolerance_le
      kernel_start := fun i => by
        change ((X i).timeShift (hslab i)).kernelStart ≤
          splittingStart ((X i).timeShift (hslab i)).time (δ i) 1
        rw [ClosedUnitRicciSource.timeShift_kernelStart, ClosedUnitRicciSource.timeShift_time]
        have h1 := hrows.kernel_start i
        simp only [splittingStart] at h1 ⊢
        linarith only [h1]
      regular := fun i => (X i).timeShift_regular (hslab i)
      entropy := fun i => by
        change -A ≤ ((X i).timeShift (hslab i)).entropy
        rw [(X i).timeShift_entropy (hslab i) (hstart i)]
        exact hrows.entropy i
      split := fun i => (X i).timeShift_split (hslab i) (hε i) (hrows.split i)
      static := fun i => (X i).timeShift_almostStatic (hslab i) (hrows.static i) }
  have hselfZ : ∀ i, IsAlmostSelfsimilar (Z i).data.S (Z i).kernel (Z i).time (δ i) 1
      (Z i).data.basepoint := fun i =>
    (X i).timeShift_selfsimilar (hslab i) (hrows.kernel_start i) (hself i)
  have hageZ : ∀ i, (Z i).time - t' i ∈ Icc (1 : ℝ) 2 := fun i => by
    change (0 : ℝ) - (t i - (X i).time) ∈ Icc (1 : ℝ) 2
    rw [zero_sub, neg_sub]
    exact hage i
  obtain ⟨L⟩ := hzero hdim hmk hWA A Z δ y' hrowsZ (fun i => rfl) hselfZ t' hageZ
  have hmeas : ∀ i, conjugateKernelMeasure (Z i).data.S.base.metric (Z i).kernel (Z i).time
      (Z i).data.basepoint (t' i) =
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) := fun i =>
    (X i).timeShift_conjugateKernelMeasure (hslab i) (t i) (X i).data.basepoint
  exact ⟨{ L with
    entropy_converges := L.entropy_converges.congr fun i =>
      (X (L.subsequence i)).timeShift_entropy (hslab _) (hstart _)
    age_converges := L.age_converges.congr fun i => by
      change (0 : ℝ) - (t (L.subsequence i) - (X (L.subsequence i)).time) = _
      ring
    metric_converges := fun c hc K hK hKc => by
      obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hK hKc
      refine ⟨η, hη, fun p => ?_⟩
      convert hconv p using 1
      funext i
      exact ((X (L.subsequence i)).timeShift_rowMetricCoord (hslab _) (t _)
        (L.chart i) c).symm
    potential_converges := fun c hc => by
      convert L.potential_converges c hc using 1
      funext i z
      exact ((X (L.subsequence i)).timeShift_kernelPotential (hslab _) (t _) _ _).symm
    coordinate_converges := fun a c hc => by
      convert L.coordinate_converges a c hc using 1
      funext i z
      exact (rescaledSplittingCoordinates_one_sub _ (y _) a (t _) _).symm
    tests := fun h h0 h1 => by
      have hL := L.tests h h0 h1
      simp only [hmeas] at hL
      exact hL }⟩

/-- **Child 3 in dimension `n` (almost-cone, `Thm_limit_from_almost_cone`).** Split static,
selfsimilar rows with pole time zero on an `n`-dimensional model, an actual `𝔽`-limit of
their kernel-slab pairs and slices of age in `[1, 2]` have a cone limit with an
`m`-dimensional link, `m + k + 1 = n`, given the working assumption at `Δ` with
`k = n - Δ` (`k + Δ = n`, compact link, line 5776) and `m ≤ 3` (so that the Einstein link
`Ric_N = (m - 1) g_N` has sectional curvature one). -/
def SplitConeLimitOfPairLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hmk : m + k + 1 = n, k + Δ = n → m ≤ 3 →
  WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    Nonempty (SplitConeLimitGen n k m X y t)

/-- **The dimension-`n` engine closed over its children**, on the diagonal `k + Δ = n` and
for link dimension `m ≤ 3`. The proved row adapter and `𝔽`-limit
(`SplitStaticRows.kernelSlabPairLimit`) supply the pair limit, the almost-cone child gives the
cone limit for rows with pole time zero, and the proved time normalization removes that
restriction. -/
theorem splitConeLimitStatementGen_of_children {n k m Δ : ℕ} (hkΔ : k + Δ = n) (hm : m ≤ 3)
    (hn : n ≠ 0) (hcone : SplitConeLimitOfPairLimitStatementGen.{u} E n k m Δ) :
    SplitConeLimitStatementGen.{u} E n k m Δ := by
  refine splitConeLimitTimeShiftGen hn ?_
  intro hdim hmk hWA A X δ y hrows htime hself t hage
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact hcone hdim (by omega) hkΔ hm hWA A X δ y hrows htime hself
    (hrows.kernelSlabPairLimit htime) t hage

end RicciFlow.Bamler.Structure
