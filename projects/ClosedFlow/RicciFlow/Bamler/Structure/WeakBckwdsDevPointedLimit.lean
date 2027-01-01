/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChildren
import RicciFlow.Bamler.Structure.ConeLimitGenProved

/-! # Child (0) of the flat development: a row-maximal cone limit, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (`Thm_limit_from_almost_cone`). This file proves the frozen
`WeakBckwdsDevPointedLimitStatement` (`WeakBckwdsDevChildren.lean`).

The proved closing `splitConeLimitStatementGen'_two_proved` forgets row-maximality. Here the
closing is re-run keeping the witness:

* `rowMaximalConeLimitGen_two_zero`: for rows with pole time zero, the row-maximal static
  slice (`rowMaximalStaticSliceGen_two_proved`) carries a cone layer
  (`hessianConeStructureGen_of_children` over the proved children), with the same static part;
* `ClosedUnitRicciSource.timeShift_curvatureRadius`: the time translation of a source keeps
  the curvature radius (`curvatureRadius_parabolicSolution` at scale one);
* `rowMaximalConeLimitGen_two`: the time normalization of `splitConeLimitTimeShiftGen`,
  transporting row-maximality back;
* `weakBckwdsDevPointedLimit`: rows with (i)–(v) are, from some index `N` on, split static
  rows at `δᵢ = max εᵢ Dᵢ⁻¹`; the cone limit of the tail is a cone limit of the rows along
  the shifted subsequence (orientations of all rows orient the tail rows).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace ClosedUnitRicciSource

/-- The time translation to pole time zero keeps the curvature radius:
`r_Rm` of the shifted flow at `t - T` is `r_Rm` of the flow at `t`. -/
theorem timeShift_curvatureRadius [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab) (t : ℝ) (x : X.data.M) :
    curvatureRadius (X.timeShift h).data.S x (t - X.time) = curvatureRadius X.data.S x t := by
  have hT : X.time ∈ X.domain.carrier := X.domain.regular_subset (h.2 ⟨h.1.le, le_rfl⟩)
  change curvatureRadius (parabolicSolution X.data.S X.time 1 one_pos hT) x (t - X.time) = _
  rw [curvatureRadius_parabolicSolution, Real.sqrt_one, ENNReal.ofReal_one, one_mul,
    DifferentialGeometry.PDE.RicciFlow.parabolicTime, div_one, add_sub_cancel]

end ClosedUnitRicciSource

/-- **A row-maximal cone limit for rows with pole time zero** (`(k, m, Δ) = (n - 2, 1, 2)`):
the row-maximal static slice with its cone layer. -/
theorem rowMaximalConeLimitGen_two_zero {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (h2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2) (A : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows (n - 2) A X δ y)
    (htime : ∀ i, (X i).time = 0)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) :
    ∃ C : SplitConeLimitGen n (n - 2) 1 X y t, C.toSplitStaticLimitGen.IsRowMaximal := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L, hL⟩ := rowMaximalStaticSliceGen_two_proved (E := E) n hdim (by omega) (by omega)
    hWA A X δ y hrows htime hself (hrows.kernelSlabPairLimit htime) t hage
  have hR := radialIdentitiesGen_proved (E := E) hdim (by omega) A X δ y hrows hself t hage L
  have hS := rowProperShellsGen_proved (E := E) (Δ := 2) hdim (by omega) (by omega) hWA A X δ
    y hrows htime hself t hage L hL hR
  obtain ⟨C, hC⟩ := hessianConeStructureGen_of_children (m := 1) hessianConeChartGen_proved
    coneLinkEinsteinGen_one coneMeasureGen_proved coneLinkOrientationGen_proved hdim
    (by omega) (by norm_num) A X δ y hrows t hage L hR hS
  exact ⟨C, hC ▸ hL⟩

/-- **A row-maximal cone limit for split static, selfsimilar rows** at `(n - 2, 1, 2)`: the
time normalization of `splitConeLimitTimeShiftGen`, keeping row-maximality. -/
theorem rowMaximalConeLimitGen_two {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (h2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2) (A : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows (n - 2) A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) :
    ∃ C : SplitConeLimitGen n (n - 2) 1 X y t, C.toSplitStaticLimitGen.IsRowMaximal := by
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
  let y' : ∀ i, Fin (n - 2) → ℝ → (Z i).data.M → ℝ := fun i =>
    rescaledSplittingCoordinates 1 (X i).time (y i)
  let t' : ℕ → ℝ := fun i => t i - (X i).time
  have hrowsZ : SplitStaticRows (n - 2) A Z δ y' :=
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
  obtain ⟨L, hL⟩ := rowMaximalConeLimitGen_two_zero hdim h2 hWA A Z δ y' hrowsZ
    (fun i => rfl) hselfZ t' hageZ
  have hmeas : ∀ i, conjugateKernelMeasure (Z i).data.S.base.metric (Z i).kernel (Z i).time
      (Z i).data.basepoint (t' i) =
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) := fun i =>
    (X i).timeShift_conjugateKernelMeasure (hslab i) (t i) (X i).data.basepoint
  refine ⟨{ L with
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
      exact hL }, hL.1, ?_⟩
  intro ρ hρ G x hcr hpot
  exact hL.2 ρ hρ G x
    (fun i => (hcr i).trans_eq
      ((X (L.subsequence i)).timeShift_curvatureRadius (hslab _) (t _) (x i)).symm)
    (fun i => ((X (L.subsequence i)).timeShift_kernelPotential (hslab _) (t _) _ _).trans_le
      (hpot i))

/-- **Child (0) of the flat development, proved** (Bamler III, lines 7186–7199). Rows with
(i)–(v) are, from some index `N` on, split static, selfsimilar rows at
`δᵢ = max εᵢ Dᵢ⁻¹`; the row-maximal cone limit of the tail, with its subsequence shifted by
`N`, is a row-maximal cone limit of the rows. -/
theorem weakBckwdsDevPointedLimit : WeakBckwdsDevPointedLimitStatement.{u} E := by
  intro hWA n hdim h2 Y X D ε y U ψ hrows t hage
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hrows.window_tendsto.eventually_ge_atTop 5).and
    (hrows.tolerance_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  let δ : ℕ → ℝ := fun i => max (ε (i + N)) (D (i + N))⁻¹
  have hD5 : ∀ i, 5 ≤ D (i + N) := fun i => (hN (i + N) (by omega)).1
  have hq : ∀ i, ε (i + N) ≤ 1 / 4 := fun i => (hN (i + N) (by omega)).2
  have hDpos : ∀ i, 0 < D (i + N) := fun i => by linarith [hD5 i]
  have hδpos : ∀ i, 0 < δ i := fun i => lt_max_of_lt_left (hrows.tolerance_pos _)
  have hδε : ∀ i, ε (i + N) ≤ δ i := fun i => le_max_left _ _
  have hδD : ∀ i, (δ i)⁻¹ ≤ D (i + N) := fun i =>
    (inv_le_comm₀ (hδpos i) (hDpos i)).2 (le_max_right _ _)
  have hδq : ∀ i, δ i ≤ 1 / 4 := by
    intro i
    have h4 : (D (i + N))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [hD5 i])
    exact max_le (hq i) (by linarith)
  have hδ1 : ∀ i, δ i < 1 := fun i => by linarith [hδq i]
  have hσ : Tendsto (fun i => i + N) atTop atTop := tendsto_add_atTop_nat N
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (hrows.tolerance_tendsto.comp hσ).max
      (tendsto_inv_atTop_zero.comp (hrows.window_tendsto.comp hσ))
    rw [max_self] at h
    exact h
  have hrows' : SplitStaticRows (n - 2) Y (fun i => X (i + N)) δ (fun i => y (i + N)) :=
    { tolerance_pos := hδpos
      tolerance_tendsto := hδlim
      tolerance_le := hδq
      kernel_start := fun i => by
        simp only [splittingStart, one_pow, mul_one]
        linarith [hδD i, hrows.kernel_start (i + N)]
      regular := fun i => hrows.regular _
      entropy := fun i => hrows.entropy _
      split := fun i => (hrows.split _).restrict_radius (hrows.tolerance_pos _) one_pos le_rfl
        (by simpa only [one_pow, mul_one] using hδε i)
      static := fun i => ((isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1
        (hrows.static _)).mono (hδε i) (hδ1 i) }
  obtain ⟨C, hC⟩ := rowMaximalConeLimitGen_two hdim h2 hWA Y (fun i => X (i + N)) δ
    (fun i => y (i + N)) hrows' (fun i => (hrows.selfsimilar _).mono (hδε i) (hδ1 i))
    (fun i => t (i + N)) (fun i => hage _)
  exact ⟨{ C with
    subsequence := fun i => C.subsequence i + N
    strictMono := fun _ _ hab => Nat.add_lt_add_right (C.strictMono hab) N
    link_orientation := fun o => C.link_orientation fun i => o (i + N) }, hC⟩

end RicciFlow.Bamler.Structure
