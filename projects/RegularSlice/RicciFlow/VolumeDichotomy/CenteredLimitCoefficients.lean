/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
import RicciFlow.VolumeDichotomy.CenteredLimitHessian
import DifferentialGeometry.Analysis.Calculus.MapConvergence.DerivativeBounds
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Parameter

/-! # Actual higher connection and Ricci coefficient bounds from metric convergence -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- All actual Christoffel coefficient jets are bounded on compact chart patches.
The input is genuine metric coefficient convergence. -/
theorem centeredLimit_christoffel_jet_bounds
    (g : ℕ → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (p : M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j)
      (chartGramOnE (I := I) gLim p i j))
    (i j k : Fin (Module.finrank ℝ E)) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℕ → ℝ, (∀ r, 0 ≤ C r) ∧ ∀ r n z, z ∈ K →
      ‖iteratedFDeriv ℝ r (chartChristoffel (I := I) (g n) p i j k) z‖ ≤ C r := by
  have hWi : W ⊆ interior (extChartAt I p).target := interior_maximal hWt hW
  have hconv := mapCInfConvergence_chartChristoffel_of_gram g gLim p hW hWt hgram i j k
  exact hconv.exists_iteratedFDeriv_bound hW
      (fun n => (chartChristoffel_contDiffOn_interior (g n) p i j k).mono hWi)
      ((chartChristoffel_contDiffOn_interior gLim p i j k).mono hWi) hK hKW

/-- All actual Ricci coefficient jets are bounded on the same incomplete chart patch. -/
theorem centeredLimit_ricci_jet_bounds
    (g : ℕ → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (p : M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j)
      (chartGramOnE (I := I) gLim p i j))
    (i j : Fin (Module.finrank ℝ E)) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℕ → ℝ, (∀ r, 0 ≤ C r) ∧ ∀ r n z, z ∈ K →
      ‖iteratedFDeriv ℝ r (chartRicciTensor (I := I) (g n) p i j) z‖ ≤ C r := by
  have hWi : W ⊆ interior (extChartAt I p).target := interior_maximal hWt hW
  have hconv := mapCInfConvergence_chartRicci_of_gram g gLim p hW hWt hgram i j
  exact hconv.exists_iteratedFDeriv_bound hW
      (fun n => (chartRicciTensor_contDiffOn_interior (g n) p i j).mono hWi)
      ((chartRicciTensor_contDiffOn_interior gLim p i j).mono hWi) hK hKW

/-- Actual jets of a linear forcing are controlled by coefficient bounds and
actual jets of its two smooth fields. -/
theorem centeredLimit_linear_forcing_jet_bound
    {W K : Set E} (hW : IsOpen W) (hKW : K ⊆ W)
    (A B : ℕ → E → ℝ) (hA : ∀ n, ContDiffOn ℝ ∞ (A n) W)
    (hB : ∀ n, ContDiffOn ℝ ∞ (B n) W) (a b : ℕ → ℝ) (r : ℕ)
    {C D : ℝ} (hCA : ∀ n z, z ∈ K → ‖iteratedFDeriv ℝ r (A n) z‖ ≤ C)
    (hDB : ∀ n z, z ∈ K → ‖iteratedFDeriv ℝ r (B n) z‖ ≤ D)
    (ha : ∀ᶠ n in atTop, |a n| ≤ 1) (hb : ∀ᶠ n in atTop, |b n| ≤ 1) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (fun y => a n*A n y-b n*B n y) z‖ ≤ C+D := by
  filter_upwards [ha, hb] with n han hbn
  intro z hz
  have hcA := (hA n).contDiffAt (hW.mem_nhds (hKW hz))
  have hcB := (hB n).contDiffAt (hW.mem_nhds (hKW hz))
  have hAr : ContDiffAt ℝ r (A n) z := hcA.of_le (by simp)
  have hBr : ContDiffAt ℝ r (B n) z := hcB.of_le (by simp)
  change ‖iteratedFDeriv ℝ r (a n • A n - b n • B n) z‖ ≤ _
  have hAs : ContDiffAt ℝ r (a n • A n) z := by
    change ContDiffAt ℝ r (fun y => a n • A n y) z
    exact hAr.const_smul (a n)
  have hBs : ContDiffAt ℝ r (b n • B n) z := by
    change ContDiffAt ℝ r (fun y => b n • B n y) z
    exact hBr.const_smul (b n)
  rw [iteratedFDeriv_sub_apply hAs hBs,
    iteratedFDeriv_const_smul_apply hAr, iteratedFDeriv_const_smul_apply hBr]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right han (norm_nonneg _)).trans (by simpa using hCA n z hz))
    ((mul_le_mul_of_nonneg_right hbn (norm_nonneg _)).trans (by simpa using hDB n z hz))

/-- Genuine centered metric/Ricci forcing has every actual coordinate jet bounded.
This supplies the forcing side of the scalar-gradient bootstrap. -/
theorem centeredLimit_geometric_forcing_jet_bounds
    (g : ℕ → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (p : M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j)
      (chartGramOnE (I := I) gLim p i j))
    (Q f₀ θ : ℕ → ℝ) {m B : ℝ} (hm : 0 < m)
    (hQ : ∀ᶠ n in atTop, m ≤ Q n) (hf : Tendsto f₀ atTop atTop)
    (hscale : Tendsto (fun n => Q n / f₀ n) atTop (𝓝 0))
    (hθ : ∀ᶠ n in atTop, |θ n| ≤ B)
    (i j : Fin (Module.finrank ℝ E)) (r : ℕ) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (fun y =>
        (chartGramOnE (I := I) (g n) p i j y / 2 -
          Q n*θ n*chartRicciTensor (I := I) (g n) p i j y) /
            Real.sqrt (Q n*f₀ n)) z‖ ≤ C := by
  have hWi : W ⊆ interior (extChartAt I p).target := interior_maximal hWt hW
  have hcG (n : ℕ) := (chartGramOnE_contDiffOn (I := I) (g n) p i j).mono hWt
  have hcR (n : ℕ) := (chartRicciTensor_contDiffOn_interior (I := I) (g n) p i j).mono hWi
  obtain ⟨C, _, hC⟩ := (hgram i j).exists_iteratedFDeriv_bound hW hcG
    ((chartGramOnE_contDiffOn (I := I) gLim p i j).mono hWt) hK hKW
  obtain ⟨D, _, hD⟩ := centeredLimit_ricci_jet_bounds g gLim p hW hWt hgram i j hK hKW
  have ha := (centeredLimit_denominator_rates hm hQ hf).2.div_const 2
  have hb := centeredLimit_bounded_mul_zero hθ (centeredLimit_sqrt_scale_rate
    (hQ.mono fun _ h => hm.trans_le h) (hf.eventually (eventually_gt_atTop 0)) hscale)
  simp only [zero_div] at ha
  have ha1 : ∀ᶠ n in atTop, |(Real.sqrt (Q n*f₀ n))⁻¹ / 2| ≤ 1 := by
    have ht := ha.abs
    simp only [abs_zero] at ht
    exact ((tendsto_order.mp ht).2 1 zero_lt_one).mono (fun _ hi => hi.le)
  have hb1 : ∀ᶠ n in atTop, |θ n*(Q n / Real.sqrt (Q n*f₀ n))| ≤ 1 := by
    have ht := hb.abs
    simp only [abs_zero] at ht
    exact ((tendsto_order.mp ht).2 1 zero_lt_one).mono (fun _ hi => hi.le)
  refine ⟨C r+D r, ?_⟩
  have hh := centeredLimit_linear_forcing_jet_bound hW hKW
    (fun n => chartGramOnE (I := I) (g n) p i j)
    (fun n => chartRicciTensor (I := I) (g n) p i j) hcG hcR
    (fun n => (Real.sqrt (Q n*f₀ n))⁻¹ / 2)
    (fun n => θ n*(Q n / Real.sqrt (Q n*f₀ n))) r (hC r) (hD r) ha1 hb1
  filter_upwards [hh] with n hn
  intro z hz
  have he : (fun y => (chartGramOnE (I := I) (g n) p i j y / 2 -
      Q n * θ n * chartRicciTensor (I := I) (g n) p i j y) / Real.sqrt (Q n*f₀ n)) =
      (fun y => (Real.sqrt (Q n*f₀ n))⁻¹ / 2 * chartGramOnE (I := I) (g n) p i j y -
        θ n*(Q n / Real.sqrt (Q n*f₀ n)) * chartRicciTensor (I := I) (g n) p i j y) := by
    funext y
    ring
  rw [he]
  exact hn z hz

omit [FiniteDimensional ℝ E] in
/-- Finite coefficient families have actual array jet bounds, so component
bounds feed the normed first-order system without an additional analytic input. -/
theorem centeredLimit_pi_jet_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {W : Set E} (hW : IsOpen W)
    (f : ι → ℕ → E → V) (hf : ∀ i n, ContDiffOn ℝ ∞ (f i n) W)
    (hbdd : ∀ i r, ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ r (f i n) z‖ ≤ C)
    (r : ℕ) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (fun y i => f i n y) z‖ ≤ C := by
  classical
  choose C hC using fun i => hbdd i r K hK hKW
  let B : ℝ := ∑ i, max 0 (C i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨B, hB, ?_⟩
  have he : ∀ᶠ n in atTop, ∀ i, ∀ z ∈ K, ‖iteratedFDeriv ℝ r (f i n) z‖ ≤ C i :=
    eventually_all.mpr hC
  filter_upwards [he] with n hn
  intro z hz
  have hcd (i : ι) : ContDiffAt ℝ r (f i n) z :=
    ((hf i n).contDiffAt (hW.mem_nhds (hKW hz))).of_le (by simp)
  rw [iteratedFDeriv_pi hcd le_rfl, ContinuousMultilinearMap.opNorm_pi]
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun i => (hn i z hz).trans
    ((le_max_right 0 (C i)).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (C j)) (Finset.mem_univ i)))

omit [FiniteDimensional ℝ E] in
/-- A finite jet prefix has one eventual bound, as required by the bootstrap. -/
theorem centeredLimit_prefix_jet_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℕ → E → V)
    {W : Set E}
    (hbdd : ∀ j, ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (f n) z‖ ≤ C)
    (r : ℕ) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j ≤ r, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (f n) z‖ ≤ C := by
  classical
  choose C hC using fun j : Fin (r+1) => hbdd j K hK hKW
  let B : ℝ := ∑ j, max 0 (C j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨B, hB, ?_⟩
  have he : ∀ᶠ n in atTop, ∀ j : Fin (r+1), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (f n) z‖ ≤ C j := eventually_all.mpr hC
  filter_upwards [he] with n hn
  intro j hj z hz
  let k : Fin (r+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hn k z hz).trans ((le_max_right 0 (C k)).trans
    (Finset.single_le_sum (fun i _ => le_max_left 0 (C i)) (Finset.mem_univ k)))

end RicciFlow.VolumeDichotomy
