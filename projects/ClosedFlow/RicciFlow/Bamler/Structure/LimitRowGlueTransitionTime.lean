/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCoreLocal
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyFloorsProof

/-! # Interior chart times, uniformly on compacta of an atlas member

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps: the parametrised centre of mass is taken slice by
slice with the time `t` as a parameter, on a product chart region `(t - δ, t + δ) × U`.

`limitRowGlueInteriorTime` proves `LimitRowGlueInteriorTimeStatement E`: for a member `W_α` of a
local atlas (`LimitRowGlueLocalAtlas`), a regular chart `c`, a chart `c'` of its carrier and a
compact set `Q` of chart coordinates over `W_α` (`Q ⊆ lrstChartRegion₀ c c' W_α`), there is one
`δ > 0` such that, for every `(σ, z) ∈ Q` and every `σ' ∈ [σ - δ, σ + δ]`,

* `(σ', z)` is again in the chart region over `W_α` (so `σ'` is an interior chart time and the
  chart point lies in `W_α`), and
* for large `k` the row time `T_k + σ'` lies in the regular slab `(T_k - tol_k⁻¹, T_k)` of the
  row `Z (φ (κ k))`, on which the row is a smooth Ricci flow.

*Proof.* The chart region over the open `W_α` is open (`isOpen_lrstChartRegion₀`), so a
thickening of `Q` lies in it, and the time window of `(σ, z)` is in that thickening. A chart
point in `W_α ⊆ ℛ*` has time in `(a, 0)`, and `κ k ≥ M` for large `k` gives
`shiftStart_k < a` from the tail hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a strictly increasing `κ`, the row `Z (φ (κ k))` satisfies the tail hypothesis
`shiftStart < a` for large `k`. -/
theorem lrgt_eventually_shiftStart_lt [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    ∀ᶠ k in atTop, (Z (φ (κ k))).shiftStart < a := by
  filter_upwards [hκ.tendsto_atTop.eventually_ge_atTop M] with k hk
  have h := hlt (κ k - M)
  rwa [Nat.sub_add_cancel hk] at h

variable (E) in
/-- **Interior chart times, uniformly** (Lane B output (T), the time lemma). For a member `W_α`
of a local atlas and a compact set `Q` of chart coordinates over `W_α`, one `δ > 0` works for
all of `Q`: the time window `[σ - δ, σ + δ] × {z}` of every `(σ, z) ∈ Q` stays in the chart
region over `W_α`, and for large `k` the row times `T_k + σ'` of the window lie in the regular
slab of the row. This is the input "the window `(t - δ, t + δ)` lies in the chart and row times"
of the parametrised centre of mass. -/
def LimitRowGlueInteriorTimeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ α (c : R.flow.RegularChart)
          (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
          (Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))), IsCompact Q →
          Q ⊆ lrstChartRegion₀ c c' (A.dom α) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ q ∈ Q, ∀ σ ∈ Icc (q.1 - δ) (q.1 + δ),
          (σ, q.2) ∈ lrstChartRegion₀ c c' (A.dom α) ∧
          (Z (φ (κ k))).T + σ ∈
            Ioo (splittingStart (Z (φ (κ k))).T (Z (φ (κ k))).tolerance 1) (Z (φ (κ k))).T

/-- **`LimitRowGlueInteriorTimeStatement E`**, proved: thicken `Q` inside the open chart region,
and use `W_α ⊆ ℛ*` (times in `(a, 0)`) with the tail hypothesis. -/
theorem limitRowGlueInteriorTime : LimitRowGlueInteriorTimeStatement.{u} E := by
  intro _ Y Z _ φ R C hZ a M hlt _ hI hIn hcompat κ hκ A α c c' Q hQ hQU
  have hO : IsOpen (lrstChartRegion₀ c c' (A.dom α)) :=
    isOpen_lrstChartRegion₀ c c' (A.dom_open α)
  obtain ⟨ε, hε, hth⟩ := hQ.exists_thickening_subset_open hO hQU
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [lrgt_eventually_shiftStart_lt hlt hκ] with k hk q hq σ hσ
  have hdist : dist (σ, q.2) q < ε := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq]
    have h1 : |σ - q.1| ≤ ε / 2 := abs_sub_le_iff.2 ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    exact lt_of_le_of_lt (max_le h1 (by linarith)) (half_lt_self hε)
  have hmem : (σ, q.2) ∈ lrstChartRegion₀ c c' (A.dom α) :=
    hth (Metric.mem_thickening_iff.2 ⟨q, hq, hdist⟩)
  refine ⟨hmem, ?_⟩
  obtain ⟨h1, -, h3⟩ := hmem
  obtain ⟨hsw, -⟩ := A.dom_subset α (h3 (interior_subset h1))
  have hs : σ ∈ Ioo a 0 := by simpa only [RegularChart.toSpaceTime_time] using hsw
  rw [LimitRow.shiftStart_eq] at hk
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

end RicciFlow.Bamler.Structure
