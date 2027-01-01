/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedWindowChartNashFromLimitPotential
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelLowerOnChartChangingTrajectory
import RicciFlow.VolumeDichotomy.ClosedLimitMomentFromOrdinaryKernelAndEntropy

/-! # Uniform ordinary-kernel drift on bounded-potential surviving characteristics -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1200000 in
-- Compare the two kernels and the physical entropy using exactly the selected embeddings.
/-- One first-moment constant works for all surviving trajectories of bounded distinguished
potential on a closed band away from zero. The exceptional time set also precedes the
chart and pole choices. Both the Gaussian lower bound and the closed entropy floor are proved. -/
theorem uniform_drift_on_surviving_physical_trajectories
    (dim : 2 ≤ Module.finrank ℝ E) {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) (A B M : ℝ) {δ : ℝ} (dp : 0 < δ)
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) :
    ∃ D : ℝ≥0, ∀ {a b : ℝ} (_ : b ≤ 0)
      (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
      (σ : ℕ → ℕ) (_ : StrictMono σ),
      let S (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
      let maps := (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)
      let n := (Module.finrank ℝ E : ℝ)
      let hI : (S none).times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
      let v := nonterminalDensity hI (S none).conjugate
      ∃ bad : Set ℝ, volume bad = 0 ∧ ∀ {ι : Type*} (K : ι → ConvergenceChart S maps ∅)
        (i j : ι), (∀ k, HeatKernelPairTendsto (K i) (K k)) →
        TimewiseTendsto (K i) → TimewiseTendsto (K j) →
        ∀ (x : (K i).lim.Carrier) (y : (K j).lim.Carrier) (s t : ℝ)
        (st : s < t) (ht : t ∈ interior (K i).lim.times) (hs : s ∈ interior (K j).lim.times),
        s ∉ bad → t ∉ bad → t ∈ Icc (-A) (-δ) → t - s ≤ B →
        ∀ c : ℝ → (S none).flow.regularPart,
        (c t).val = (K i).lim.toSpaceTime (x,⟨t,interior_subset ht⟩) →
        (c s).val = (K j).lim.toSpaceTime (y,⟨s,interior_subset hs⟩) →
        -Real.log (v (c t).val) - n / 2 * Real.log (4 * Real.pi * (0 - t)) ≤ M →
        (∀ q ∈ Icc s t, P.HasPhysicalCharacteristicAt htimes σ W c q) →
        (∀ q ∈ Icc s t, ∃ k, ∃ z : (K k).lim.Carrier, ∃ hq : q ∈ interior (K k).lim.times,
          (c q).val = (K k).lim.toSpaceTime (z,⟨q,interior_subset hq⟩)) →
        (∫⁻ z, edist ((K j).lim.slice ⟨s,interior_subset hs⟩ y) z
          ∂(S none).flow.kernel _ _ st.le ((K i).lim.slice ⟨t,interior_subset ht⟩ x)) ≤
            (D * NNReal.sqrt (Real.toNNReal (t - s)) : ℝ≥0∞) := by
  let n := (Module.finrank ℝ E : ℝ)
  let Z := coarsePairGaussianCoefficient (Module.finrank ℝ E) (n / 2)
  let C := max 0 (M - W) / δ * B / 3
  obtain ⟨Y,_,entropy⟩ := P.uniform_window_chart_nash_of_distinguished_potential dim A B M
  let d := Real.sqrt (64 * max 0 (Real.log Z + (C + 1) + Y + n / 2 + n * Real.log (4 * Real.pi)))
  refine ⟨⟨d,Real.sqrt_nonneg _⟩,?_⟩
  intro a b hb htimes σ hσ S maps n' hI v
  obtain ⟨bad,null,mom⟩ := P.limit_moment_on_good_time_pairs_of_ordinary_kernel_lower
    dim complete sep hb htimes σ hσ
  refine ⟨bad,null,?_⟩
  intro ι K i j pairs first second x y s t st ht hs sg tg band gap c pole early cap path cover
  have dur : 0 < t - s := sub_pos.mpr st
  have pos : 0 < 0 - t := by linarith only [band.2,dp]
  have time : t ∈ Ico (0 - A) 0 := ⟨by simpa only [zero_sub] using band.1,by linarith only [pos]⟩
  let f := -Real.log (v (c t).val) - n / 2 * Real.log (4 * Real.pi * (0 - t)) - W
  have cost : f / (0 - t) * (t - s) / 3 ≤ C := by
    have firstBound : f ≤ max 0 (M - W) :=
      (sub_le_sub_right cap W).trans (le_max_right _ _)
    have quotient : f / (0 - t) ≤ max 0 (M - W) / δ :=
      (div_le_div_of_nonneg_right firstBound pos.le).trans
        (div_le_div_of_nonneg_left (le_max_left _ _) dp (by linarith only [band.2]))
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right quotient dur.le).trans
      (mul_le_mul_of_nonneg_left gap (div_nonneg (le_max_left _ _) dp.le))) zero_le_three
  have raw := P.ordinary_kernel_lower_on_chart_changing_characteristic conc hε good hb htimes
    σ hσ W anchor K i pairs x ht dur c pole (by simpa only [sub_sub_cancel] using path)
    (by simpa only [sub_sub_cancel] using cover)
  rw [sub_sub_cancel] at raw
  change Real.exp (-(f / (0 - t) * (t - s) / 3) - n / 2 * Real.log (4 * Real.pi * (t - s))) ≤
    (S none).flow.regularPartHeatKernel (c t).val (c s).val at raw
  have lower := (Real.exp_le_exp.mpr (sub_le_sub_right (neg_le_neg cost)
    (n / 2 * Real.log (4 * Real.pi * (t - s))))).trans
    raw
  rw [pole,early] at lower
  have limitCap : -Real.log (pullFun (K i).lim id v (t,x)) -
      n / 2 * Real.log (4 * Real.pi * (0 - t)) ≤ M := by
    simpa only [pole,SmoothConvergence.pullFun,dite_eq_left (interior_subset ht),id_eq] using cap
  have row := entropy hb htimes σ hσ (K i) x t ht time limitCap
  have bound := mom (K i) (K j) first second (pairs j) x y st (interior_subset ht) hs sg tg C Y
    lower (by
      filter_upwards [row] with k cost hk
      simpa only [sub_sub_cancel] using cost hk (t - s) ⟨dur,gap⟩)
  have scale : (NNReal.sqrt (Real.toNNReal (t - s)) : ℝ≥0∞) =
      ENNReal.ofReal (Real.sqrt (t - s)) := by
    rw [← ENNReal.ofReal_coe_nnreal,Real.coe_sqrt,Real.coe_toNNReal _ dur.le]
  let D : ℝ≥0 := ⟨d,Real.sqrt_nonneg _⟩
  have coeff : (D : ℝ≥0∞) = ENNReal.ofReal d := ENNReal.ofReal_coe_nnreal.symm
  apply bound.trans_eq
  change ENNReal.ofReal (d * Real.sqrt (t - s)) =
    (D : ℝ≥0∞) * (NNReal.sqrt (Real.toNNReal (t - s)) : ℝ≥0∞)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),scale,coeff]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
