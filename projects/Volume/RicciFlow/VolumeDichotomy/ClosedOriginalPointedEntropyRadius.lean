/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Regularity.EntropyRegularityScaling
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSourceIsometry
import RicciFlow.VolumeDichotomy.ClosedSliceNashWindow

/-! # Positive physical radius from a pointed Nash limit at moving closed poles

The original closed time domain stays fixed in the curvature-radius
conclusion. The earlier observation time stays fixed as the physical pole
times move. Bamler I, Theorem 10.2, supplies one threshold for all rows.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A fixed small entropy deficit at a positive lag gives a uniform lower
bound for the original radius of every sufficiently late approximating pole.
The threshold precedes the presentation, the pole, and the earlier time. -/
theorem exists_original_radius_floor_of_pointed_nash_limit
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ (T : ℕ → ℝ) (x : ℕ → N) {t s B : ℝ},
      Tendsto T atTop (𝓝 t) → s < t → (∀ᶠ i in atTop, T i ≤ h) → -ε / 2 ≤ B →
      Tendsto (fun i => pointedNashEntropy (P.metric (σ i))
        (heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
          (P.ricciFlow (σ i)).locallySmooth) s (T i) (x i)) atTop (𝓝 B) →
      ∀ᶠ i in atTop, ENNReal.ofReal (ε * (Real.sqrt (t-s) / 2)) ≤
        curvatureRadius (toSolutionOn (P.metric (σ i)) (closedPoleSlab (P.depth (σ i)) h hh))
          (x i) (T i) := by
  obtain ⟨ε, hε, reg⟩ :=
    RicciFlow.Bamler.Regularity.exists_entropy_regularity_scale.{u, v, v} (I := 𝓘(ℝ, E))
  refine ⟨ε, hε, ?_⟩
  intro h L hh Q P σ hσ T x t s B hT hst top small lim
  let r := Real.sqrt (t-s)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hst)
  have sqrtLim : Tendsto (fun i => Real.sqrt (T i-s)) atTop (𝓝 r) :=
    (Real.continuous_sqrt.tendsto (t-s)).comp (hT.sub_const s)
  have slack : -ε < B := by linarith
  have depth := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (P.depth_tendsto.comp hσ)).eventually (eventually_ge_atTop (-s))
  filter_upwards [top, hT.eventually (Ioi_mem_nhds hst), depth,
    sqrtLim.eventually (Ioi_mem_nhds (half_lt_self hr)), lim.eventually (Ioi_mem_nhds slack)]
    with i upper after deep large near
  let j := σ i
  let D := closedPoleSlab (P.depth j) h hh
  let g := P.metric j
  let S := toSolutionOn g D
  have start : -((P.depth j : ℝ)+1) ≤ s := by change -s ≤ (P.depth j : ℝ) at deep; linarith
  have ends : -((P.depth j : ℝ)+1) < h := by linarith [Nat.cast_nonneg (α := ℝ) (P.depth j)]
  let F : PointedFlowData (I := 𝓘(ℝ, E)) D := {
    M := N
    basepoint := x i
    S := S
    isSolution := (P.ricciFlow j).isSolutionOn_closed ends Subset.rfl }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace N)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace N)
  have hreg : interior D.carrier ⊆ D.regular := by
    change interior (Icc _ h) ⊆ Ioo _ h
    rw [interior_Icc]
  let K := heatKernelOverOfLocallySmooth g ordConnected_Icc (P.ricciFlow j).locallySmooth
  have sq := Real.sq_sqrt (sub_nonneg.mpr after.le)
  have time : T i - Real.sqrt (T i - s) ^ 2 = s := by rw [sq]; ring
  have buffer : Icc (T i - Real.sqrt (T i - s) ^ 2) (T i) ⊆ D.carrier := by
    rw [time]
    exact Icc_subset_Icc start upper
  have floor := reg D F ordConnected_Icc hreg
    (closed_original_native_ricciFlow hh (P.depth j) g (P.ricciFlow j)) K
    (closed_original_kernel_on_subset hh (P.depth j) g (P.ricciFlow j) Subset.rfl) (T i)
    (Real.sqrt (T i-s)) (Real.sqrt_pos.mpr (sub_pos.mpr after)) buffer (x i)
    (by rw [time]; exact near.le)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left large.le hε.le)).trans floor

end RicciFlow.VolumeDichotomy
