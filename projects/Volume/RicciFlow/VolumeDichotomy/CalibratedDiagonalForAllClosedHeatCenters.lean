/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianFromPrescribedHeatBalls
import RicciFlow.VolumeDichotomy.ClosedTangentSourceRowsOnPrescribedComparisons

/-! # One entropy-calibrated diagonal gives all closed heat-center tests -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- At one stage the lower Ricci error and the largest tested radius are quantitative.
The heat threshold and the volume constant apply to every qualifying closed center. -/
def ClosedHeatCenterBoundsAtScale (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (μ : Measure N)
    (β ε κ cap : ℝ) : Prop :=
  ∀ z, β ≤ μ.real (riemannianClosedBallOf g z 3) →
    (∀ w : TangentSpace 𝓘(ℝ, E) z, -ε * g.inner z w w ≤ ricciTensor g z w w) ∧
      ∀ r > (0 : ℝ), r ≤ cap →
        κ * r^4 ≤ (riemannianVolumeMeasure 𝓘(ℝ, E) N g).real (riemannianBallOf g z r)

/-- For each mass threshold it suffices that, at sufficiently large scales, all
sufficiently late inner rows satisfy both estimates. The outer tangent and its
comparison remain the ones given at the start. -/
theorem ClosedTangentSourceLimit.exists_calibrated_rows_with_all_closed_heat_center_tests
    {L : ℝ} {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    (T : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (index : ℕ → ℕ → ℕ) (strict : ∀ k, StrictMono (index k))
    (s : ℝ) (ε cap anchor : ℕ → ℝ) (W : ℝ) (pos : ∀ k, 0 < ε k)
    (zero : Tendsto ε atTop (𝓝 0)) (growth : Tendsto cap atTop atTop)
    (limit : Tendsto anchor atTop (𝓝 W))
    (similar : ∀ k, ∀ᶠ i in atTop, (P k).rowAlmostSelfsimilar i 0 ((P k).pole i) (ε k) 1)
    (nash : ∀ k, Tendsto (P k).unitNashAnchor atTop (𝓝 (anchor k)))
    (rows : ∀ m : ℕ, ∃ κ > (0 : ℝ), ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      ClosedHeatCenterBoundsAtScale ((P k).metric i s) ((P k).sliceKernel s i)
        (1/((m:ℝ)+1)) (ε k) κ (cap k)) :
    ∃ D : ClosedTangentSourceRows F P,
      let Y := T.withRows D
      Y.limit = T.limit ∧ Y.comparison = T.comparison ∧ Y.seq = T.seq ∧
        StrictMono (fun n => index (T.seq n) (D.inner (T.seq n))) ∧
        (∀ n, Y.presentation.rowAlmostSelfsimilar n 0 (Y.presentation.pole n) (ε (T.seq n)) 1) ∧
        Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
        ClosedHeatCenterRicciAndVolume (fun i => Y.presentation.metric i s)
          (Y.presentation.sliceKernel s) := by
  classical
  choose κ positive both using rows
  let threshold (m : ℕ) := (1 : ℝ) / ((m:ℝ)+1)
  let test m k i := ClosedHeatCenterBoundsAtScale ((P k).metric i s) ((P k).sliceKernel s i)
    (threshold m) (ε k) (κ m) (cap k)
  choose start after using fun m => eventually_atTop.mp (both m)
  obtain ⟨D,eq,cmp,seq,indices,ss,entropy,good⟩ :=
    T.exists_calibrated_rows_with_prescribed_tests P index strict ε anchor W pos zero limit
      similar nash (fun m k i => start m ≤ k → test m k i) (by
        intro k m _
        by_cases hm : start m ≤ k
        · exact (after m k hm).mono fun i hi _ => hi
        · exact Eventually.of_forall fun _ h => (hm h).elim)
  let Y := T.withRows D
  refine ⟨D,eq,cmp,seq,indices,ss,entropy,?_⟩
  have eventual m : ∀ᶠ n in atTop, ClosedHeatCenterBoundsAtScale
      (Y.presentation.metric n s) (Y.presentation.sliceKernel s n)
      (threshold m) (ε (T.seq n)) (κ m) (cap (T.seq n)) := by
    filter_upwards [T.strict.tendsto_atTop.eventually_ge_atTop m,
      T.strict.tendsto_atTop.eventually_ge_atTop (start m)] with n hm hk
    exact good n m hm hk
  have tiny (β : ℝ) (hβ : 0 < β) : ∃ m, threshold m ≤ β := by
    obtain ⟨m,hm⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hβ)).exists
    exact ⟨m,hm.le⟩
  constructor
  · intro β hβ η hη
    obtain ⟨m,hm⟩ := tiny β hβ
    filter_upwards [eventual m,(zero.comp T.strict.tendsto_atTop).eventually (gt_mem_nhds hη)]
      with n h e
    intro z mass w
    have low := (h z (hm.trans mass)).1 w
    exact (mul_le_mul_of_nonneg_right (neg_le_neg e.le)
      (metric_inner_self_nonneg (Y.presentation.metric n s) z w)).trans low
  · intro β hβ
    obtain ⟨m,hm⟩ := tiny β hβ
    refine ⟨κ m,positive m,?_⟩
    intro r hr
    filter_upwards [eventual m,(growth.comp T.strict.tendsto_atTop).eventually_ge_atTop r]
      with n h small
    exact fun z mass => (h z (hm.trans mass)).2 r hr small

end RicciFlow.VolumeDichotomy
