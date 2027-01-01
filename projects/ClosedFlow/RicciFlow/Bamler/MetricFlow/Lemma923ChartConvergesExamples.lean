/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartConvergesForward
import RicciFlow.Bamler.MetricFlow.Lemma923ChartConvergesBackward
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples

/-!
# Non-vacuity of Theorem 9.21(c) for the chart `φ_∞` of Lemma 9.23

Examples for `Lemma923ChartConvergesForward` and `Lemma923ChartConvergesBackward` (Bamler,
*Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of Lemma 9.23,
Theorem 9.21(c), l.5975–6011), with the conclusions used, on the `0`-dimensional realization
`pointRealization` of `Lemma923MapRealizationExamples` and its limit maps
(`pointRealization_exists_limitMap`, `Lemma923MapSliceExamples`).

- `pointRealization_pointConvergesWithin_iff`: an extension of the limit maps exists, and for it
  both directions of Theorem 9.21(c) hold along every further subsequence: convergence within the
  correspondence to `φ_∞(p, w)` is equivalent to eventual chart preimages converging to `(p, w)`.
- `pointRealization_pointConvergesWithin_toSpaceTime`: the stage chart points at fixed chart
  coordinates `(p, w)` converge within the correspondence to `φ_∞(p, w)` (direction ⇐).
- `pointRealization_exists_tendsto_basePoint`: the base points `x_i` of the realization, which
  converge to `x_∞ = φ_∞(x', t(x_∞))` within the correspondence, have chart preimages converging to
  the centre `(x', t(x_∞))` (direction ⇒).

In dimension `0` all distances vanish, so these examples show that the hypotheses of the results
are jointly satisfiable; they do not exercise the chart geometry.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- **Theorem 9.21(c) for `pointRealization`**: there are limit maps and an extension of them to
the whole window, for which, along `idx ∘ d ∘ κ` for every strictly increasing `κ`, a sequence of
points converges within the reindexed correspondence to `φ_∞(p, w)` if and only if it is
eventually the sequence of stage chart points of chart preimages converging to `(p, w)`. -/
theorem pointRealization_pointConvergesWithin_iff :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (p : pointRealization.space)
        (w : Ioo pointRealization.lo pointRealization.hi) (x : ℕ → pointPair.flow.SpaceTime),
        (pointCorrespondence.reindex
            (Option.map (pointRealization.idx ∘ Φ.d ∘ κ))).PointConvergesWithin
          (fun o => (extend (P := fun _ : Option ℕ => pointPair) (X.toSpaceTime (p, w)) x o).time)
          (fun o => (extend (P := fun _ : Option ℕ => pointPair) (X.toSpaceTime (p, w)) x
            o).point) univ ↔
        ∃ q : ℕ → pointRealization.space × ℝ,
          (∀ᶠ k in atTop, ∃ h : (q k).2 ∈ (pointRealization.chart (Φ.d (κ k))).times,
            (q k).2 ∈ Ioo pointRealization.lo pointRealization.hi ∧
            (pointRealization.chart (Φ.d (κ k))).toSpaceTime
              (pointRealization.toCarrier (Φ.d (κ k)) (q k).1, ⟨(q k).2, h⟩) = x k) ∧
          Tendsto q atTop (𝓝 (p, (w : ℝ))) := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨Φ, Cs, X, fun κ hκ p w x => ⟨X.exists_tendsto_of_pointConvergesWithin hκ p w x,
    fun ⟨q, hq, hlim⟩ => X.pointConvergesWithin_of_tendsto hκ p w x q hq hlim⟩⟩

/-- **The stage chart points at fixed chart coordinates converge to `φ_∞`** (Theorem 9.21(c), ⇐,
for `pointRealization`): along `idx ∘ d ∘ κ`, the points `ψ_k(p, w)` converge within the reindexed
correspondence to `φ_∞(p, w)`. -/
theorem pointRealization_pointConvergesWithin_toSpaceTime :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (p : pointRealization.space)
        (w : Ioo pointRealization.lo pointRealization.hi),
        (pointCorrespondence.reindex
            (Option.map (pointRealization.idx ∘ Φ.d ∘ κ))).PointConvergesWithin
          (fun o => (extend (P := fun _ : Option ℕ => pointPair) (X.toSpaceTime (p, w))
            (fun k => (pointRealization.chart (Φ.d (κ k))).toSpaceTime
              (pointRealization.toCarrier (Φ.d (κ k)) p,
                ⟨w, (pointRealization.window_openTimes _ (Ioo_subset_Icc_self w.2)).1⟩)) o).time)
          (fun o => (extend (P := fun _ : Option ℕ => pointPair) (X.toSpaceTime (p, w))
            (fun k => (pointRealization.chart (Φ.d (κ k))).toSpaceTime
              (pointRealization.toCarrier (Φ.d (κ k)) p,
                ⟨w, (pointRealization.window_openTimes _ (Ioo_subset_Icc_self w.2)).1⟩)) o).point)
          univ := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨Φ, Cs, X, fun κ hκ p w => X.pointConvergesWithin_of_tendsto hκ p w _ (fun _ => (p, w))
    (Eventually.of_forall fun _ => ⟨_, w.2, rfl⟩) tendsto_const_nhds⟩

/-- **The base points have chart preimages converging to the centre** (Theorem 9.21(c), ⇒, for
`pointRealization`): the base points `x_i`, which converge within the correspondence to
`x_∞ = φ_∞(x', t(x_∞))` (`basePoint_converges`, `KernelExtension.toSpaceTime_center`), are
eventually stage chart points of chart preimages converging to `(x', t(x_∞))`, along the
diagonal subsequence `idx ∘ d`. -/
theorem pointRealization_exists_tendsto_basePoint :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ _ : KernelExtension Φ Cs,
      ∃ q : ℕ → pointRealization.space × ℝ,
        (∀ᶠ k in atTop, ∃ h : (q k).2 ∈ (pointRealization.chart (Φ.d k)).times,
          (q k).2 ∈ Ioo pointRealization.lo pointRealization.hi ∧
          (pointRealization.chart (Φ.d k)).toSpaceTime
            (pointRealization.toCarrier (Φ.d k) (q k).1, ⟨(q k).2, h⟩) = basePoint) ∧
        Tendsto q atTop (𝓝 (⟨⟨pointLimit.center, pointLimit.center_mem⟩,
          pointRealization.center_mem_space⟩, (basePoint.time : ℝ))) := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have hm : StrictMono (pointRealization.idx ∘ Φ.d ∘ id) :=
    pointRealization.strictMono_idx.comp (Φ.strictMono_d.comp strictMono_id)
  have key : ∀ F₁ F₂ : ∀ _ : Option ℕ, pointPair.flow.SpaceTime, F₁ = F₂ →
      (pointCorrespondence.reindex
          (Option.map (pointRealization.idx ∘ Φ.d ∘ id))).PointConvergesWithin
        (fun o => (F₂ o).time) (fun o => (F₂ o).point) univ →
      (pointCorrespondence.reindex
          (Option.map (pointRealization.idx ∘ Φ.d ∘ id))).PointConvergesWithin
        (fun o => (F₁ o).time) (fun o => (F₁ o).point) univ := by
    rintro F₁ F₂ rfl h
    exact h
  have hF : (fun o => extend (P := fun _ : Option ℕ => pointPair)
      (X.toSpaceTime (⟨⟨pointLimit.center, pointLimit.center_mem⟩,
        pointRealization.center_mem_space⟩, ⟨(basePoint.time : ℝ), pointRealization.time_mem⟩))
      (fun _ => basePoint) o) =
      fun o => extend (P := fun _ : Option ℕ => pointPair) basePoint (fun _ => basePoint)
        (o.map (pointRealization.idx ∘ Φ.d ∘ id)) := by
    funext o
    cases o
    · exact X.toSpaceTime_center
    · rfl
  obtain ⟨q, hq, hlim⟩ := X.exists_tendsto_of_pointConvergesWithin strictMono_id _
    ⟨(basePoint.time : ℝ), pointRealization.time_mem⟩ (fun _ => basePoint)
    (key _ _ hF (basePoint_converges.comp_strictMono hm))
  exact ⟨Φ, Cs, X, q, hq, hlim⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
