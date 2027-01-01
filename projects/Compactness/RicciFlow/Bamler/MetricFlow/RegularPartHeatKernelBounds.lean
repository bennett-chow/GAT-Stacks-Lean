/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Geometry.Operator.ConjugateHeatChartBridge
import RicciFlow.Geometry.Operator.AdjointChartScalarBound
import RicciFlow.Geometry.Operator.AdjointChartJetBound

/-!
# Local uniform bounds for the heat kernel on the regular part

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Theorem 9.12(f): "by standard local derivative estimates, the functions `K(x_i;·)` are locally
uniformly bounded in any `C^m`-norm on `R` (see also Lemma 9.15)" and "By Lemma 9.15 applied to
the conjugate heat kernels `(ν_{x;t})` near `y` we have `K(·;y) ≤ C(y, t*)` on `X_{≥t*}`".

## Setting and encoding

`𝒳` is a metric flow over a left-open interval `I` (`hI`, `hIl`), `φ` a regular chart of positive
dimension (`hn`), `p₀ ∈ M'` and `c` the Euclidean chart of `M'` at `p₀`, with a closed coordinate
ball `B̄(x₀, R)`, `0 < R ≤ 1`, inside the chart target. A window of times `τ₀ < τ₁ < τ₂` with
`τ₀, τ₂ ∈ openTimes φ` (so the whole window `[τ₀, τ₂]` consists of admissible times) is fixed.

The heat kernel is read in **reflected Euclidean coordinates**
`(t, y) ↦ K(x; φ(c⁻¹(y), -t))` (`RegularChart.reflectedKernelChart`), the coordinates of the chart
estimates for the conjugate heat equation (`exists_uniform_adjoint_chart_scalar_bound`,
`exists_uniform_adjoint_chart_mixed_jet_bound`): the window `[τ₀, τ₂]` becomes `[-τ₂, -τ₀]`, and
the bounds hold on `[-τ₁, -τ₀] × B̄(x₀, r)`, the part of the window away from its terminal time
`τ₂`, for `r < R`.

## Main results

- `RegularChart.lintegral_chartValue_regularPartHeatKernel_le_one`: the slice mass of `K(x;·)` in
  any admissible chart is at most `1` (it is `ν_{x;s}(φ_s(M'))`).
- `exists_uniform_bound_regularPartHeatKernel`: **one bound `B` for `|K(x;·)|` on the cylinder for
  all `x` with `𝔱(x) > τ₂`** (the step `K(·;y) ≤ C(y, t*)` on `X_{≥t*}`, l.5122).
- `exists_uniform_jet_bound_regularPartHeatKernel`: for all orders `k` (time) and `m` (space),
  **one bound for the mixed jet `D_y^m ∂_t^k K(x;·)` on the cylinder for all such `x`**
  (the `C^m` step, l.5108).

Both bounds use no `H`-concentration, no compactness or completeness of `M'`, and no smooth
structure on `R`.
-/

open Set Filter MeasureTheory Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

namespace RegularChart

/-- The Euclidean coordinate space `ℝ^{dim φ}` of the charts of the chart manifold `M'`, in the
normalization `EuclideanSpace ℝ (Fin (finrank ℝ E))` used by the chart estimates. -/
abbrev Coord (φ : F.RegularChart) : Type :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))))

variable (φ : F.RegularChart)

/-- **The reflected Euclidean chart representation of `K(x;·)`**:
`(t, y) ↦ K(x; φ(c⁻¹(y), -t))`, with `c` the Euclidean chart of `M'` at `p₀`. -/
def reflectedKernelChart (p₀ : φ.Carrier) (x : F.SpaceTime) : ℝ → φ.Coord → ℝ :=
  reflectedChart (I := 𝓡 φ.dim) p₀ (φ.chartValue (F.regularPartHeatKernel x))

/-- Unfolding the reflected chart representation of `K(x;·)`. -/
theorem reflectedKernelChart_apply (p₀ : φ.Carrier) (x : F.SpaceTime) (t : ℝ) (y : φ.Coord) :
    φ.reflectedKernelChart p₀ x t y = φ.chartValue (F.regularPartHeatKernel x) (-t)
      ((extChartAt (𝓡 φ.dim) p₀).symm
        ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm y)) :=
  rfl

/-- **The slice mass of `K(x;·)` in an admissible chart is at most `1`**: it is the
`ν_{x;s}`-measure of the slice image `φ_s(M')`. -/
theorem lintegral_chartValue_regularPartHeatKernel_le_one (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.openTimes)
    (hsx : s < x.time) :
    ∫⁻ q, ENNReal.ofReal (φ.chartValue (F.regularPartHeatKernel x) s q)
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) ≤ 1 := by
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs.1)
  have hdens := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ x hs hsx
  have hval : ∀ q, φ.chartValue (F.regularPartHeatKernel x) s q =
      F.regularPartHeatKernel x (φ.toSpaceTime (q, ⟨s, hs.1⟩)) :=
    fun q => φ.chartValue_of_mem _ hs.1 q
  simp only [hval]
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens,
    (φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs.1⟩ hacc).comap_apply]
  exact prob_le_one

end RegularChart

/-- A window `[τ₀, τ₂]` of admissible times before `𝔱(x)` lies strictly inside an admissible
window `[c', d']` before `𝔱(x)`. -/
theorem exists_openTimes_window (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (x : F.SpaceTime) {τ₀ τ₂ : ℝ} (h₀ : τ₀ ∈ φ.openTimes)
    (h₂ : τ₂ ∈ φ.openTimes) (h02 : τ₀ ≤ τ₂) (h2x : τ₂ < x.time) :
    ∃ c' d', c' ∈ φ.openTimes ∧ d' ∈ φ.openTimes ∧ d' < x.time ∧ c' < τ₀ ∧ τ₂ < d' := by
  have hO := isOpen_openTimes_inter_Iio hI hIl φ x.time x.time.2
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.1 hO τ₀ ⟨h₀, h02.trans_lt h2x⟩
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hO τ₂ ⟨h₂, h2x⟩
  have hc : τ₀ - ε₀ / 2 ∈ {s | s ∈ φ.openTimes ∧ s < x.time} := hb₀ (by
    rw [Metric.mem_ball, Real.dist_eq, show τ₀ - ε₀ / 2 - τ₀ = -(ε₀ / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith)
  have hd : τ₂ + ε₂ / 2 ∈ {s | s ∈ φ.openTimes ∧ s < x.time} := hb₂ (by
    rw [Metric.mem_ball, Real.dist_eq, show τ₂ + ε₂ / 2 - τ₂ = ε₂ / 2 by ring,
      abs_of_pos (by linarith)]
    linarith)
  exact ⟨_, _, hc.1, hd.1, hd.2, by linarith, by linarith⟩

/-- An admissible time has an earlier time of the chart interval, when `I` is a left-open
interval. -/
theorem exists_lt_mem_times_of_mem_openTimes (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) {τ : ℝ} (hτ : τ ∈ φ.openTimes) :
    ∃ a ∈ φ.times, a < τ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hτ.2
  obtain ⟨s, hs, hsl, hsr⟩ :=
    isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hτ.1) ε hε
  refine ⟨s, hball ⟨?_, hs⟩, hsr⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The data of the chart estimates for the reflected chart representation of `K(x;·)`, for one
point `x` with `𝔱(x) > τ₂`: smoothness on the reflected window, the reflected chart equation,
nonnegativity and slice mass at most `1`. -/
theorem reflectedKernelChart_estimateData (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (p₀ : φ.Carrier) (x₀ : φ.Coord)
    {R : ℝ}
    (hball : closedBall x₀ R ⊆ (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
      (extChartAt (𝓡 φ.dim) p₀).target)
    {a b τ₀ τ₂ : ℝ} (ha : a < τ₀) (hb : τ₂ < b) (h₀ : τ₀ ∈ φ.openTimes)
    (h₂ : τ₂ ∈ φ.openTimes) (h02 : τ₀ < τ₂) (x : F.SpaceTime) (hx : τ₂ < x.time) :
    ContDiffOn ℝ ∞ (Function.uncurry (φ.reflectedKernelChart p₀ x))
        (Icc (-τ₂) (-τ₀) ×ˢ ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
          (extChartAt (𝓡 φ.dim) p₀).target)) ∧
      (∀ t ∈ Icc (-τ₂) (-τ₀), ∀ y ∈ ball x₀ R,
        cylinderOperator (-τ₂) (-τ₀)
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ)
          (fun t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
            (fun s => φ.metric (-s)) p₀ i j (parabolicPoint t y)))
          (fun t y => ∑ i, parabolicChartDriftCoefficient (fun s => φ.metric (-s)) p₀ i
            (parabolicPoint t y) •
              EuclideanSpace.basisFun (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))))
                ℝ i)
          (φ.reflectedKernelChart p₀ x) t y =
          parabolicChartPotentialCoefficient (I := 𝓡 φ.dim)
            (fun s q => volumeRateWithin φ.metric a b (-s) q) p₀ (parabolicPoint t y) *
            φ.reflectedKernelChart p₀ x t y) ∧
      (∀ t ∈ Icc (-τ₂) (-τ₀), ∀ y, 0 ≤ φ.reflectedKernelChart p₀ x t y) ∧
      ∀ t ∈ Icc (-τ₂) (-τ₀), (∫⁻ y in ball x₀ R, ENNReal.ofReal
        (φ.reflectedKernelChart p₀ x t y * chartDensityOnE (φ.metric (-t)) p₀
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm y))) ≤ 1 := by
  obtain ⟨c', d', hc', hd', hd'x, hc'0, h2d'⟩ :=
    exists_openTimes_window hI hIl φ x h₀ h₂ h02.le hx
  have hv := isConjugateHeatOn_regularPartHeatKernel hI hIl φ x hc' hd' hd'x
    (hc'0.trans_le (h02.le.trans h2d'.le)).le
  have hmemO : ∀ t ∈ Icc (-τ₂) (-τ₀), -t ∈ φ.openTimes := fun t ht =>
    φ.ordConnected_openTimes.out h₀ h₂ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨contDiffOn_reflectedChart_of_isConjugateHeatOn hv hc'0 h2d' p₀,
    fun t ht y hy => cylinder_equation_reflectedChart_of_isConjugateHeatOn hv hc'0 h2d' ha hb
      h02 p₀ ht (hball (ball_subset_closedBall hy)), fun t ht y => ?_, fun t ht => ?_⟩
  · rw [φ.reflectedKernelChart_apply, φ.chartValue_of_mem _ (hmemO t ht).1]
    exact regularPartHeatKernel_nonneg hI hIl (φ.isRegularPoint _ (hmemO t ht).2)
      (by change -t < (x.time : ℝ); linarith [ht.1])
  · have htx : -t < (x.time : ℝ) := by linarith [ht.1]
    have hcont : Continuous (φ.chartValue (F.regularPartHeatKernel x) (-t)) :=
      (hv.sliceSmooth (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).continuous
    exact (lintegral_reflectedChart_mul_chartDensity_le φ.metric p₀ t hcont x₀ hball).trans
      (φ.lintegral_chartValue_regularPartHeatKernel_le_one hI hIl x (hmemO t ht) htx)

/-- If the chart interval has no time after the admissible time `τ₂`, then no point of `𝒳` lies
after `τ₂`. -/
theorem not_lt_time_of_forall_le (hI : I.OrdConnected) (φ : F.RegularChart) {τ₂ : ℝ}
    (h₂ : τ₂ ∈ φ.openTimes) (hb : ¬ ∃ b ∈ φ.times, τ₂ < b) (x : F.SpaceTime) :
    ¬ τ₂ < x.time := fun hx => by
  obtain ⟨-, -, r, hr, h2r, -⟩ :=
    φ.mem_kernelTimes_of_mem_nhdsWithin hI h₂.2 (φ.times_subset h₂.1) x.time.2 hx
  exact hb ⟨r, hr, h2r⟩

/-- **Journal Theorem 9.12(f), proof (l.5122): `K(·;y) ≤ C(y, t*)`**, chart-wise and uniform.
For a regular chart `φ` of positive dimension, a closed coordinate ball `B̄(x₀, R)`,
`0 < R ≤ 1`, in the Euclidean chart target at `p₀`, `r < R`, and admissible times `τ₀ < τ₁ < τ₂`
(`τ₀, τ₂ ∈ openTimes φ`), there is one bound `B` with `|K(x; φ(c⁻¹(y), τ))| ≤ B` for all
`τ ∈ [τ₀, τ₁]`, `y ∈ B̄(x₀, r)` and **all** `x ∈ 𝒳` with `𝔱(x) > τ₂` (stated in reflected time
`t = -τ`). -/
theorem exists_uniform_bound_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (hn : 0 < φ.dim) (p₀ : φ.Carrier)
    (x₀ : φ.Coord) {R r : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hrR : r < R)
    (hball : closedBall x₀ R ⊆ (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
      (extChartAt (𝓡 φ.dim) p₀).target)
    {τ₀ τ₁ τ₂ : ℝ} (h₀ : τ₀ ∈ φ.openTimes) (h₂ : τ₂ ∈ φ.openTimes) (h01 : τ₀ < τ₁)
    (h12 : τ₁ < τ₂) :
    ∃ B : ℝ≥0, ∀ x : F.SpaceTime, τ₂ < x.time → ∀ t ∈ Icc (-τ₁) (-τ₀),
      ∀ y ∈ closedBall x₀ r, |φ.reflectedKernelChart p₀ x t y| ≤ B := by
  by_cases hb : ∃ b ∈ φ.times, τ₂ < b
  swap
  · exact ⟨0, fun x hx => absurd hx (not_lt_time_of_forall_le hI φ h₂ hb x)⟩
  obtain ⟨b, hbφ, h2b⟩ := hb
  obtain ⟨a, haφ, ha0⟩ := exists_lt_mem_times_of_mem_openTimes hI hIl φ h₀
  have hab : a < b := by linarith
  have hn' : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) := by
    rw [finrank_euclideanSpace_fin]
    exact hn
  have hg : LocallySmoothOn φ.metric (Icc a b) :=
    φ.isRicciFlowOn.locallySmooth a haφ b hbφ hab.le
  have key := exists_uniform_adjoint_chart_scalar_bound φ.metric (c := -τ₂) (c₁ := -τ₁)
    (d := -τ₀) hn' hab hg (by linarith) (by linarith) hR hR1 (by linarith) (by linarith) hrR
    p₀ x₀ hball
  dsimp only at key
  obtain ⟨B, hB⟩ := key
  refine ⟨B, fun x hx t ht y hy => ?_⟩
  obtain ⟨hsm, heq, hnn, hmass⟩ := reflectedKernelChart_estimateData hI hIl φ p₀ x₀ hball ha0
    h2b h₀ h₂ (h01.trans h12) x hx
  exact hB (φ.reflectedKernelChart p₀ x) hsm heq (fun t ht y _ => hnn t ht y) hmass t ht y hy

/-- **Journal Theorem 9.12(f), proof (l.5108): local uniform `C^m` bounds for `K(x;·)`**,
chart-wise. Under the hypotheses of `exists_uniform_bound_regularPartHeatKernel`, for every time
order `k` and space order `m` there is one bound for the mixed jet `D_y^m ∂_t^k` of the reflected
chart representation of `K(x;·)` on `[-τ₁, -τ₀] × B̄(x₀, r)` (time derivatives within
`[-τ₁, -τ₀]`) for **all** `x ∈ 𝒳` with `𝔱(x) > τ₂`. -/
theorem exists_uniform_jet_bound_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (hn : 0 < φ.dim) (p₀ : φ.Carrier)
    (x₀ : φ.Coord) {R r : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hrR : r < R)
    (hball : closedBall x₀ R ⊆ (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
      (extChartAt (𝓡 φ.dim) p₀).target)
    {τ₀ τ₁ τ₂ : ℝ} (h₀ : τ₀ ∈ φ.openTimes) (h₂ : τ₂ ∈ φ.openTimes) (h01 : τ₀ < τ₁)
    (h12 : τ₁ < τ₂) (k m : ℕ) :
    ∃ B : ℝ≥0, ∀ x : F.SpaceTime, τ₂ < x.time → ∀ t ∈ Icc (-τ₁) (-τ₀),
      ∀ y ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ m (fun z => iteratedDerivWithin k
          (fun s => φ.reflectedKernelChart p₀ x s z) (Icc (-τ₁) (-τ₀)) t) y‖ ≤ B := by
  by_cases hb : ∃ b ∈ φ.times, τ₂ < b
  swap
  · exact ⟨0, fun x hx => absurd hx (not_lt_time_of_forall_le hI φ h₂ hb x)⟩
  obtain ⟨b, hbφ, h2b⟩ := hb
  obtain ⟨a, haφ, ha0⟩ := exists_lt_mem_times_of_mem_openTimes hI hIl φ h₀
  have hab : a < b := by linarith
  have hg : LocallySmoothOn φ.metric (Icc a b) :=
    φ.isRicciFlowOn.locallySmooth a haφ b hbφ hab.le
  -- a scalar bound on a larger cylinder
  set r' := (r + R) / 2 with hr'
  set τ₁' := (τ₁ + τ₂) / 2 with hτ₁'
  have hrr' : r < r' := by rw [hr']; linarith
  have hr'R : r' < R := by rw [hr']; linarith
  obtain ⟨M₀, hM₀⟩ := exists_uniform_bound_regularPartHeatKernel hI hIl φ hn p₀ x₀ hR hR1
    hr'R hball h₀ h₂ (show τ₀ < τ₁' by rw [hτ₁']; linarith)
    (show τ₁' < τ₂ by rw [hτ₁']; linarith)
  have hball' : closedBall x₀ r' ⊆ (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
      (extChartAt (𝓡 φ.dim) p₀).target :=
    (closedBall_subset_closedBall hr'R.le).trans hball
  have key := exists_uniform_adjoint_chart_mixed_jet_bound φ.metric (c := -τ₁') (c₁ := -τ₁)
    (d := -τ₀) hab hg (by linarith) (by rw [hτ₁']; linarith) (by rw [hτ₁']; linarith)
    (by linarith) hrr' M₀.coe_nonneg p₀ x₀ hball' k m
  dsimp only at key
  obtain ⟨B, hB⟩ := key
  refine ⟨B, fun x hx t ht y hy => ?_⟩
  have hτ0' : τ₀ < τ₁' := by rw [hτ₁']; linarith
  have hτ1'2 : τ₁' < τ₂ := by rw [hτ₁']; linarith
  have h₁' : τ₁' ∈ φ.openTimes :=
    φ.ordConnected_openTimes.out h₀ h₂ ⟨hτ0'.le, hτ1'2.le⟩
  obtain ⟨hsm, heq, -, -⟩ := reflectedKernelChart_estimateData hI hIl φ p₀ x₀ hball' ha0
    (hτ1'2.trans h2b) h₀ h₁' hτ0' x (hτ1'2.trans hx)
  exact hB (φ.reflectedKernelChart p₀ x) hsm heq
    (fun s hs z hz => hM₀ x hx s hs z hz) t ht y hy

end Bamler.MetricFlow

end
