/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoffShi
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates

/-!
# The time-independent cutoff of Lemma 9.19(b) on a regular chart (CP-G2c, node W0)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19(b)
(`Lem_HK_regular_weak`): the cutoff function of the proof, node W0 of blueprint bp919, on a
regular chart `φ` of a metric flow (Definition 9.11). The chart carries the smooth Ricci flow
`φ.metric` on `φ.times` (`φ.isRicciFlowOn`, the repository's `IsRicciFlowOn`), so the geometric
Theorem W0 `RicciFlow.Geometry.ChartCutoff.exists_flowCutoff_of_rm_bound` applies with
`M := φ.Carrier`, `g := φ.metric`, `J := φ.times`.

## Hypotheses (the form of CP3 and Claim 9.19.1)

Chart times `t₁ < t₂` in `φ.times`, `r > 0` with `t₂ - t₁ ≤ A r²`, and, for the radii `(r/4, r/2)`:
- the closure of the chart ball `B_{g_{t₂}}(p, 2r)` is compact;
- `|Rm| ≤ r⁻²` on the chart parabolic neighbourhood `P(p; 2r, -(t₂ - t₁))`
  (`StdParabolic.parabolicNbhd`, `curvDerivNorm 0`).

The ball `B(p, 2r)` is forced by the construction (design `the project notes` §3 R2): the cover of the
conjugate-radius exponential map needs the curvature bound on `B(p, 2r)` for the doubling step,
and DifferentialGeometry proves only half the conjugate radius. The Shi discharge (Lemma S)
needs nothing beyond it.

## Main results

- `RegularChart.exists_chartCutoff`: radii `(r/4, r/2)`. One smooth time-independent
  `w : M' → [0, 1]`, `w = 1` on `B_{g_{t₂}}(p, r/4)`, `tsupport w ⊆ B_{g_{t₂}}(p, r/2)`, with
  `|∇w|_{g_s} ≤ C/r`, `|Δ_{g_s} w| ≤ C/r²` and `Δ_{g_s} w = 0` on `B_{g_{t₂}}(p, r/4)` for every
  `s ∈ [t₁, t₂]`, `C = C(n, A)` fixed before the flow.
- `RegularChart.exists_chartCutoff_rescaled`: radii `(r/2, r)`, by the first form at `2r`; it asks
  for the compact closure of `B_{g_{t₂}}(p, 4r)` and `|Rm| ≤ (2r)⁻²` on `P(p; 4r, -(t₂ - t₁))`.
- `RegularChart.exists_chartCutoff_annulus` and `RegularChart.exists_chartCutoff_rescaled_annulus`
  (R-AIR4 AD-3): the same cutoffs with the transition annulus recorded: at every `s ∈ [t₁, t₂]`,
  `∇_{g_s} w (y) ≠ 0` or `Δ_{g_s} w (y) ≠ 0` forces `r/4 ≤ d_{g_{t₂}}(p, y) < r/2` (resp.
  `r/2 ≤ d_{g_{t₂}}(p, y) < r`), by locality from the plateau and the support clause.

No sign condition on `A` is assumed (R-AIR4 AD-5): for `A < 0` the slab condition
`t₂ - t₁ ≤ A r²` contradicts `t₁ < t₂`.

**Use in Lemma 9.19(b).** Under `|Rm| ≤ r⁻²` on `P(x; r)` only, apply `exists_chartCutoff` at
`r/2` (`|Rm| ≤ r⁻² ≤ (r/2)⁻²` on `B(p, r)`, `t₂ - t₁ ≤ A r² = 4A (r/2)²`): the cutoff is `1` on
`B(p, r/8)` with transition annulus `[r/8, r/4)`, which contains the points where `∇w` or `Δw` is
nonzero (`exists_chartCutoff_annulus`).

The dimension `n = 0` is excluded, as in the design (the case Z0 of Lemma 9.19 is separate).
-/

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal Topology

namespace Bamler.MetricFlow

universe u

/-- **The chart cutoff of Lemma 9.19(b) (node W0) on a regular chart, radii `(r/4, r/2)`.**
For `n ≠ 0` and every `A` there is `C = C(n, A) > 0` such that for every regular chart `φ` of
dimension `n` of a metric flow, every `p`, chart times `t₁ < t₂` and `r > 0` with
`t₂ - t₁ ≤ A r²`, if the closure of `B_{g_{t₂}}(p, 2r)` is compact and `|Rm| ≤ r⁻²` on
`P(p; 2r, -(t₂ - t₁))`, then one smooth time-independent `w : M' → [0, 1]` has `w = 1` on
`B_{g_{t₂}}(p, r/4)`, `tsupport w ⊆ B_{g_{t₂}}(p, r/2)`, and at every `s ∈ [t₁, t₂]`
`|∇w|_{g_s} ≤ C/r`, `|Δ_{g_s} w| ≤ C/r²`, with `Δ_{g_s} w = 0` on `B_{g_{t₂}}(p, r/4)`. -/
theorem RegularChart.exists_chartCutoff (n : ℕ) (hn : n ≠ 0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) {t₁ t₂ : ℝ}, t₁ ∈ φ.times → t₂ ∈ φ.times → t₁ < t₂ →
      ∀ {r : ℝ}, 0 < r → t₂ - t₁ ≤ A * r ^ 2 →
      IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (2 * r)}) →
      (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ (2 * r) (-(t₂ - t₁)),
        CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
      ∃ w : φ.Carrier → ℝ, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (r / 4) → w y = 1) ∧
        tsupport w ⊆ {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (r / 2)} ∧
        ∀ s ∈ Icc t₁ t₂, ∀ y,
          Real.sqrt ((φ.metric s).inner y (gradientFun (φ.metric s) w y)
            (gradientFun (φ.metric s) w y)) ≤ C / r ∧
          |laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w y| ≤
            C / r ^ 2 ∧
          (laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w y ≠ 0 →
            ENNReal.ofReal (r / 4) ≤ riemannianEDistOf (φ.metric t₂) p y) := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using hn⟩
  obtain ⟨C, hC, hcut⟩ := RicciFlow.Geometry.ChartCutoff.exists_flowCutoff_of_rm_bound.{u}
    (EuclideanSpace ℝ (Fin n)) A
  refine ⟨C, hC, ?_⟩
  intro I F φ hdim p t₁ t₂ h₁ h₂ h12 r hr hA12 hcpt hcurv
  subst hdim
  have hwin : uIcc t₂ (t₂ + -(t₂ - t₁)) = Icc t₁ t₂ := by
    rw [show t₂ + -(t₂ - t₁) = t₁ by ring, uIcc_of_ge h12.le]
  exact hcut φ.Carrier φ.metric φ.isRicciFlowOn p h12 (φ.ordConnected_times.out h₁ h₂) hr hA12
    hcpt fun s hs y hy => hcurv (s, y) (Set.mem_prod.2 ⟨by rw [hwin]; exact hs, hy⟩)

/-- **The chart cutoff of Lemma 9.19(b) on a regular chart, radii `(r/2, r)`.** The form of
`RegularChart.exists_chartCutoff` applied at `2r`: for `n ≠ 0` and every `A` there is
`C = C(n, A) > 0` such that, if the closure of `B_{g_{t₂}}(p, 4r)` is compact,
`|Rm| ≤ (2r)⁻²` on `P(p; 4r, -(t₂ - t₁))` and `t₂ - t₁ ≤ A r²`, then one smooth
time-independent `w : M' → [0, 1]` has `w = 1` on `B_{g_{t₂}}(p, r/2)`,
`tsupport w ⊆ B_{g_{t₂}}(p, r)`, and at every `s ∈ [t₁, t₂]` `|∇w|_{g_s} ≤ C/r`,
`|Δ_{g_s} w| ≤ C/r²`, with `Δ_{g_s} w = 0` on `B_{g_{t₂}}(p, r/2)`. -/
theorem RegularChart.exists_chartCutoff_rescaled (n : ℕ) (hn : n ≠ 0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) {t₁ t₂ : ℝ}, t₁ ∈ φ.times → t₂ ∈ φ.times → t₁ < t₂ →
      ∀ {r : ℝ}, 0 < r → t₂ - t₁ ≤ A * r ^ 2 →
      IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (4 * r)}) →
      (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ (4 * r) (-(t₂ - t₁)),
        CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ ((2 * r) ^ 2)⁻¹) →
      ∃ w : φ.Carrier → ℝ, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (r / 2) → w y = 1) ∧
        tsupport w ⊆ {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r} ∧
        ∀ s ∈ Icc t₁ t₂, ∀ y,
          Real.sqrt ((φ.metric s).inner y (gradientFun (φ.metric s) w y)
            (gradientFun (φ.metric s) w y)) ≤ C / r ∧
          |laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w y| ≤
            C / r ^ 2 ∧
          (laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w y ≠ 0 →
            ENNReal.ofReal (r / 2) ≤ riemannianEDistOf (φ.metric t₂) p y) := by
  obtain ⟨C, hC, hcut⟩ := RegularChart.exists_chartCutoff.{u} n hn (A / 4)
  refine ⟨C, hC, ?_⟩
  intro I F φ hdim p t₁ t₂ h₁ h₂ h12 r hr hA12 hcpt hcurv
  have h4 : 2 * (2 * r) = 4 * r := by ring
  have hr4 : 2 * r / 4 = r / 2 := by ring
  have hr2 : 2 * r / 2 = r := by ring
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut F φ hdim p h₁ h₂ h12 (r := 2 * r) (by positivity)
    (by linarith [show A / 4 * (2 * r) ^ 2 = A * r ^ 2 by ring]) (by rwa [h4]) (by rwa [h4])
  rw [hr4] at h1
  rw [hr2] at hsupp
  refine ⟨w, hw, h01, h1, hsupp, fun s hs y => ?_⟩
  obtain ⟨hgrad, hlap, hann⟩ := hder s hs y
  rw [hr4] at hann
  refine ⟨hgrad.trans (div_le_div_of_nonneg_left hC.le hr (by linarith)),
    hlap.trans (div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith)), hann⟩

/-- **Locality of the cutoff's derivatives.** Let `w` be smooth with `w = 1` on the open ball
`B_{g'}(p, a)` and `tsupport w ⊆ B_{g'}(p, b)`. If `∇_g w (y) ≠ 0` or `Δ_g w (y) ≠ 0` for some
metric `g`, then `w` is not locally constant at `y`, so `a ≤ d_{g'}(p, y) < b`. -/
private theorem mem_annulus_of_gradientFun_ne_zero_or_laplacian_ne_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] (g g' : SmoothRiemannianMetric (𝓡 n) M) (p : M) {w : M → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) {a b : ℝ}
    (h1 : ∀ y, riemannianEDistOf g' p y < ENNReal.ofReal a → w y = 1)
    (hsupp : tsupport w ⊆ {y | riemannianEDistOf g' p y < ENNReal.ofReal b}) {y : M}
    (hy : gradientFun g w y ≠ 0 ∨ laplacian (Geometry.Connection.LeviCivita g) g w y ≠ 0) :
    ENNReal.ofReal a ≤ riemannianEDistOf g' p y ∧ riemannianEDistOf g' p y < ENNReal.ofReal b := by
  have hloc : ∀ c : ℝ, ¬ w =ᶠ[𝓝 y] fun _ => c := by
    intro c hev
    rcases hy with h | h
    · exact h (RicciFlow.Geometry.ChartCutoff.gradientFun_eq_zero_of_eventuallyEq_const g hev)
    · apply h
      rw [laplacian_congr_of_eventuallyEq _ g hw.contMDiffAt contMDiffAt_const hev]
      exact laplacian_const _ _ c y
  refine ⟨not_lt.1 fun hlt => hloc 1 ?_, hsupp ?_⟩
  · have hopen : IsOpen {z | riemannianEDistOf g' p z < ENNReal.ofReal a} :=
      isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g' p) continuous_const
    exact Filter.eventually_of_mem (hopen.mem_nhds hlt) fun z hz => h1 z hz
  · by_contra hy'
    exact hloc 0 (notMem_tsupport_iff_eventuallyEq.1 hy')

/-- **The chart cutoff of Lemma 9.19(b) with its transition annulus, radii `(r/4, r/2)`**
(R-AIR4 AD-3). The cutoff of `RegularChart.exists_chartCutoff`, under the same hypotheses and
with the same `C = C(n, A) > 0`, together with the support of its derivatives: at every
`s ∈ [t₁, t₂]`, if `∇_{g_s} w (y) ≠ 0` or `Δ_{g_s} w (y) ≠ 0`, then
`r/4 ≤ d_{g_{t₂}}(p, y) < r/2`. The outer bound is locality off `tsupport w ⊆ B_{g_{t₂}}(p, r/2)`,
the inner one locality on the plateau `B_{g_{t₂}}(p, r/4)`, where `w = 1` (adapted from the
consumer of the review R-AIR4). -/
theorem RegularChart.exists_chartCutoff_annulus (n : ℕ) (hn : n ≠ 0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) {t₁ t₂ : ℝ}, t₁ ∈ φ.times → t₂ ∈ φ.times → t₁ < t₂ →
      ∀ {r : ℝ}, 0 < r → t₂ - t₁ ≤ A * r ^ 2 →
      IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (2 * r)}) →
      (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ (2 * r) (-(t₂ - t₁)),
        CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
      ∃ w : φ.Carrier → ℝ, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (r / 4) → w y = 1) ∧
        tsupport w ⊆ {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (r / 2)} ∧
        ∀ s ∈ Icc t₁ t₂, ∀ y,
          Real.sqrt ((φ.metric s).inner y (gradientFun (φ.metric s) w y)
            (gradientFun (φ.metric s) w y)) ≤ C / r ∧
          |laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w y| ≤
            C / r ^ 2 ∧
          (gradientFun (φ.metric s) w y ≠ 0 →
            ENNReal.ofReal (r / 4) ≤ riemannianEDistOf (φ.metric t₂) p y ∧
              riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (r / 2)) ∧
          (laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w y ≠ 0 →
            ENNReal.ofReal (r / 4) ≤ riemannianEDistOf (φ.metric t₂) p y ∧
              riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (r / 2)) := by
  obtain ⟨C, hC, hcut⟩ := RegularChart.exists_chartCutoff.{u} n hn A
  refine ⟨C, hC, ?_⟩
  intro I F φ hdim p t₁ t₂ h₁ h₂ h12 r hr hA12 hcpt hcurv
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut F φ hdim p h₁ h₂ h12 hr hA12 hcpt hcurv
  refine ⟨w, hw, h01, h1, hsupp, fun s hs y => ?_⟩
  obtain ⟨hgrad, hlap, -⟩ := hder s hs y
  exact ⟨hgrad, hlap,
    fun hne => mem_annulus_of_gradientFun_ne_zero_or_laplacian_ne_zero (φ.metric s)
      (φ.metric t₂) p hw h1 hsupp (Or.inl hne),
    fun hne => mem_annulus_of_gradientFun_ne_zero_or_laplacian_ne_zero (φ.metric s)
      (φ.metric t₂) p hw h1 hsupp (Or.inr hne)⟩

/-- **The chart cutoff of Lemma 9.19(b) with its transition annulus, radii `(r/2, r)`**
(R-AIR4 AD-3). The cutoff of `RegularChart.exists_chartCutoff_rescaled`, under the same
hypotheses and with the same `C = C(n, A) > 0`, together with the support of its derivatives:
at every `s ∈ [t₁, t₂]`, if `∇_{g_s} w (y) ≠ 0` or `Δ_{g_s} w (y) ≠ 0`, then
`r/2 ≤ d_{g_{t₂}}(p, y) < r`. -/
theorem RegularChart.exists_chartCutoff_rescaled_annulus (n : ℕ) (hn : n ≠ 0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) {t₁ t₂ : ℝ}, t₁ ∈ φ.times → t₂ ∈ φ.times → t₁ < t₂ →
      ∀ {r : ℝ}, 0 < r → t₂ - t₁ ≤ A * r ^ 2 →
      IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (4 * r)}) →
      (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ (4 * r) (-(t₂ - t₁)),
        CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ ((2 * r) ^ 2)⁻¹) →
      ∃ w : φ.Carrier → ℝ, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (r / 2) → w y = 1) ∧
        tsupport w ⊆ {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r} ∧
        ∀ s ∈ Icc t₁ t₂, ∀ y,
          Real.sqrt ((φ.metric s).inner y (gradientFun (φ.metric s) w y)
            (gradientFun (φ.metric s) w y)) ≤ C / r ∧
          |laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w y| ≤
            C / r ^ 2 ∧
          (gradientFun (φ.metric s) w y ≠ 0 →
            ENNReal.ofReal (r / 2) ≤ riemannianEDistOf (φ.metric t₂) p y ∧
              riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r) ∧
          (laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w y ≠ 0 →
            ENNReal.ofReal (r / 2) ≤ riemannianEDistOf (φ.metric t₂) p y ∧
              riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r) := by
  obtain ⟨C, hC, hcut⟩ := RegularChart.exists_chartCutoff_rescaled.{u} n hn A
  refine ⟨C, hC, ?_⟩
  intro I F φ hdim p t₁ t₂ h₁ h₂ h12 r hr hA12 hcpt hcurv
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut F φ hdim p h₁ h₂ h12 hr hA12 hcpt hcurv
  refine ⟨w, hw, h01, h1, hsupp, fun s hs y => ?_⟩
  obtain ⟨hgrad, hlap, -⟩ := hder s hs y
  exact ⟨hgrad, hlap,
    fun hne => mem_annulus_of_gradientFun_ne_zero_or_laplacian_ne_zero (φ.metric s)
      (φ.metric t₂) p hw h1 hsupp (Or.inl hne),
    fun hne => mem_annulus_of_gradientFun_ne_zero_or_laplacian_ne_zero (φ.metric s)
      (φ.metric t₂) p hw h1 hsupp (Or.inr hne)⟩

end Bamler.MetricFlow
