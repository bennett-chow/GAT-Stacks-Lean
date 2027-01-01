/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessian
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateExponentialHessianSum
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import RicciFlow.Geometry.Operator.Hessian.NormContinuity

/-! # Single-time local Hessian smallness (`SliceRowHessianSmallStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331): "standard local derivative estimates and
`Prop_properties_splitting_map`". We prove `SliceRowHessianSmallStatement E k` (the child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessian`) over three named children.

## Children

* `RicciFlowLocalMeanValueStatement` (pure PDE, generic): a local parabolic mean value
  inequality for nonnegative subsolutions `∂ₜf ≤ Δf + A r⁻² f` of the heat equation under
  Ricci flow, on a backward cylinder of size `r` below a two-sided curvature-radius floor `r`:
  `f(x, t₀) ≤ C(n, A) / (r² |B_{t₀}(x, r/4)|) ∫∫_{[t₀ - r², t₀] × B_{t₀}(x, r)} f dg_s ds`.
  (Proved instances: `RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_mean_value`,
  for `n ≥ 2`, after the metric distortion and Ricci bounds implied by the curvature floor.)
* `HeatHessianSubsolutionStatement` (generic): for heat solutions under Ricci flow,
  `|∇²u|²` is smooth at interior times and `∂ₜ|∇²u|² ≤ Δ|∇²u|² + C(n) |Rm| |∇²u|²`. This is
  the inequality `□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²` with the nonpositive term dropped.
* `SliceChartBallStatement E` (chart geometry): row balls at time `T + t` about chart points
  of a compact set `K` lie, for small radii, inside the chart image of a fixed compact `K'`,
  and have row volume bounded below.

## Proved glue

* `LimitRow.eventually_hessian_lintegral_le`: Prop 12.21 (`quantitative_properties`, third
  clause, `p = q = 0`, `α = 0`) gives `∫∫ |∇²yᵢ|² dν ds → 0` on a time window inside the
  band, as an extended integral (integrability from the continuity of the integrand).
* `sliceRowHessianUniform_of_children`: the density floor on `[T + t - η, T + t + η]` turns
  the conjugate space-time bound into a Riemannian one on the cylinder over the row ball
  (`dg ≤ c⁻¹ dν`), and the mean value inequality for `|∇²yᵢ|²` gives
  `|∇²yᵢ|² → 0` uniformly on the chart image of `K` at time `T + t`.
* `sliceRowHessianSmall_of_children`: the conjugate measure is a probability measure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The squared Hessian norm `|∇²u_s|²_{g_s}(x)` of a time-dependent function. -/
def hessFamilyNormSq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NeZero (Module.finrank ℝ F)] {M : Type*} [TopologicalSpace M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) M) (u : ℝ → M → ℝ) (s : ℝ) (x : M) : ℝ :=
  normSq0S (g s) x 2 (hessTensorAt (g s) (u s) x)

/-! ## Generic children -/

/-- **Child (local parabolic mean value inequality under a curvature-radius floor).** For a
Ricci flow on a closed `n`-manifold, if `r` is an admissible two-sided curvature radius at
`(x, t₀)` (`|Rm| ≤ r⁻²` on `B_{t₀}(x, r) × [t₀ - r², t₀ + r²]`), the backward cylinder
times are regular, and `f ≥ 0` is smooth with `∂ₜ f ≤ Δ f + A r⁻² f` on the cylinder over
`B_{t₀}(x, r)`, then
`f(x, t₀) ≤ C(n, A) / (r² |B_{t₀}(x, r/4)|) ∫_{t₀ - r²}^{t₀} ∫_{B_{t₀}(x, r)} f dg_s ds`.
Proof: Moser iteration; the curvature floor gives `Ric ≥ -C(n) r⁻²` on the ball, a uniform
equivalence of the metrics `g_s` on the cylinder and `|R| ≤ C(n) r⁻²`, which are the inputs
of `RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_mean_value` at radius `r / 4`. -/
def RicciFlowLocalMeanValueStatement : Prop :=
  ∀ (n : ℕ) (A : ℝ), 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D), IsSolutionOn S →
    RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
  ∀ (x : M) (t₀ r : ℝ), IsCurvatureRadius S x t₀ r → Icc (t₀ - r ^ 2) t₀ ⊆ D.regular →
    MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀ →
  ∀ f : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f)
      (Icc (t₀ - r ^ 2) t₀ ×ˢ univ) →
    (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, 0 ≤ f s y) →
    (∀ s ∈ Ioo (t₀ - r ^ 2) t₀, ∀ y ∈ riemannianBallOf (S.base.metric t₀) x r,
      deriv (fun s' => f s' y) s ≤
        sliceLaplacian S.base.metric s (f s) y + A * r⁻¹ ^ 2 * f s y) →
    ENNReal.ofReal (f t₀ x) ≤
      ENNReal.ofReal (C / (r ^ 2 *
        (sliceVolume S.base.metric t₀ (riemannianBallOf (S.base.metric t₀) x (r / 4))).toReal)) *
      ∫⁻ s in Icc (t₀ - r ^ 2) t₀, ∫⁻ y in riemannianBallOf (S.base.metric t₀) x r,
        ENNReal.ofReal (f s y) ∂sliceVolume S.base.metric s

/-- **Child (the Hessian subsolution inequality).** For a Ricci flow on a closed
`n`-manifold and a smooth solution `u` of the heat equation on `[a, b]`, `|∇²u|²` is smooth
on `(a, b) × M` and `∂ₜ |∇²u|² ≤ Δ |∇²u|² + C(n) |Rm| |∇²u|²` there. Under Ricci flow `∇²u`
solves the Lichnerowicz heat equation, so `□ |∇²u|² = -2 |∇³u|² + 4 Rm(∇²u, ∇²u)`
(compare `Bamler.StdParabolic.HessianEvolutionStatement`); `C = 4` works. -/
def HeatHessianSubsolutionStatement : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D), IsSolutionOn S →
    RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
  ∀ a b : ℝ, a < b → Icc a b ⊆ D.carrier → Ioo a b ⊆ D.regular →
    MetricFamilyLocallySmoothOn S.base.metric a b →
  ∀ u : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ) →
    (∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s' => u s' x)
      (sliceLaplacian S.base.metric s (u s) x) (Icc a b) s) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (hessFamilyNormSq S.base.metric u)) (Ioo a b ×ˢ univ) ∧
    ∀ s ∈ Ioo a b, ∀ x,
      deriv (fun s' => hessFamilyNormSq S.base.metric u s' x) s ≤
        sliceLaplacian S.base.metric s (hessFamilyNormSq S.base.metric u s) x +
          C * Real.sqrt (normSq0S (S.base.metric s) x 4 (S.base.rm04 s x)) *
            hessFamilyNormSq S.base.metric u s x

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **Child (row balls about chart points).** Bamler III (arXiv:2009.03243v2), proof of
`Thm_limit_from_strong_splitting`: for a compact `K ⊆ N` there are a compact `K'` and a
`ρ > 0` such that for every `r ∈ (0, ρ]`, eventually every time-`(T + t)` row ball of radius
`r` about `chart i z`, `z ∈ K`, lies in `chart i '' K'`, and the row ball of radius `r / 4`
has volume `≥ v(r) > 0`. Proof: take `K'` a compact metric neighbourhood of `K`; by the
`C⁰` convergence of the pulled back metrics and `d = dim E` the charts are eventually
bi-Lipschitz local diffeomorphisms near `K'`, so a short row path from `chart i z` cannot
leave `chart i '' K'`, and the ball of radius `r / 4` contains the image of a `g`-ball whose
volume is bounded below on `K` by compactness. -/
def SliceChartBallStatement [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (t : ℝ)
    (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
  ∀ L : SliceConvergence X φ t g, ∀ K : Set N, IsCompact K →
    ∃ K' : Set N, IsCompact K' ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop, ∀ z ∈ K,
        riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) r ⊆
          L.chart i '' K' ∧
        ENNReal.ofReal v ≤ sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)
          (riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) (r / 4))

/-! ## Row facts -/

/-- A window bound for extended integrals from a Bochner space-time bound: if `0 ≤ F ≤ G`,
`G` is continuous on `[s₀, s₁] × X`, the measures are probability measures and
`∫_{s₀}^{s₁} ∫ G dν_s ds ≤ e`, then `∫⁻_C ∫⁻ F dν_s ds ≤ e` for `C ⊆ (s₀, s₁]`. -/
theorem lintegral_window_le_of_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : ℝ → Measure X} {s₀ s₁ e : ℝ} {C : Set ℝ}
    (hs : s₀ ≤ s₁) (hC : C ⊆ Ioc s₀ s₁) (hCm : MeasurableSet C)
    (hν : ∀ s ∈ Icc s₀ s₁, IsProbabilityMeasure (ν s)) (F G : ℝ → X → ℝ)
    (hGc : ContinuousOn (Function.uncurry G) (Icc s₀ s₁ ×ˢ univ))
    (hG0 : ∀ s x, 0 ≤ G s x) (hFG : ∀ s x, F s x ≤ G s x)
    (hFi : IntegrableOn (fun s => ∫ x, G s x ∂ν s) (Icc s₀ s₁))
    (h : (∫ s in s₀..s₁, ∫ x, G s x ∂ν s) ≤ e) :
    ∫⁻ s in C, ∫⁻ x, ENNReal.ofReal (F s x) ∂ν s ≤ ENNReal.ofReal e := by
  have hinner (s : ℝ) (hs : s ∈ Icc s₀ s₁) :
      ∫⁻ x, ENNReal.ofReal (F s x) ∂ν s ≤ ENNReal.ofReal (∫ x, G s x ∂ν s) := by
    have := hν s hs
    have hcont : Continuous (G s) :=
      hGc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hs, mem_univ _⟩
    have hint : Integrable (G s) (ν s) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hG0 s))]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hFG s x)
  have hF0 (s : ℝ) : 0 ≤ ∫ x, G s x ∂ν s := integral_nonneg fun x => hG0 s x
  rw [intervalIntegral.integral_of_le hs] at h
  calc ∫⁻ s in C, ∫⁻ x, ENNReal.ofReal (F s x) ∂ν s
      ≤ ∫⁻ s in C, ENNReal.ofReal (∫ x, G s x ∂ν s) :=
        setLIntegral_mono' hCm fun s hs => hinner s (Ioc_subset_Icc_self (hC hs))
    _ ≤ ∫⁻ s in Ioc s₀ s₁, ENNReal.ofReal (∫ x, G s x ∂ν s) := lintegral_mono_set hC
    _ = ENNReal.ofReal (∫ s in Ioc s₀ s₁, ∫ x, G s x ∂ν s) :=
        (ofReal_integral_eq_lintegral_ofReal (hFi.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall hF0)).symm
    _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal h

namespace LimitRow

variable {Y : ℝ}

/-- A row ball is Borel. -/
theorem measurableSet_riemannianBallOf (Z : LimitRow.{u} E Y) (s : ℝ) (x : Z.M) (r : ℝ) :
    MeasurableSet (riemannianBallOf (Z.S.base.metric s) x r) :=
  (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ x)
    continuous_const).measurableSet

/-- **Prop 12.21, Hessian clause, as an extended integral on a window.** For rows with
tolerances tending to zero and `e ∈ (0, 1)`, eventually the conjugate space-time `L²` norm of
each row Hessian over `[T + τ₀, T + τ₁] ⊆ (T - e⁻¹, T - e]` is at most `e`. -/
theorem eventually_hessian_lintegral_le {X : ℕ → LimitRow.{u} E Y} {k : ℕ}
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {e τ₀ τ₁ : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) (h₀ : -e⁻¹ < τ₀)
    (h₁ : τ₁ ≤ -e) :
    ∀ᶠ i in atTop, ∀ a : Fin k,
      ∫⁻ s in Icc ((X i).T + τ₀) ((X i).T + τ₁), ∫⁻ x,
        ENNReal.ofReal (normSq0S ((X i).S.base.metric s) x 2
          (hessTensorAt ((X i).S.base.metric s) (y i a s) x))
          ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p s ≤
        ENNReal.ofReal e := by
  have hev1 : ∀ᶠ i in atTop, (X i).tolerance ≤
      strongSplittingPropertiesTolerance (Module.finrank ℝ E) e :=
    hlim.eventually (ge_mem_nhds (strongSplittingPropertiesTolerance_pos _ he.1))
  have hev2 : ∀ᶠ i in atTop, (X i).tolerance ≤ e := hlim.eventually (ge_mem_nhds he.1)
  filter_upwards [hev1, hev2] with i hi1 hi2 a
  have hδ := (X i).tolerance_mem
  have hinv : (0 : ℝ) ≤ e⁻¹ := (inv_pos.mpr he.1).le
  have h := ((hy i).quantitative_properties (X i).isSolutionOn (X i).heatKernel
    (X i).locallySmooth le_rfl le_rfl (X i).regularSlab (X i).window hδ.1 he one_pos hi1
    ⟨le_rfl, by norm_num⟩).2.2 0 ⟨le_rfl, hinv⟩ 0 ⟨le_rfl, hinv⟩
  simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, zero_mul, Real.exp_zero] at h
  have horder := splitting_time_order (T := (X i).T) he.1 he.2 one_pos
  have hstart : splittingStart (X i).T (X i).tolerance 1 ≤ splittingStart (X i).T e 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ.1 hi2) (sq_nonneg 1)) _
  have hend : splittingEnd (X i).T e 1 ≤ splittingEnd (X i).T (X i).tolerance 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hi2 (sq_nonneg 1)) _
  have htime : Icc (splittingStart (X i).T e 1) (splittingEnd (X i).T e 1) ⊆
      Icc (splittingStart (X i).T (X i).tolerance 1) (X i).T :=
    Icc_subset_Icc hstart horder.2.le
  have hB := htime.trans (X i).window
  have hmetric := (X i).locallySmooth.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hHc (j : Fin k) := hessTensorAt_normSq_family_continuousOn (X i).S.base.metric
    (uniqueDiffOn_Icc horder.1) hmetric
    ((X i).isSolutionOn.smoothMetric.metricTensor_cont.mono hB) (y i j)
    (((hy i).smooth j).mono (prod_mono (Icc_subset_Icc hstart hend) Subset.rfl))
  have hGc : ContinuousOn (Function.uncurry fun s x =>
      (∑ j : Fin k, normSq0S ((X i).S.base.metric s) x 2
        (hessTensorAt ((X i).S.base.metric s) (y i j s) x)) * (k : ℝ) * (k : ℝ))
      (Icc (splittingStart (X i).T e 1) (splittingEnd (X i).T e 1) ×ˢ univ) :=
    ((continuousOn_finsetSum Finset.univ (fun j _ => hHc j)).mul continuousOn_const).mul
      continuousOn_const
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr a.pos
  have hcyl : Icc ((X i).T + τ₀) ((X i).T + τ₁) ⊆
      Ioc (splittingStart (X i).T e 1) (splittingEnd (X i).T e 1) := by
    intro s hs
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Ioc]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine lintegral_window_le_of_integral horder.1.le hcyl measurableSet_Icc
    (fun s hs => (X i).heatKernel.isProbabilityMeasure_conjugate (htime hs).1 (htime hs).2
      le_rfl _) _ _ hGc (fun s x => ?_) (fun s x => ?_)
    ((X i).heatKernel.continuousOn_conjugate_moving_integral (X i).locallySmooth
      (X i).start_lt le_rfl (X i).p htime _ hGc).integrableOn_Icc h
  · exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => normSq0S_nonneg _ _ _ _)
      (Nat.cast_nonneg k)) (Nat.cast_nonneg k)
  · have hS0 := Finset.sum_nonneg fun (j : Fin k) (_ : j ∈ Finset.univ) =>
      normSq0S_nonneg ((X i).S.base.metric s) x 2
        (hessTensorAt ((X i).S.base.metric s) (y i j s) x)
    have h1 := Finset.single_le_sum (f := fun j => normSq0S ((X i).S.base.metric s) x 2
        (hessTensorAt ((X i).S.base.metric s) (y i j s) x))
      (fun j _ => normSq0S_nonneg _ _ _ _) (Finset.mem_univ a)
    have h2 := le_mul_of_one_le_right hS0 hk1
    have h3 := le_mul_of_one_le_right (mul_nonneg hS0 (Nat.cast_nonneg k)) hk1
    exact h1.trans (h2.trans h3)

/-- **The density floor turns Riemannian integrals into conjugate ones**: if
`K(p, T; ·, s) ≥ c > 0` on `B`, then `∫_B f dg_s ≤ c⁻¹ ∫ f dν_s` for `f ≥ 0`. -/
theorem lintegral_le_conjugate (Z : LimitRow.{u} E Y) {s : ℝ}
    (hs0 : splittingStart Z.T Z.tolerance 1 ≤ s) (hsT : s < Z.T) {B : Set Z.M}
    (hB : MeasurableSet B) {c : ℝ} (hc : 0 < c) (hK : ∀ x ∈ B, c ≤ Z.K Z.p Z.T x s)
    (f : Z.M → ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x in B, ENNReal.ofReal (f x) ∂sliceVolume Z.S.base.metric s ≤
      ENNReal.ofReal c⁻¹ *
        ∫⁻ x, ENNReal.ofReal (f x) ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s := by
  have hcont : Continuous (fun x => Z.K Z.p Z.T x s) :=
    (Z.heatKernel.smooth.contMDiff_spatial hs0 hsT le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt _ _ hsT,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hcont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [Pi.mul_apply]
  refine (setLIntegral_mono' hB fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
  have hKx := hK x hx
  have hK0 : 0 ≤ Z.K Z.p Z.T x s := hc.le.trans hKx
  have h1 : 1 ≤ c⁻¹ * Z.K Z.p Z.T x s := by
    rw [inv_mul_eq_div, one_le_div hc]
    exact hKx
  have h2 : f x ≤ c⁻¹ * (Z.K Z.p Z.T x s * f x) := by
    rw [← mul_assoc]
    nlinarith [hf0 x]
  calc ENNReal.ofReal (f x) ≤ ENNReal.ofReal (c⁻¹ * (Z.K Z.p Z.T x s * f x)) :=
        ENNReal.ofReal_le_ofReal h2
    _ = _ := by rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ENNReal.ofReal_mul hK0]

end LimitRow

/-! ## The glue -/

/-- **Uniform smallness of the row Hessian on chart images of compacta** at time `T + t`,
over the three children. -/
theorem sliceRowHessianUniform_of_children [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hMV : RicciFlowLocalMeanValueStatement.{u, uE})
    (hHess : HeatHessianSubsolutionStatement.{u, uE})
    (hBall : SliceChartBallStatement.{u} E)
    {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {t : ℝ} (ht : t < 0)
    {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (hd : d = Module.finrank ℝ E)
    (L : SliceConvergence X φ t g) (a : Fin k) {K : Set N} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ K, rowHessNormSq (X (φ i)) (y (φ i)) t a (L.chart i z) ≤ ε := by
  obtain ⟨K', hK', ρ, hρ, hball⟩ := hBall Y X φ t d N g hd L K hK
  obtain ⟨r₀, hr₀, hrad⟩ := L.radius_lower K hK
  obtain ⟨η, hη, c, hc, hden⟩ := L.density_lower K' hK'
  obtain ⟨r, hr, hrr₀, hrρ, hrη⟩ : ∃ r : ℝ, 0 < r ∧ r < r₀ ∧ r ≤ ρ ∧ r ^ 2 ≤ η := by
    refine ⟨min (r₀ / 2) (min ρ (Real.sqrt η)),
      lt_min (by positivity) (lt_min hρ (Real.sqrt_pos.mpr hη)),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h1 : min (r₀ / 2) (min ρ (Real.sqrt η)) ≤ Real.sqrt η :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc min (r₀ / 2) (min ρ (Real.sqrt η)) ^ 2 ≤ Real.sqrt η ^ 2 :=
          pow_le_pow_left₀ (lt_min (by positivity) (lt_min hρ (Real.sqrt_pos.mpr hη))).le h1 2
      _ = η := Real.sq_sqrt hη.le
  obtain ⟨v, hv, hballr⟩ := hball r hr hrρ
  obtain ⟨Cb, hCb, hHessC⟩ := hHess (Module.finrank ℝ E)
  obtain ⟨Ca, hCa, hMVC⟩ := hMV (Module.finrank ℝ E) Cb hCb
  have hnt : 0 < -t := neg_pos.mpr ht
  have hrt : 0 < r ^ 2 - t := by nlinarith [sq_nonneg r]
  have hB0 : 0 ≤ Ca / (r ^ 2 * v) * c⁻¹ := by positivity
  obtain ⟨e, he0, he1, het, hte, heB⟩ : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ e ≤ -t ∧
      -e⁻¹ < t - r ^ 2 ∧ Ca / (r ^ 2 * v) * c⁻¹ * e ≤ ε := by
    set B := Ca / (r ^ 2 * v) * c⁻¹ with hB
    set e := min (min (1 / 2) (-t)) (min ((r ^ 2 - t)⁻¹ / 2) (ε / (B + 1))) with he
    have he0 : 0 < e := lt_min (lt_min (by norm_num) hnt)
      (lt_min (half_pos (inv_pos.mpr hrt)) (div_pos hε (by linarith)))
    refine ⟨e, he0, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num)),
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have h1 : e < (r ^ 2 - t)⁻¹ := (min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self (inv_pos.mpr hrt)))
      have h2 := (lt_inv_comm₀ he0 hrt).mp h1
      linarith
    · have h1 : e ≤ ε / (B + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hB0
      have h3 : B * (ε / (B + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      linarith
  have hφt := hφ.tendsto_atTop
  have hlimφ : Tendsto (fun i => (X (φ i)).tolerance) atTop (𝓝 0) := hlim.comp hφt
  have hev12 := hφt.eventually
    (LimitRow.eventually_hessian_lintegral_le hlim hy ⟨he0, he1⟩ hte (τ₁ := t) (by linarith))
  have hevδ1 : ∀ᶠ i in atTop, (X (φ i)).tolerance < -t := hlimφ.eventually (gt_mem_nhds hnt)
  have hevδ2 : ∀ᶠ i in atTop, (X (φ i)).tolerance < (r ^ 2 - t)⁻¹ :=
    hlimφ.eventually (gt_mem_nhds (inv_pos.mpr hrt))
  filter_upwards [hev12, hevδ1, hevδ2, hballr, hrad, hden]
    with i hi12 hiδ1 hiδ2 hiball hirad hiden z hz
  have hδ := (X (φ i)).tolerance_mem
  have horder := splitting_time_order (T := (X (φ i)).T) hδ.1 hδ.2 one_pos
  have hinvδ : r ^ 2 - t < (X (φ i)).tolerance⁻¹ := (lt_inv_comm₀ hδ.1 hrt).mp hiδ2
  have hlo : splittingStart (X (φ i)).T (X (φ i)).tolerance 1 < (X (φ i)).T + t - r ^ 2 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hhi : (X (φ i)).T + t < splittingEnd (X (φ i)).T (X (φ i)).tolerance 1 := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hcyl : Icc ((X (φ i)).T + t - r ^ 2) ((X (φ i)).T + t) ⊆
      Ioo (splittingStart (X (φ i)).T (X (φ i)).tolerance 1)
        (splittingEnd (X (φ i)).T (X (φ i)).tolerance 1) :=
    fun s hs => ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
  have hcar : Icc (splittingStart (X (φ i)).T (X (φ i)).tolerance 1)
      (splittingEnd (X (φ i)).T (X (φ i)).tolerance 1) ⊆ (X (φ i)).D.carrier :=
    (Icc_subset_Icc le_rfl horder.2.le).trans (X (φ i)).window
  have hreg : Ioo (splittingStart (X (φ i)).T (X (φ i)).tolerance 1)
      (splittingEnd (X (φ i)).T (X (φ i)).tolerance 1) ⊆ (X (φ i)).D.regular :=
    (Ioo_subset_Ioo le_rfl horder.2.le).trans (X (φ i)).regularSlab
  obtain ⟨hfsm, hfsub⟩ := hHessC E rfl (X (φ i)).M (X (φ i)).D (X (φ i)).S
    (X (φ i)).isSolutionOn (X (φ i)).flow _ _ horder.1 hcar hreg
    ((X (φ i)).locallySmooth.mono le_rfl horder.2.le) (y (φ i) a) ((hy (φ i)).smooth a)
    ((hy (φ i)).heat a)
  have hcr : IsCurvatureRadius (X (φ i)).S (L.chart i z) ((X (φ i)).T + t) r :=
    isCurvatureRadius_of_lt (X (φ i)).S hr
      (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hrr₀).trans_le (hirad z hz))
  have hsub : ∀ s ∈ Ioo ((X (φ i)).T + t - r ^ 2) ((X (φ i)).T + t),
      ∀ x ∈ riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) r,
      deriv (fun s' => hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s' x) s ≤
        sliceLaplacian (X (φ i)).S.base.metric s
          (hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s) x +
          Cb * r⁻¹ ^ 2 * hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s x := by
    intro s hs x hx
    have hsI := hcyl (Ioo_subset_Icc_self hs)
    have h1 := hfsub s hsI x
    have h2 : Real.sqrt (normSq0S ((X (φ i)).S.base.metric s) x 4 ((X (φ i)).S.base.rm04 s x))
        ≤ r⁻¹ ^ 2 :=
      hcr.2 s (hcar (Ioo_subset_Icc_self hsI))
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, sq_nonneg r]⟩) x hx
    have h3 : 0 ≤ hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s x :=
      normSq0S_nonneg _ _ _ _
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hCb) h3))
  have hMVi := hMVC E rfl (X (φ i)).M (X (φ i)).D (X (φ i)).S (X (φ i)).isSolutionOn
    (X (φ i)).flow (L.chart i z) ((X (φ i)).T + t) r hcr (hcyl.trans hreg)
    ((X (φ i)).locallySmooth.mono hlo.le (by linarith))
    (hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a))
    (hfsm.mono (prod_mono hcyl Subset.rfl)) (fun s _ x => normSq0S_nonneg _ _ _ _) hsub
  have : IsFiniteMeasure (sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      _
  have hvol : v ≤ (sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)
      (riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z)
        (r / 4))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hiball z hz).2
  have hdiv : Ca / (r ^ 2 * (sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)
      (riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z)
        (r / 4))).toReal) ≤ Ca / (r ^ 2 * v) :=
    div_le_div_of_nonneg_left hCa (by positivity) (mul_le_mul_of_nonneg_left hvol (sq_nonneg r))
  have htrans : ∫⁻ s in Icc ((X (φ i)).T + t - r ^ 2) ((X (φ i)).T + t),
      ∫⁻ x in riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) r,
        ENNReal.ofReal (hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s x)
          ∂sliceVolume (X (φ i)).S.base.metric s ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Icc ((X (φ i)).T + t - r ^ 2) ((X (φ i)).T + t), ∫⁻ x,
        ENNReal.ofReal (hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s x)
          ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
            (X (φ i)).p s := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    refine (X (φ i)).lintegral_le_conjugate (hlo.le.trans hs.1) (by linarith [hs.2])
      ((X (φ i)).measurableSet_riemannianBallOf _ _ _) hc (fun x hx => ?_) _
      (fun x => normSq0S_nonneg _ _ _ _)
    obtain ⟨z', hz', rfl⟩ := (hiball z hz).1 hx
    have := hiden (s - ((X (φ i)).T + t)) ⟨by linarith [hs.1], by linarith [hs.2]⟩ z' hz'
    rwa [show (X (φ i)).T + t + (s - ((X (φ i)).T + t)) = s by ring] at this
  have hi12' := hi12 a
  rw [show (X (φ i)).T + (t - r ^ 2) = (X (φ i)).T + t - r ^ 2 by ring] at hi12'
  have hfin : ENNReal.ofReal (rowHessNormSq (X (φ i)) (y (φ i)) t a (L.chart i z)) ≤
      ENNReal.ofReal (Ca / (r ^ 2 * v) * c⁻¹ * e) := by
    calc ENNReal.ofReal (rowHessNormSq (X (φ i)) (y (φ i)) t a (L.chart i z))
        ≤ _ := hMVi
      _ ≤ ENNReal.ofReal (Ca / (r ^ 2 * v)) * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal e) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hdiv) (htrans.trans (mul_le_mul' le_rfl hi12'))
      _ = ENNReal.ofReal (Ca / (r ^ 2 * v) * c⁻¹ * e) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ← ENNReal.ofReal_mul (by positivity),
            mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hfin.trans (ENNReal.ofReal_le_ofReal heB))

/-- **`SliceRowHessianSmallStatement`, over the three children.** The uniform bound
`|∇²yᵢ|² ≤ ε` on `chart i '' K` integrates to `≤ ε` against the probability measure `ν`. -/
theorem sliceRowHessianSmall_of_children [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hMV : RicciFlowLocalMeanValueStatement.{u, uE})
    (hHess : HeatHessianSubsolutionStatement.{u, uE})
    (hBall : SliceChartBallStatement.{u} E) :
    SliceRowHessianSmallStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L a K hK ε hε
  have hunif := sliceRowHessianUniform_of_children hMV hHess hBall hlim hy hφ ht hd L a hK hε
  have hnt : 0 < -t := neg_pos.mpr ht
  have hev : ∀ᶠ i in atTop, (X (φ i)).tolerance < (-t)⁻¹ :=
    (hlim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (inv_pos.mpr hnt))
  filter_upwards [hunif, L.exhausts K hK, hev] with i hi hiK hiδ
  have hδ := (X (φ i)).tolerance_mem
  have hinv : -t < (X (φ i)).tolerance⁻¹ := (lt_inv_comm₀ hδ.1 hnt).mp hiδ
  have has : splittingStart (X (φ i)).T (X (φ i)).tolerance 1 ≤ (X (φ i)).T + t := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have : IsProbabilityMeasure (conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K
      (X (φ i)).T (X (φ i)).p ((X (φ i)).T + t)) :=
    (X (φ i)).heatKernel.isProbabilityMeasure_conjugate has (by linarith) le_rfl _
  have hAm : MeasurableSet (L.chart i '' K) :=
    (hK.image_of_continuousOn ((L.chart_smooth i).continuousOn.mono hiK)).isClosed.measurableSet
  calc ∫⁻ x in L.chart i '' K, ENNReal.ofReal (rowHessNormSq (X (φ i)) (y (φ i)) t a x)
        ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T (X (φ i)).p
          ((X (φ i)).T + t)
      ≤ ∫⁻ _ in L.chart i '' K, ENNReal.ofReal ε
        ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T (X (φ i)).p
          ((X (φ i)).T + t) :=
        setLIntegral_mono' hAm fun x hx => by
          obtain ⟨z, hz, rfl⟩ := hx
          exact ENNReal.ofReal_le_ofReal (hi z hz)
    _ = ENNReal.ofReal ε * conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K
          (X (φ i)).T (X (φ i)).p ((X (φ i)).T + t) (L.chart i '' K) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ε * 1 := mul_le_mul' le_rfl prob_le_one
    _ = ENNReal.ofReal ε := mul_one _

end RicciFlow.Bamler.Structure
