/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting

/-! # The time derivative `∂_t y∞ = 0` in the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem
`Thm_limit_from_strong_splitting` (line 5331), identity `∂_t y∞_j = 0` of
`eq_y_infty_identities`, read on the rows: `∂_t yⁱ → 0` on chart images of compacta.

We prove `StrongSplittingSliceTimeStatement` (the frozen child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplitting`) over the sibling Hessian child
`StrongSplittingSliceHessianStatement` and one named child:

* `SliceLaplacianChartConvergenceStatement E k` (local differential geometry): the row
  Laplacians `Δ_{g_{T+t}} yⁱ` at time `T + t`, read through the slice charts, converge
  uniformly on compact sets to `Δ_g y∞`. This is the `C²` convergence of the coordinates
  and the `C¹` convergence of the pulled back metrics in a chart.

The glue (`strongSplittingSliceTime_of_children`): eventually `T + t` is an interior
time of the splitting band, where the heat equation `∂_t yⁱ = Δ yⁱ` of
`IsStrongSplittingMap.heat` is a two-sided derivative; and `Δ_g y∞ = tr_g ∇²y∞ = 0` by
the Hessian child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open Bamler
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (Laplacian convergence through the charts).** Bamler III
(arXiv:2009.03243v2), proof of `Thm_limit_from_strong_splitting`, around line 5331 of
`RF-30-arxiv-2.tex`: the coordinates converge in `C^∞_loc` and the pulled back metrics
converge in `C^∞` in every chart. Eventually `chart ∘ c.symm` is a local diffeomorphism
near a compact set (its pulled back metric converges to a positive definite one and
`d = dim E`), so the row Laplacian at `chart z` is the Laplacian of the pulled back
metric applied to `yⁱ ∘ chart`; this converges uniformly to `Δ_g y∞` by the `C²`
convergence of the coordinates and the `C¹` convergence of the metrics. -/
def SliceLaplacianChartConvergenceStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yinf : Fin k → N → ℝ,
      L.CoordinateLimit y ψ yinf →
      ∀ a, ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
        |sliceLaplacian (X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t)
            (y (φ (ψ i)) a ((X (φ (ψ i))).T + t)) (L.chart (ψ i) z) -
          laplacian (LeviCivita g) g (yinf a) z| ≤ ε

/-! ## Row facts -/

namespace LimitRow

variable {Y : ℝ}

/-- Eventually `T + t` is an interior time of the splitting band of the row tolerance. -/
theorem eventually_mem_band_interior {X : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {t : ℝ} (ht : t < 0) :
    ∀ᶠ i in atTop, (X i).T + t ∈
      Ioo (splittingStart (X i).T (X i).tolerance 1) (splittingEnd (X i).T (X i).tolerance 1) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  have h1 : ∀ᶠ i in atTop, (X i).tolerance < -t := hlim.eventually (gt_mem_nhds hnt)
  have h2 : ∀ᶠ i in atTop, (X i).tolerance < (-t)⁻¹ :=
    hlim.eventually (gt_mem_nhds (inv_pos.mpr hnt))
  filter_upwards [h1, h2] with i hi1 hi2
  have hpos := (X i).tolerance_mem.1
  have hinv : -t < (X i).tolerance⁻¹ := by
    have := inv_strictAnti₀ hpos hi2
    rwa [inv_inv] at this
  simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Ioo]
  constructor <;> linarith

/-- At an interior band time, the time derivative of a strong splitting coordinate is its
Laplacian. -/
theorem deriv_eq_sliceLaplacian {Z : LimitRow.{u} E Y} {k : ℕ} {y : Fin k → ℝ → Z.M → ℝ}
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y) {s : ℝ}
    (hs : s ∈ Ioo (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1))
    (a : Fin k) (x : Z.M) :
    deriv (fun r => y a r x) s = sliceLaplacian Z.S.base.metric s (y a s) x :=
  ((hy.heat a s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv

end LimitRow

/-! ## The glue -/

/-- The Laplacian of a smooth function with vanishing Hessian vanishes. -/
theorem laplacian_eq_zero_of_hessTensorAt_eq_zero {d : ℕ}
    [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric (𝓡 d) N) {f : N → ℝ} (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f)
    (z : N) (hH : hessTensorAt g f z = 0) : laplacian (LeviCivita g) g f z = 0 := by
  rw [lap_eq_hess_on g isOpen_univ hf.contMDiffOn (mem_univ z), hH]
  simpa using metricTracePair0SAt_smul g (x := z) 0 0

/-- **`∂_t yⁱ → 0` on chart images of compacta, over the Hessian child and the Laplacian
convergence child.** -/
theorem strongSplittingSliceTime_of_children [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hH : StrongSplittingSliceHessianStatement.{u} E k)
    (hL : SliceLaplacianChartConvergenceStatement.{u} E k) :
    StrongSplittingSliceTimeStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L ψ hψ yinf hlimit a K hK ε hε
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [finrank_euclideanSpace_fin, hd]
    infer_instance
  have hzero : ∀ z, laplacian (LeviCivita g) g (yinf a) z = 0 := fun z =>
    laplacian_eq_zero_of_hessTensorAt_eq_zero g (hlimit.1 a) z
      (hH Y X y hlim hy φ hφ t ht d N g hd L ψ hψ yinf hlimit a z)
  have hband := (hφ.comp hψ).tendsto_atTop.eventually
    (LimitRow.eventually_mem_band_interior hlim ht)
  filter_upwards [hband, hL Y X y hlim hy φ hφ t ht d N g hd L ψ hψ yinf hlimit a K hK ε hε]
    with i hi hconv z hz
  rw [LimitRow.deriv_eq_sliceLaplacian (hy (φ (ψ i))) (s := (X (φ (ψ i))).T + t) hi]
  have h := hconv z hz
  rwa [hzero z, sub_zero] at h

end RicciFlow.Bamler.Structure
