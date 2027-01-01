/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCompactTestKernelSymmetry

/-! # The actual earlier conjugate derivative as a continuous compact-test density -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On a selected tangent regular chart the true earlier conjugate-time derivative
and the soliton drift give the continuous density representing the initial weighted
bracket for every compact signed heat test and every strictly later pole. -/
theorem tangent_ordinary_kernel_initial_adjoint_density {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] {t : ℝ}
    (ht : t ∈ interior K.lim.times)
    (p : (restrictFamily P.poleRows (Ioo a b) none).flow.SpaceTime) (prior : t < p.time) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let g := (K.lim.metric t).restrictOpen W
    let f (y : W) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    let k (s : ℝ) := K.lim.chartValue (R.flow.regularPartHeatKernel p) s
    let u (y : W) := k t y.val
    let μ := riemannianVolumeMeasure (𝓡 K.lim.dim) W g
    let D (w : W → ℝ) (y : W) := g.inner y (gradientFun g w y) (gradientFun g f y)
    let A (y : W) := (Module.finrank ℝ E : ℝ)/2 * u y -
      (0-t) * (deriv (fun s => k s y.val) t - D u y)
    Continuous A ∧ ∀ φ : W → ℝ, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      (∫ y, φ y * A y ∂μ) = (0-t) * ∫ y, u y *
        (laplacian (LeviCivita g) g φ y - D φ y) ∂μ := by
  intro R hI v g f k u μ D A
  have past (q : ℝ) (hq : q ∈ R.times) : ∃ z ∈ R.times, z < q := by
    have win := (htimes none).le hq
    obtain ⟨z,haz,hzq⟩ := exists_between win.1
    exact ⟨z,(htimes none).ge ⟨haz,hzq.trans win.2⟩,hzq⟩
  have sf := (P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K W ht).1
  have su : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ u := contMDiffOn_univ.mp
    ((contMDiffOn_regularPartHeatKernel hI past K.lim p).comp
      (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn (fun y _ =>
        ⟨⟨⟨interior_subset ht,mem_nhdsWithin_of_mem_nhds
          (mem_interior_iff_mem_nhds.mp ht)⟩,prior⟩,mem_univ _⟩))
  let L := laplacian (LeviCivita g) g
  let U (y : W) := L u y + D u y + u y * L f y
  have cU : Continuous U := ((contMDiff_laplacian_leviCivita g su).continuous.add
    (WithBoundary.continuous_g_inner_gradFun_gradFun g su sf)).add
      (su.continuous.mul (contMDiff_laplacian_leviCivita g sf).continuous)
  have weak (φ : W → ℝ) (sq : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
      (∫ y, φ y * ((0-t) * U y) ∂μ) = (0-t) * ∫ y, u y * (L φ y - D φ y) ∂μ := by
    rw [closedTangent_compact_drift_kernel_adjoint g f u φ sf su sq hc, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => mul_left_comm _ _ _)
  have point := P.tangent_ordinary_kernel_infinitesimal_law_of_compact_heat_tests hε hgood hb
    htimes σ hσ K W ht p prior (fun y => (0-t)*U y) (continuous_const.mul cU) weak
  have eq : A = fun y => (0-t) * U y := funext fun y => sub_eq_iff_eq_add.mpr (point y).symm
  rw [eq]
  exact ⟨continuous_const.mul cU,weak⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
