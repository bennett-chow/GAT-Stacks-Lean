/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPointwiseDriftKernelEquation
import RicciFlow.VolumeDichotomy.ClosedTangentDistinguishedPotentialTransport

/-! # Pointwise ordinary-kernel symmetry on a calibrated earlier chart -/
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

/-- For the ordinary two-point kernel with a fixed later pole, the earlier-time
equation and trace term in the infinitesimal scaling law follow from the actual
closed-limit PDE and shrinker equation. The remaining input identifies the later
transport derivative against compact heat tests. -/
theorem tangent_ordinary_kernel_infinitesimal_law_of_compact_heat_tests {ε : ℕ → ℝ}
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
    ∀ A : W → ℝ, Continuous A →
      (∀ φ : W → ℝ, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        (∫ y, φ y * A y ∂μ) = (0-t) * ∫ y, u y * (laplacian (LeviCivita g) g φ y - D φ y) ∂μ) →
      ∀ y, A y + (0-t) * (deriv (fun s => k s y.val) t - D u y) =
        (Module.finrank ℝ E : ℝ)/2 * u y := by
  intro R hI v g f k u μ D A cont weak
  have past (q : ℝ) (hq : q ∈ R.times) : ∃ z ∈ R.times, z < q := by
    have win := (htimes none).le hq
    obtain ⟨z,haz,hzq⟩ := exists_between win.1
    exact ⟨z,(htimes none).ge ⟨haz,hzq.trans win.2⟩,hzq⟩
  let U := interior K.lim.times ∩ Iio (p.time : ℝ)
  obtain ⟨l,r,htlr,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.inter isOpen_Iio).mem_nhds (show t ∈ U from ⟨ht,prior⟩))
  obtain ⟨c,hlc,hct⟩ := exists_between htlr.1
  obtain ⟨d,htd,hdr⟩ := exists_between htlr.2
  have cd : c < d := hct.trans htd
  have window (q : ℝ) (hq : q ∈ Icc c d) : q ∈ U :=
    sub ⟨hlc.trans_le hq.1,hq.2.trans_lt hdr⟩
  have openTime (q : ℝ) (hq : q ∈ Icc c d) : q ∈ K.lim.openTimes :=
    ⟨interior_subset (window q hq).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (window q hq).1)⟩
  have pde := isConjugateHeatOn_regularPartHeatKernel hI past K.lim p
    (openTime c (left_mem_Icc.mpr cd.le)) (openTime d (right_mem_Icc.mpr cd.le))
    (window d (right_mem_Icc.mpr cd.le)).2 cd.le
  have eqn := (K.lim.isRicciFlowOn.isConjugateHeatOn_iff
    (fun q hq => interior_subset (window q (Ioo_subset_Icc_self hq)).1)).mp pde
  have smooth : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (k t) := eqn.2.2.1 t ⟨hct.le,htd.le⟩
  obtain ⟨sf,_⟩ := P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K W ht
  apply closedTangent_pointwise_kernel_scaling_of_compact_tests g f u A _ _ _ sf
    (smooth.comp contMDiff_subtype_val) cont _ _ weak
  · intro y
    have tr := P.tangent_regular_chart_scalar_trace hε hgood hb htimes σ hσ K W ht y
    have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
    rw [tr]
    field_simp [sub_ne_zero.mpr neg.ne']
  · intro y
    change deriv (fun s => k s y.val) t =
      -laplacian (LeviCivita ((K.lim.metric t).restrictOpen W)) _ (fun z : W => k t z.val) y + _
    rw [laplacian_restrictOpen (K.lim.metric t) W (k t) smooth y,
      CheegerGromovCompactness.metricScalarAt_restrictOpen]
    have he := (eqn.2.2.2 t ⟨hct,htd⟩ y.val).deriv
    calc
      _ = -(laplacian (LeviCivita (K.lim.metric t)) (K.lim.metric t) (k t) y.val -
          metricScalarAt (K.lim.metric t) y.val * u y) := he
      _ = _ := by ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
