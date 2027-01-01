/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGaussianProductRowFromChartCovariance
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeProductRowConsumer
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas

/-! # The compact covariance estimate at the original strict-past splitting consumer -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry MeasureTheory ProbabilityTheory
open DifferentialGeometry.Geometry.Operator
open Bamler.MetricFlow.SmoothConvergence
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On the selected completed product, compact directional covariance on the original
full-mass atlas gives the full Appendix B Gaussian metric-flow splitting. -/
def original_interiorGaussianSplit_of_compact_covariance (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let I := (P.originalOpenPairs none).times
    let F := (P.originalOpenPairs none).flow
    let V (t : I) := P.originalAtlasSliceDomain σ K t 4
    let m (t : I) (x : V t) := SliceManifold.toSlice (F := F) t.2 x.val
    let g (t : I) := (SliceManifold.metric F t 4).restrictOpen (V t)
    let _ (t : I) : MeasurableSpace (V t) := borel (V t)
    ∀ (Y : I → Type u) [∀ t, MetricSpace (Y t)] (e : ∀ t, WithLp 2 (Y t × ℝ) ≃ᵢ F.Slice t)
      (w : ∀ t, V t → ℝ) (φ : ∀ t, ℝ → V t → V t),
      (∀ t, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (w t) ∧ DenseRange (m t) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry (φ t)) ∧
        (∀ x, φ t 0 x = x) ∧ (∀ a b x, φ t a (φ t b x) = φ t (a + b) x) ∧
        (∀ x, IsMIntegralCurve (fun a => φ t a x) (gradientFun (g t) (w t))) ∧
        (∀ a x, w t (φ t a x) = w t x + a) ∧
        (∀ x, closedLineFactorReal F Y e t (m t x) = w t x) ∧
        ∀ a x, closedLineFactorProjection F Y e t (m t (φ t a x)) =
          closedLineFactorProjection F Y e t (m t x)) →
      (∀ s t (hst : s < t) p, F.kernel s t hst.le p (range (m s)) = 1) →
      ClosedLineFactorProjectedIndependence F Y e →
      (∀ s t (hst : s < t) (p : V t),
        let μ := (F.kernel s t hst.le (m t p)).comap (m s)
        let G := gaussianReal (w t p) (2 * Real.toNNReal ((t : ℝ) - s))
        ∀ (k θ : ℝ) (f : V s → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f → HasCompactSupport f →
          |(∫ x, f x ∂μ)*(∫ v, Real.cos (k*v-θ) ∂G) - ∫ x, f x*Real.cos (k*w s x-θ) ∂μ| ≤
            (2 * |k| * ((t : ℝ) - s)) * ∫ x, |(g s).inner x (gradientFun (g s) (w s) x)
              (gradientFun (g s) f x)| ∂μ) →
      InteriorGaussianSplit (closedLimitStrictPast Q full) := by
  intro I F V m g borels Y _ e w φ geom mass hind est
  apply P.original_interiorGaussianSplit_of_dense_product_rows full Y e hind (fun t => ↥(V t)) m
    (fun t => (geom t).2.1)
  intro s t hst p
  let : SecondCountableTopology (SliceManifold F (s : ℝ) 4) :=
    SliceManifold.secondCountableTopology
      ((P.original_strict_past_setting full conc).ordConnected_times none)
      (P.originalOpenPairs_nontrivial full none)
  let : LocallyCompactSpace (V s) := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) _
  let : SigmaCompactSpace (V s) := inferInstance
  let : BorelSpace (V s) := ⟨rfl⟩
  have emb := (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) s.2
    (by decide : 4 ≠ 0)).comp (V s).isOpenEmbedding'
  obtain ⟨sw,_,smooth,zero,add,curve,height,agree,inv⟩ := geom s
  apply closedLine_product_row_of_compact_chart_covariance F Y e hind s t hst (m t p)
    (m s) emb.continuous emb.measurableEmbedding (g s) (w s) sw (φ s) smooth zero add
    curve height agree inv (mass s t hst _)
  have later := (geom t).2.2.2.2.2.2.2.1 p
  simpa only [later] using est s t hst p

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
