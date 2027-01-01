/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSignedDefectLimit
import RicciFlow.VolumeDichotomy.ClosedChartSignedHeatRigidity
import RicciFlow.VolumeDichotomy.ClosedChartPullbackFixedTime
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowVanishingEnergy
import RicciFlow.VolumeDichotomy.ClosedStrongLineStageCoordinate

/-! # Vanishing closed energies give rigidity of a signed heat limit on its chart -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator Function
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

attribute [local instance] borelOf

variable {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 750000 in
-- Use the original closed measures and the same extraction for both spatial defects.
/-- Vanishing original closed-row energies imply pointwise unit gradient,
vanishing Hessian and stationarity of the signed heat limit. -/
theorem original_window_signed_rigidity_of_closed_energies {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W]
    {l₀ r₀ l r : ℝ} (hl : l ∈ Ioo l₀ r₀) (hr : r ∈ Ioo l₀ r₀) (hlr : l < r)
    (hwide : Ioo l₀ r₀ ⊆ K.lim.times) (f : ℕ → ℝ → N → ℝ)
    (hf : ∀ᶠ i in atTop, IsHeatOn (RealTimeInterval.closed l₀ r₀ (hl.1.trans hl.2).le)
      (leviCivitaFamily (P.metric (σ i))) (f i))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (u : ℝ × K.lim.Carrier → ℝ) :
    let F i := pullFun (K.chart i) (K.toCarrier i) (fun z => f i z.time z.point.val)
    let D := Ioo l r ×ˢ (W : Set K.lim.Carrier)
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))))
    ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ u D →
    (∀ c : OpenPartialHomeomorph (ℝ × K.lim.Carrier) (ℝ × V),
      ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ).prod (𝓡 K.lim.dim)) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
          (fun n z => F (τ n) (c.symm z)) (fun z => u (c.symm z))) →
    (∀ t ∈ Ioo l r, ∀ x : W, let m := (K.lim.metric t).restrictOpen W
      HasDerivAt (fun q => u (q,x.val))
        (laplacian (LeviCivita m) m (fun z : W => u (t,z.val)) x) t) →
    ∀ {l₁ r₁ : ℝ}, r₁ < h → Ioo l r ⊆ Icc l₁ r₁ →
      let src (i : ℕ) := P.metric (σ (τ i))
      let row (i : ℕ) := f (τ i)
      let gram i t x := |normGradSqFun (src i t) (row i t) x - 1|
      let hess i t x := normSq0S (src i t) x 2 (hessTensorAt (src i t) (row i t) x)
      (∀ᶠ i in atTop, ContinuousOn (uncurry (gram i)) (Icc l₁ r₁ ×ˢ univ) ∧
        ContinuousOn (uncurry (hess i)) (Icc l₁ r₁ ×ˢ univ)) →
      Tendsto (fun i => ∫⁻ t in Icc l₁ r₁, ∫⁻ x, ENNReal.ofReal (gram i t x)
        ∂P.sliceKernel t (σ (τ i))) atTop (𝓝 0) →
      Tendsto (fun i => ∫⁻ t in Icc l₁ r₁, ∫⁻ x, ENNReal.ofReal (hess i t x)
        ∂P.sliceKernel t (σ (τ i))) atTop (𝓝 0) →
      ∀ t ∈ Ioo l r, ∀ x : W, let m := (K.lim.metric t).restrictOpen W
        let v (p : W) := u (t,p.val)
        normGradSqFun m v x = 1 ∧ hessTensorAt m v x = 0 ∧
          HasDerivAt (fun q => u (q,x.val)) 0 t := by
  intro F D V hv hjets hheat l₁ r₁ hlate within src row gram hess hc hzG hzB
  have hj := P.original_window_signed_heat_defects_converge hbh htimes σ hσ K W
    hl hr hlr hwide f hf τ hτ u hv hjets
  have wide : Icc l r ⊆ Ioo l₀ r₀ := fun _ h => ⟨hl.1.trans_le h.1, h.2.trans_lt hr.2⟩
  have hin : Icc l r ⊆ K.lim.times := wide.trans hwide
  have hK := Ioo_subset_Icc_self.trans hin
  let m (t : ℝ) := (K.lim.metric t).restrictOpen W
  let us (t : ℝ) (x : W) := u (t,x.val)
  let G (t : ℝ) (x : W) := |normGradSqFun (m t) (us t) x - 1|
  let B (t : ℝ) (x : W) := normSq0S (m t) x 2 (hessTensorAt (m t) (us t) x)
  obtain ⟨hG,hB⟩ := closedChart_signed_spatial_defects_continuous K.lim W hlr hin u hv
  have zG := P.original_window_defect_eq_zero hbh htimes σ hσ K W τ hτ hlate isOpen_Ioo within hK
    gram (fun _ _ _ => abs_nonneg _) (hc.mono fun _ h => h.1) G hG
    (fun t ht x => ((hj t ht x).1).congr fun i =>
      closedChart_pullFun_freeze_time (K.chart (τ i)) (K.toCarrier (τ i))
        (fun q z => gram i q z.point.val) t x.val) hzG
  have zB := P.original_window_defect_eq_zero hbh htimes σ hσ K W τ hτ hlate isOpen_Ioo within hK
    hess (fun i t x => normSq0S_nonneg (src i t) x 2 _) (hc.mono fun _ h => h.2)
    B hB (fun t ht x => ((hj t ht x).2).congr fun i =>
      closedChart_pullFun_freeze_time (K.chart (τ i)) (K.toCarrier (τ i))
        (fun q z => hess i q z.point.val) t x.val) hzB
  intro t ht x
  have hH := (normSq0S_eq_zero_iff _ _ _ _).mp (zB t ht x)
  refine ⟨sub_eq_zero.mp (abs_eq_zero.mp (zG t ht x)), hH, ?_⟩
  exact closedChart_caloric_deriv_eq_zero_of_hess K.lim W ht u hv x hH (hheat t ht x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
