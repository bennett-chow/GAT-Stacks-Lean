/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhaseHeatModes
import RicciFlow.Bamler.Spacetime.TimeIndependence
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatTools
import RicciFlow.Bamler.MetricFlow.HeatFlowRestrict

/-!
# The real phase of two heat flows on a metric-flow regular chart

Regular-chart axiom (4) supplies the local classical heat equations and joint
smoothness. The heat flows may be given only on a proper time subset of the
ambient metric flow. Near an interior chart time their modulus identity
and any continuous real lift on the chosen slice imply Hessian zero.
-/
noncomputable section
open Set Filter Function Bundle Manifold Bamler MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.SmoothKernel BryantBlueprint.SphericalEnd
open scoped Topology Manifold ContDiff
namespace Bamler.MetricFlow.RegularChart
universe u
variable {I J : Set ℝ} {F : Bamler.MetricFlow.{u} I} (φ : F.RegularChart) (hJ : J ⊆ I)

/-- A uniformly bounded heat flow has the classical local heat equation and
joint smoothness on each open chart interval contained in its time domain. -/
private theorem classical_heat_on_common_interval (w : (F.restrict hJ).HeatFlow)
    (hw : ∃ B : ℝ, ∀ v y, |w.value v y| ≤ B) {l r : ℝ}
    (h₁ : Ioo l r ⊆ J) (h₂ : Ioo l r ⊆ φ.times) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ (uncurry (φ.pullback hJ w)) (Ioo l r ×ˢ univ) ∧
    ∀ s ∈ Ioo l r, ∀ y, HasDerivAt (fun q => φ.pullback hJ w q y)
      (laplacian (LeviCivita (φ.metric s)) (φ.metric s) (φ.pullback hJ w s) y) s := by
  let W : (F.restrict (h₂.trans φ.times_subset)).HeatFlow :=
    w.restrict (F.restrict hJ) h₁
  obtain ⟨B,hB⟩ := hw
  have hW (s) (y) : |W.value s y| ≤ B := hB ⟨s,h₁ s.property⟩ y
  have hleft (s : ℝ) (hs : s ∈ Ioo l r) : ∃ s' ∈ Ioo l r, s' < s := by
    obtain ⟨s',h₃,h₄⟩ := exists_between hs.1
    exact ⟨s',⟨h₃,h₄.trans hs.2⟩,h₄⟩
  have hheat := φ.heat _ h₂ ordConnected_Ioo hleft W ⟨B,hW⟩ (φ.pullback hJ w)
    (fun s hs y => φ.pullback_of_mem hJ w (h₁ hs) (h₂ hs) y)
  apply contMDiffOn_hasDerivAt_of_isHeatOn
  intro c d hcd hl hr
  exact hheat c ⟨hl,hcd.trans_lt hr⟩ d ⟨hl.trans_le hcd,hr⟩ hcd

/-- For heat flows with common exponential damping, a continuous real lift on
a slice of an actual regular chart is smooth, of squared gradient length K,
and has zero Hessian in the chart metric. -/
theorem parallel_lift_of_bounded_heat_flows (c s : (F.restrict hJ).HeatFlow)
    (hc : ∃ B : ℝ, ∀ v y, |c.value v y| ≤ B) (hs : ∃ B : ℝ, ∀ v y, |s.value v y| ≤ B)
    (K a : ℝ)
    (hmod : ∀ᵐ r : ℝ, ∀ (hr : r ∈ J) (hrφ : r ∈ φ.times) (y : φ.Carrier),
      (c.value ⟨r, hr⟩ (φ.slice ⟨r, hrφ⟩ y)) ^ 2 + (s.value ⟨r, hr⟩ (φ.slice ⟨r, hrφ⟩ y)) ^ 2 =
        Real.exp (-2 * K * (r - a)))
    {t : ℝ} (ht : t ∈ interior J) (htφ : t ∈ interior φ.times)
    (f : φ.Carrier → ℝ) (hf : Continuous f)
    (hC : ∀ y, Real.cos (f y) = Real.exp (K * (t - a)) *
      c.value ⟨t, interior_subset ht⟩ (φ.slice ⟨t, interior_subset htφ⟩ y))
    (hS : ∀ y, Real.sin (f y) = Real.exp (K * (t - a)) *
      s.value ⟨t, interior_subset ht⟩ (φ.slice ⟨t, interior_subset htφ⟩ y)) :
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ f ∧ ∀ y, normGradSqFun (φ.metric t) f y = K ∧
      ∀ v w : TangentSpace (𝓡 φ.dim) y, hessFun (φ.metric t) f y v w = 0 := by
  have hnear : interior J ∩ interior φ.times ∈ 𝓝 t :=
    (isOpen_interior.inter isOpen_interior).mem_nhds ⟨ht,htφ⟩
  obtain ⟨l,r,htI,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  have h₁ : Ioo l r ⊆ J := fun q hq => interior_subset (hsub hq).1
  have h₂ : Ioo l r ⊆ φ.times := fun q hq => interior_subset (hsub hq).2
  obtain ⟨hcs,hcp⟩ := φ.classical_heat_on_common_interval hJ c hc h₁ h₂
  obtain ⟨hss,hsp⟩ := φ.classical_heat_on_common_interval hJ s hs h₁ h₂
  refine parallel_lift_of_heat_modes φ.isRicciFlowOn isOpen_Ioo (fun q hq => (hsub hq).2)
    K a hcs hss hcp hsp ?_ htI hf ?_ ?_
  · intro q hq y
    let m := fun u => (φ.pullback hJ c u y)^2 + (φ.pullback hJ s u y)^2
    let d := fun u => Real.exp (-2*K*(u-a))
    have hm : m =ᵐ[volume.restrict (Ioo l r)] d := by
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      filter_upwards [hmod] with u hu hI
      dsimp only [m,d]
      rw [φ.pullback_of_mem hJ c (h₁ hI) (h₂ hI),φ.pullback_of_mem hJ s (h₁ hI) (h₂ hI)]
      exact hu (h₁ hI) (h₂ hI) y
    have hc' : ContinuousOn m (Ioo l r) := fun u hu =>
      (((hcp u hu y).continuousAt.pow 2).add ((hsp u hu y).continuousAt.pow 2)).continuousWithinAt
    have hd : Continuous d := Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))
    exact Measure.eqOn_Ioo_of_ae_eq volume hm hc' hd.continuousOn hq
  · simpa only [φ.pullback_of_mem hJ c (h₁ htI) (h₂ htI)] using hC
  · simpa only [φ.pullback_of_mem hJ s (h₁ htI) (h₂ htI)] using hS

end Bamler.MetricFlow.RegularChart
