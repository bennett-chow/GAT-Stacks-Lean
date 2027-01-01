/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointwiseMetricGram
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartFirstJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartJointDensity
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity

/-! # First-jet limits of the actual distinguished conjugate densities -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
variable {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- A chart's genuine gradient energies converge at each point where the
scalar first jets converge. The metric comparison and inversion are intrinsic. -/
theorem ConvergenceChart.tendsto_normGradSqFun_of_spatial_derivatives
    (K : ConvergenceChart P C J) {t : ℝ} (ht : t ∈ K.lim.times) (p : K.lim.Carrier)
    (u : ∀ n, (K.chart n).Carrier → ℝ) (f : K.lim.Carrier → ℝ)
    (hu : ∀ᶠ n in atTop, MDifferentiableAt (𝓡 (K.chart n).dim) 𝓘(ℝ) (u n) (K.toCarrier n p))
    (hf : MDifferentiableAt (𝓡 K.lim.dim) 𝓘(ℝ) f p)
    (hder : ∀ v : EuclideanSpace ℝ (Fin K.lim.dim),
      let e := chartAt (EuclideanSpace ℝ (Fin K.lim.dim)) p
      Tendsto (fun n => fderiv ℝ (fun y => u n (K.toCarrier n (e.symm y))) (e p) v) atTop
        (𝓝 (fderiv ℝ (fun y => f (e.symm y)) (e p) v))) :
    Tendsto (fun n => normGradSqFun ((K.chart n).metric t) (u n) (K.toCarrier n p)) atTop
      (𝓝 (normGradSqFun (K.lim.metric t) f p)) := by
  classical
  let g := K.lim.metric t
  let gn := fun n => if h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart n).dim) ∞
      (K.toCarrier n) then localPullMetric ((K.chart n).metric t) (K.toCarrier n) h else g
  have hm : Tendsto (fun n => metricDerivNorm 0 (gn n) g g p) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [K.metric_tendsto {p} isCompact_singleton t t (by simpa using ht) 0 ε hε]
      with n hn
    obtain ⟨h,hs⟩ := hn
    have hb := hs t ⟨le_rfl,le_rfl⟩
    have hnn : 0 ≤ metricDerivNorm 0 (gn n) g g p := Real.sqrt_nonneg _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
    exact (derivNorm_le_sup isCompact_singleton le_rfl (gn n) g g (mem_singleton p)).trans_lt
      (by simpa only [gn,dite_eq_left h] using hb)
  have hi := BryantBlueprint.SphericalEnd.tendsto_chartInvGramMatrix_of_metricDerivNorm
    gn g p p (FiberBundle.mem_baseSet_trivializationAt _ _ _) hm
  have hfn : ∀ᶠ n in atTop, MDifferentiableAt (𝓡 K.lim.dim) 𝓘(ℝ) (u n ∘ K.toCarrier n) p := by
    filter_upwards [K.eventually_embedding,hu] with n hn h
    exact h.comp p (hn.2.2.contMDiff.mdifferentiableAt (by simp))
  have hres := DifferentialGeometry.Geometry.tendsto_normGradSqFun_of_chart gn g
    (fun n => u n ∘ K.toCarrier n) f p (mem_chart_source _ p) hfn hf
    (fun i j => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi i) j)) (fun i => hder _)
  apply hres.congr'
  filter_upwards [K.eventually_embedding,hu] with n hn h
  simp only [gn,dite_eq_left hn.2.2]
  exact normGradSqFun_localPull _ _ hn.2.2 _ p h

/-- Both terms of the first-order differential bracket coming from density
derivatives converge at every interior point of the limit chart. -/
theorem ConvergenceChart.tendsto_density_time_and_gradient (hS : Setting P C J H)
    (K : ConvergenceChart P C J) {t : ℝ} (ht : t ∈ interior K.lim.times) (p : K.lim.Carrier) :
    let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
    let f := pullFun K.lim id (v none)
    let u := fun n => pullFun (K.chart n) id (v (some n))
    Tendsto (fun n => deriv (fun s => u n (s,K.toCarrier n p)) t) atTop
      (𝓝 (deriv (fun s => f (s,p)) t)) ∧
    Tendsto (fun n => normGradSqFun ((K.chart n).metric t) (fun x => u n (t,x)) (K.toCarrier n p))
      atTop (𝓝 (normGradSqFun (K.lim.metric t) (fun x => f (t,x)) p)) := by
  let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
  let f := pullFun K.lim id (v none)
  let u := fun n => pullFun (K.chart n) id (v (some n))
  have hlim := K.lim.contMDiffAt_pullFun_nonterminalDensity (hS.ordConnected_times none)
    (P none).conjugate (z := (t,p)) ht
  have horig : ∀ᶠ n in atTop, ContMDiffAt (𝓘(ℝ).prod (𝓡 (K.chart n).dim)) 𝓘(ℝ) ∞
      (u n) (t,K.toCarrier n p) := K.eventually_embedding.mono fun n hn =>
    (K.chart n).contMDiffAt_pullFun_nonterminalDensity (hS.ordConnected_times (some n))
      (P (some n)).conjugate (z := (t,K.toCarrier n p)) (interior_mono hn.1 ht)
  have hF : ∀ᶠ n in atTop, ContMDiffAt (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (pullFun (K.chart n) (K.toCarrier n) (v (some n))) (t,p) := by
    filter_upwards [horig,K.eventually_embedding] with n hn hd
    exact hn.comp (t,p) (contMDiff_fst.prodMk (hd.2.2.contMDiff.comp contMDiff_snd)).contMDiffAt
  have hj := (K.nonterminalDensity_tendsto hS).tendsto_time_and_spatial_derivatives
    (x := p) ht hF hlim
  refine ⟨hj.1,K.tendsto_normGradSqFun_of_spatial_derivatives (interior_subset ht) p
    (fun n x => u n (t,x)) (fun x => f (t,x)) ?_ ?_ (fun v => hj.2 v)⟩
  · exact horig.mono fun _ h => (h.comp _ (contMDiff_const.prodMk contMDiff_id).contMDiffAt)
      |>.mdifferentiableAt (by simp)
  · exact (hlim.comp _ (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt
      (by simp)

end Bamler.MetricFlow.SmoothConvergence
