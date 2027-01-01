/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartFirstOrderBracket
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartGradientConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartRegularDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartScalarConvergence

/-! # Convergence of the intrinsic Perelman differential bracket in actual regular charts -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow
open SmoothConvergence
universe u v

/-- Perelman's actual scalar differential bracket of the normalized distinguished
density in a single regular chart, at positive backward scale. -/
def RegularChart.distinguishedBracket {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (hI : P.times.OrdConnected) (φ : P.flow.RegularChart) (t τ : ℝ) (p : φ.Carrier) : ℝ :=
  let V := fun x => pullFun φ id (nonterminalDensity hI P.conjugate) (t,x)
  perelmanDifferentialBracket (φ.metric t) τ (perelmanPotential φ.dim τ V) p

private def scalarExpression (n : ℕ) (τ v dt grad R : ℝ) :=
  τ * ((v ^ 2)⁻¹ * grad - R + 2 * dt / v) +
    (-Real.log v - (n : ℝ)/2 * Real.log (4 * Real.pi * τ)) - (n : ℝ)

private theorem bracket_formula {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (hI : P.times.OrdConnected) (φ : P.flow.RegularChart) {t τ : ℝ}
    (ht : t ∈ interior φ.times) (hτ : 0 < τ) (p : φ.Carrier) :
    let v := pullFun φ id (nonterminalDensity hI P.conjugate)
    φ.distinguishedBracket P hI t τ p = scalarExpression φ.dim τ (v (t,p))
      (deriv (fun s => v (s,p)) t) (normGradSqFun (φ.metric t) (fun x => v (t,x)) p)
      (metricScalarAt (φ.metric t) p) := by
  let v := pullFun φ id (nonterminalDensity hI P.conjugate)
  let f := perelmanPotential φ.dim τ (fun x => v (t,x))
  obtain ⟨a,b,ha,hcd⟩ := φ.exists_isConjugateHeatOn_pullFun_nonterminalDensity hI P.conjugate ht
  have hu := hcd.sliceSmooth t (Ioo_subset_Icc_self ha)
  have hp (y : φ.Carrier) : 0 < v (t,y) := φ.pullFun_nonterminalDensity_pos P hI ht
  have he := φ.differentialBracket_eq_firstOrder hI P.conjugate ht hτ hp p
  have hg : normGradSqFun (φ.metric t) f p =
      (v (t,p) ^ 2)⁻¹ * normGradSqFun (φ.metric t) (fun y => v (t,y)) p :=
    potential_grad_sq (φ.metric t) φ.dim hu hp hτ p
  have hf : f p = -Real.log (v (t,p)) - (φ.dim : ℝ)/2 * Real.log (4 * Real.pi * τ) :=
    congrFun (perelmanPotential_eq_neg_log (n := φ.dim) hτ hp) p
  change perelmanDifferentialBracket (φ.metric t) τ f p = _
  calc
    _ = τ * (normGradSqFun (φ.metric t) f p - _ + _) + f p - (φ.dim : ℝ) := he
    _ = _ := by rw [hg,hf]; rfl

namespace SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- The dimensions on a nonempty chart agree eventually by the differential
isomorphism of the smooth comparison maps. -/
theorem ConvergenceChart.eventually_dim_eq (K : ConvergenceChart P C J) (p : K.lim.Carrier) :
    ∀ᶠ n in atTop, (K.chart n).dim = K.lim.dim := by
  filter_upwards [K.eventually_embedding] with n hn
  have hd := (hn.2.2.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (K.chart n).dim)) at hd
  simpa only [finrank_euclideanSpace_fin] using hd.symm

/-- The full differential bracket of the distinguished conjugate probability
converges pointwise at every interior point of every actual convergence chart. -/
theorem ConvergenceChart.tendsto_distinguishedBracket (hS : Setting P C J H)
    (K : ConvergenceChart P C J) {t τ : ℝ} (ht : t ∈ interior K.lim.times) (hτ : 0 < τ)
    (p : K.lim.Carrier) :
    Tendsto (fun n => (K.chart n).distinguishedBracket (P (some n)) (hS.ordConnected_times _)
        t τ (K.toCarrier n p)) atTop
      (𝓝 (K.lim.distinguishedBracket (P none) (hS.ordConnected_times _) t τ p)) := by
  let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
  let V := fun n => pullFun (K.chart n) id (v (some n))
  let f := pullFun K.lim id (v none)
  have hv : Tendsto (fun n => V n (t,K.toCarrier n p)) atTop (𝓝 (f (t,p))) :=
    (K.nonterminalDensity_tendsto hS).1.tendsto_at (a := (t,p)) ht
  have hpos : 0 < f (t,p) := K.lim.pullFun_nonterminalDensity_pos (P none)
    (hS.ordConnected_times _) ht
  obtain ⟨hd,hg⟩ := K.tendsto_density_time_and_gradient hS ht p
  have hR := (K.tendstoUniformlyOn_metricScalarAt (interior_subset ht)
    (isCompact_singleton (x := p))).tendsto_at (mem_singleton p)
  rw [bracket_formula (P none) (hS.ordConnected_times _) K.lim ht hτ p]
  have he : ∀ᶠ n in atTop, (K.chart n).distinguishedBracket (P (some n))
      (hS.ordConnected_times _) t τ (K.toCarrier n p) =
      scalarExpression K.lim.dim τ (V n (t,K.toCarrier n p))
        (deriv (fun s => V n (s,K.toCarrier n p)) t)
        (normGradSqFun ((K.chart n).metric t) (fun x => V n (t,x)) (K.toCarrier n p))
        (metricScalarAt ((K.chart n).metric t) (K.toCarrier n p)) := by
    filter_upwards [K.eventually_embedding,K.eventually_dim_eq p] with n hn hm
    refine (bracket_formula _ _ _ (interior_mono hn.1 ht) hτ _).trans ?_
    exact congrArg (fun d => scalarExpression d τ _ _ _ _) hm
  apply Tendsto.congr' (he.mono fun _ h => h.symm)
  have hlog := (Real.continuousAt_log hpos.ne').tendsto.comp hv
  have hnorm := ((hv.pow 2).inv₀ (pow_ne_zero _ hpos.ne')).mul hg
  have hrate := ((tendsto_const_nhds (x := (2 : ℝ))).mul hd).div hv hpos.ne'
  have hsum := ((tendsto_const_nhds (x := τ)).mul ((hnorm.sub hR).add hrate))
  exact (hsum.add (hlog.neg.sub tendsto_const_nhds)).sub tendsto_const_nhds

end SmoothConvergence
end Bamler.MetricFlow
