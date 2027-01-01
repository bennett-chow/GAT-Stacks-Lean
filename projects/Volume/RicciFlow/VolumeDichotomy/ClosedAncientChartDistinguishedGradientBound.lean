/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartDistinguishedTransport
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeClockEverywhere
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # The gradient bound for the actual distinguished potential at every chart age -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Every prescribed regular chart satisfies the sharp age-weighted gradient bound
for its actual potential with the closed-source Nash anchor. This controls the spatial
speed of the physical characteristic on each bounded potential sublevel. -/
theorem ancient_chart_distinguished_age_gradient_bound
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ} (ht : t ∈ interior K.lim.times)
    (x : V) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full (hdim.symm ▸ conc)).ordConnected_times none
    let k := pullFun K.lim id (nonterminalDensity ord R.conjugate)
    let F (y : V) := -Real.log (k (t,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W
    (0-t) * normGradSqFun ((K.lim.metric t).restrictOpen V) F x ≤ F x := by
  intro R ord k F
  have H : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) :=
    hdim.symm ▸ conc
  let g := (K.lim.metric t).restrictOpen V
  let f (r : ℝ) (y : V) := -Real.log (k (r,y.val)) -
    (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r))
  have law := P.ancient_chart_distinguished_potential_hasDerivAt full H hε good σ mono K V ht x
  change HasDerivAt (fun q => f q x) (normGradSqFun g (f t) x) t at law
  have sf := (P.ancient_chart_distinguished_gradient_soliton full H hε good σ mono K V ht).choose
  have idGrad : normGradSqFun g F x = normGradSqFun g (f t) x :=
    normGradSqFun_sub_const g (sf.mdifferentiableAt (by simp)) W
  obtain ⟨v,sign,der⟩ := P.native_clock_derivative_nonpositive_everywhere hdim full pole conc
    h17 hthree hε good W anchor K.lim t x.val ht
  change HasDerivAt (fun q => (0-q)*(f q x-W)) v t at der
  have eq := (((hasDerivAt_id t).const_sub 0).fun_mul (law.sub_const W)).unique der
  change (0-t) * normGradSqFun g F x ≤ f t x-W
  rw [idGrad]
  dsimp only [id_eq] at eq
  linarith

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
