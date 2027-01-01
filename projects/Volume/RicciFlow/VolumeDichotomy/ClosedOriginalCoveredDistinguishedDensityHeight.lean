/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartDistinguishedGradientBound
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeDistinguishedPotential
/-! # Uniform height of the original distinguished density away from the pole time -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The same explicit density cap holds throughout every prescribed regular chart
family at every age above the floor. The cap precedes the chart, point and time. -/
theorem original_covered_density_le_age_floor
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) {d : ℝ} (hd : 0 < d) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full (hdim.symm ▸ conc)).ordConnected_times none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    ∀ z : CoveredRegularSpacetime R.flow A n, d ≤ 0-CoveredSpacetime.clock z →
      nonterminalDensity ord R.conjugate (CoveredRegularSpacetime.nativePoint z).val ≤
        Real.exp (-W) * (4 * Real.pi * d) ^ (-(n : ℝ)/2) := by
  intro R ord n A z age
  let hC := (P.original_strict_past_setting full (hdim.symm ▸ conc)).hConcentrated none
  have pos := (covered_distinguished_density_positive_and_joint_smooth R ord A n hC).1 z
  obtain ⟨_,⟨i,rfl⟩,hn,p,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  let φ := (K i).lim
  let t : ℝ := p.1
  let κ := nonterminalDensity ord R.conjugate (φ.toSpaceTime (p.2,⟨t,
    (interior_subset p.1.property).1⟩))
  let V : Opens φ.Carrier := ⊤
  let : SecondCountableTopology φ.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin φ.dim)) _
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) _
  let : SigmaCompactSpace V := inferInstance
  let x : V := ⟨p.2,mem_univ _⟩
  have ht : t ∈ interior φ.times := interior_mono (fun _ h => h.1) p.1.property
  have growth := P.ancient_chart_distinguished_age_gradient_bound hdim full pole conc h17 hthree
    hε good W anchor σ hσ (K i) V ht x
  let f (y : V) := -Real.log (pullFun φ id (nonterminalDensity ord R.conjugate) (t,y.val)) -
    (n : ℝ)/2 * Real.log (4*Real.pi*(0-t))-W
  change (0-t) * normGradSqFun ((φ.metric t).restrictOpen V) f x ≤ f x at growth
  change d ≤ 0-t at age
  have nonneg := (mul_nonneg (hd.le.trans age)
    (normGradSqFun_nonneg ((φ.metric t).restrictOpen V) f x)).trans growth
  dsimp only [f,SmoothConvergence.pullFun] at nonneg
  rw [dite_eq_left (interior_subset ht)] at nonneg
  change 0 ≤ -Real.log κ - (n : ℝ)/2 * Real.log (4*Real.pi*(0-t))-W at nonneg
  change 0 < κ at pos
  change κ ≤ Real.exp (-W) * (4*Real.pi*d) ^ (-(n : ℝ)/2)
  have bd : 0 < 4*Real.pi*d := mul_pos (mul_pos (by norm_num) Real.pi_pos) hd
  have order := Real.log_le_log bd (mul_le_mul_of_nonneg_left age
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le))
  rw [Real.rpow_def_of_pos bd,← Real.exp_add,← Real.log_le_iff_le_exp pos]
  nlinarith [mul_le_mul_of_nonneg_left order (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
