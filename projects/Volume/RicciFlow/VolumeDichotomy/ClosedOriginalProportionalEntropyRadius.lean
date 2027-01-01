/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRegularAnchorAtProportionalAge
import RicciFlow.VolumeDichotomy.ClosedOriginalChartRadiusFromActualEntropy

/-! # A radius floor along points preserving the pointed entropy at proportional ages -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

/-- Starting at any regular chart pole, choose a fraction of its time to the singularity.
At every chart pole preserving the pointed entropy at that fraction, the original row
radius has one positive floor on each band bounded away from the singular time. -/
theorem original_uniform_radius_at_poles_preserving_proportional_entropy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (φ : (P.originalOpenPairs none).flow.RegularChart) (p : φ.Carrier) (t : φ.times)
    (ht : (t : ℝ) ∈ φ.openTimes) {δ : ℝ} (pos : 0 < δ) :
    let F := (P.originalOpenPairs none).flow
    let base := P.originalOpenPoint none (φ.toSpaceTime (p,t))
    ∃ θ ∈ Ioo 0 δ, ∃ earlier : (1+θ)*(t : ℝ) < t, ∀ b : ℝ, b < 0 →
      ∃ l : ℝ, 0 < l ∧ ∀ (σ : ℕ → ℕ), StrictMono σ →
        let C := ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
          (P.originalOpenComparison.reindex (Option.map σ)) ∅
        ∀ {ι : Type*} (K : ι → C) (ψ : C) (y : ψ.lim.Carrier) (v : ψ.lim.times),
          (v : ℝ) ≤ b → ∀ (s : (P.originalOpenPairs none).times), (s : ℝ) = (1+θ)*(v : ℝ) →
          ∀ before : (s : ℝ) < v, let z := ψ.lim.toSpaceTime (y,v)
          F.kernel s z.time before.le z.point (⋃ i : {i // s.val ∈ interior (K i).lim.times},
            range ((K i.val).lim.slice ⟨s,interior_subset i.property⟩)) = 1 →
          ambientPointedNashBefore Q full base ⟨(1+θ)*(t : ℝ),earlier⟩ ≤
            ambientPointedNashBefore Q full (P.originalOpenPoint none z) ⟨s,before⟩ →
          ENNReal.ofReal l < P.originalAncientChartRadius σ ψ v y := by
  intro F base
  obtain ⟨ε,ep,radius⟩ := exists_original_chart_radius_floor_of_actual_potential_mean E N
  obtain ⟨θ,band,earlier,high⟩ := P.original_regular_anchor_proportional_nash
    dim full pole conc h17 hthree φ p t ht pos ep
  refine ⟨θ,band,earlier,?_⟩
  intro b bp
  let m := ε * (Real.sqrt (θ * (-b)) / 2)
  have mp : 0 < m := mul_pos ep (half_pos (Real.sqrt_pos.mpr (mul_pos band.1 (neg_pos.mpr bp))))
  refine ⟨m/2,half_pos mp,?_⟩
  intro σ mono C ι K ψ y v vb s scaled before z mass preserves
  have enough := high.trans preserves
  rw [P.original_ambient_nash_eq_open_mean full z s before] at enough
  have hd : (Module.finrank ℝ E : ℝ) / 2 = 2 := by rw [dim]; norm_num
  have lower := radius P full (dim.symm ▸ conc) pole σ mono K s ψ y v before mass (by
    change -ε / 2 ≤ (∫ w, -Real.log (F.regularPartHeatKernel z ⟨s,w⟩) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*((v : ℝ)-(s : ℝ)))
      ∂F.kernel s z.time before.le z.point) - (Module.finrank ℝ E : ℝ)/2
    rw [hd]
    exact enough)
  have age : θ * (-b) ≤ (v : ℝ) - s := by
    rw [scaled]
    nlinarith [mul_nonneg band.1.le (sub_nonneg.mpr vb)]
  exact ((ENNReal.ofReal_lt_ofReal_iff mp).mpr (half_lt_self mp)).trans_le
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt age) zero_le_two) ep.le)).trans lower)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
