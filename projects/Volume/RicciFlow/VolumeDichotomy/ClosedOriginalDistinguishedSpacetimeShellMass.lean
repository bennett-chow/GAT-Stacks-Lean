/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredOpenMassPacking
import RicciFlow.VolumeDichotomy.ClosedSelectedAtlasSpacetimeRadiusPacking
/-! # Integrated weighted radius-shell mass for the original distinguished laws -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal
open Topology MeasureTheory DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- An open physical test on a bounded potential sublevel with positive radius below
the comparison cutoff has integrated distinguished mass of order r³√r. Every slice
law is the pushforward of the actual original kernel on the given atlas. -/
theorem original_covered_distinguished_spacetime_shell_mass
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
    (p : Q.flow.Slice ⟨0,full.ge (mem_Iic.mpr le_rfl)⟩) (ageMax cap : ℝ) {d : ℝ} (hd : 0 < d) :
    let R := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let data := P.original_strict_past_setting full (hdim.symm ▸ conc)
    let F := coveredDistinguishedPotential R (data.ordConnected_times none) A n W
    ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∀ (T : Set ℝ), MeasurableSet T → T ⊆ Icc (0-ageMax) (0-d) →
      ∀ (ρ : R.flow.SpaceTime → ℝ≥0∞),
        (∀ j (y : (K j).lim.Carrier) t, ρ ((K j).lim.toSpaceTime (y,t)) =
          P.originalAncientChartRadius σ (K j) t y) →
      ∀ (U : Set X), IsOpen U → (∀ x ∈ U, CoveredSpacetime.clock x ∈ T →
        ρ (CoveredRegularSpacetime.nativePoint x).val ∈ Ioo 0 ((c*r : ℝ≥0) : ℝ≥0∞) ∧ F x ≤ cap) →
      ∀ ν : ℝ → Measure X, (∀ t ∈ T, ∃ ht : t ∈ R.times,
        let V := P.originalAtlasSliceDomain σ K t n
        let μ : Measure _ := R.conjugate.probability ⟨t,ht⟩
        let native (x : V) := SliceManifold.toSlice (F := R.flow) ht x.val
        ∃ e : V → X, IsClosedEmbedding e ∧
          (∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : R.flow.regularPart)) ∧
          (μ.comap native).map e = ν t) →
        (∫⁻ t in T, ν t U) ≤ ENNReal.ofReal (B * (r : ℝ)^3 * Real.sqrt r) := by
  intro R n A X data F
  let reg := regularSpacetime (P := P.originalOpenPairs) data.ordConnected_times
    (P.originalOpenPairs_nontrivial full) data.regularPartsCompatible' none
  let M := Real.exp (-W) * (4 * Real.pi * d) ^ (-(n : ℝ)/2)
  have positiveM : 0 < M := mul_pos (Real.exp_pos _)
    (Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hd) _)
  obtain ⟨B,hB,c,hc,pack⟩ := P.original_selected_potential_sublevel_spacetime_radius_packing
    full (hdim.symm ▸ conc) hdim pole h17 hthree σ hσ stable K p ageMax (cap + W)
  refine ⟨M * B,mul_pos positiveM hB,c,hc,?_⟩
  intro r hr small T meas inside ρ idρ U op active ν laws
  let S (t : ℝ) := CoveredRegularSpacetime.nativePoint '' (U ∩ {x | CoveredSpacetime.clock x = t})
  have ordinary := pack r hr small T meas (fun t ht =>
    ⟨(inside ht).1,(inside ht).2.trans_lt (sub_lt_self 0 hd)⟩) S (by
    rintro t ht z ⟨x,⟨hx,clock⟩,rfl⟩
    have bounds := active x hx (clock.symm ▸ ht)
    obtain ⟨_,⟨j,rfl⟩,hn,q,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime x
    let φ := (K j).lim
    have time : (q.1 : ℝ) = t := clock
    subst t
    have admissible : (q.1 : ℝ) ∈ interior φ.times :=
      interior_mono (fun _ h => h.1) q.1.property
    refine ⟨j,q.2,admissible,rfl,?_,?_⟩
    · let atTime : φ.times := ⟨q.1,interior_subset admissible⟩
      exact (congrArg (fun z : ℝ≥0∞ => z ∈ Ioo 0 ((c*r : ℝ≥0) : ℝ≥0∞))
        (idρ j q.2 atTime)).mp bounds.1
    · apply sub_le_iff_le_add.mp
      exact bounds.2)
  calc
    _ ≤ ∫⁻ t in T, ENNReal.ofReal M * reg.sliceVolume t (S t) := by
      apply setLIntegral_mono' meas
      intro t ht
      obtain ⟨admit,e,closed,point,equation⟩ := laws t ht
      rw [← equation]
      exact P.original_covered_open_mass_le_slice_packing hdim full pole conc h17 hthree
        hε good W anchor σ hσ K hd ⟨t,admit⟩ (by linarith [(inside ht).2]) e closed point U op
    _ = ENNReal.ofReal M * ∫⁻ t in T, reg.sliceVolume t (S t) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (B * (r : ℝ)^3 * Real.sqrt r) :=
      mul_le_mul_right ordinary _
    _ = _ := by rw [← ENNReal.ofReal_mul positiveM.le]; congr 1; ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
