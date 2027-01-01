/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessOriginalFloor
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessOriginalGeometry
import RicciFlow.Bamler.MetricFlow.ParabolicStageExists

/-! # Actual parabolic stages from original supported Ricci flows

Original Nash and curvature-radius bounds give a uniform volume floor before
centers are chosen. The actual full terminal support flows supply the source
geometry. Within-convergence admits a positive future window below the terminal
time, and the existing local compactness theorem constructs a parabolic stage
whose radius exceeds the target radius. This is an input producer for Bamler III,
`Lem_tdrrm_h`; identification with the limiting regular neighborhood is separate.
-/

set_option autoImplicit false
noncomputable section
universe u v
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Bamler.Structure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.SmoothFlow
open MetricFlow MetricFlow.SmoothConvergence

/-- Original source bounds construct an actual stage with radius `3ρ/2` and an
explicit positive source-ball floor at `ρ/8`. The floor is fixed before the
setting and all centers. All geometry stays in the full terminal support pair. -/
theorem exists_parabolicStage_of_originalSupport
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {a₀ T τ₀ ρ Y : ℝ} (A TmP δ : ℝ≥0) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    (hslab : ∀ᶠ k in atTop, Icc a₀ T ⊆ (D k).carrier)
    (hwait : a₀ ≤ T - TmP - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a₀ ≤ T - τ₀)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : T ∈ Iinf) :
    let η := min ((ρ / 8) / (2 * n)) (Real.sqrt δ)
    let B := waitingTransportNashBudget n Y (A / NNReal.sqrt δ) (TmP / δ)
    let α := noncollapseVolumeConstant n * Real.exp (-B) * η ^ n
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    0 < α ∧ ∀ {A₀ : Set ℝ} (C : Correspondence.{u, v} (fun o => (P o).flow) A₀)
      (J : Set ℝ) {H : ℝ≥0} (_ : Setting P C J H)
      (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hc : RegularPartsCompatible P)
      (xInf : (P none).flow.SpaceTime) (xs : ∀ k, (P (some k)).flow.SpaceTime),
      (xInf.time : ℝ) < T →
      C.PointConvergesWithin (fun o => (extend xInf xs o).time)
        (fun o => (extend xInf xs o).point) J →
      (∀ᶠ k in atTop, ENNReal.ofReal (2 * ρ) <
        curvatureRadius (Q k) (xs k).point.val (xs k).time) →
      (∀ᶠ k in atTop, ∃ hb : T - TmP ∈ (D k).carrier,
        (⟨(xs k).time, (xs k).point.val⟩ :
          (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
        (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
          ⟨⟨T, (hT k).1⟩, pole k⟩ A TmP 0 hb) →
      let Tp := min ((2 * ρ) ^ 2) ((T - xInf.time) / 2)
      0 < Tp ∧ ∃ a : ℝ, -((2 * ρ) ^ 2) < a ∧ a < 0 ∧
        (∃ s ∈ Iinf, s < (xInf.time : ℝ) + a) ∧
        ∃ St : ParabolicStage hI hIn hc xs (2 * ρ) ((2 * ρ) ^ 2) Tp a (Tp / 2) (3 * ρ / 2),
          ∀ᶠ k in atTop, ENNReal.ofReal α ≤
            regularBallVolume hI hIn hc (some (St.sub k)) (xs (St.sub k)) (ρ / 8) := by
  intro η B α sources domains P
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hη : 0 < η := lt_min (div_pos (by positivity) (by positivity))
    (Real.sqrt_pos.mpr (show (0 : ℝ) < δ from hδ))
  have hα : 0 < α := mul_pos
    (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _)) (pow_pos hη n)
  refine ⟨hα, ?_⟩
  intro A₀ C J H hS hI hIn hc xInf xs hx hconv hradius hmem Tp
  have hTp : 0 < Tp := lt_min (by positivity) (by linarith)
  have hTpR : Tp ≤ (2 * ρ) ^ 2 := min_le_left _ _
  have hTpT : Tp ≤ (T - xInf.time) / 2 := min_le_right _ _
  have htimes : Tendsto (fun k => ((xs k).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff C _ _ J).mp hconv).1
  have hfuture : ∀ᶠ k in atTop, ((xs k).time : ℝ) < T ∧ ((xs k).time : ℝ) + Tp ≤ T := by
    filter_upwards [htimes.eventually (eventually_lt_nhds
      (show (xInf.time : ℝ) < T - Tp by linarith))] with k hk
    exact ⟨by linarith, by linarith⟩
  have hall : ∀ᶠ k in atTop, ∃ hq : xs k ∈ (P (some k)).flow.regularPart,
      (regularSpacetime hI hIn hc (some k)).IsOpenUnscathed
        ⟨xs k, hq⟩ (2 * ρ) ((2 * ρ) ^ 2) Tp ∧
      (regularSpacetime hI hIn hc (some k)).RmBoundedOn
        ((regularSpacetime hI hIn hc (some k)).openParabolicNbhd
          ⟨xs k, hq⟩ (2 * ρ) ((2 * ρ) ^ 2) Tp) (((2 * ρ) ^ 2)⁻¹) ∧
      ENNReal.ofReal α ≤ regularBallVolume hI hIn hc (some k) (xs k) (ρ / 8) := by
    filter_upwards [hslab, hN, hradius, hmem, hfuture] with k hsl hkN hkR hkm hkf
    obtain ⟨hq, hu, hRm⟩ := originalSupport_geometry_of_lt_curvatureRadius
      (Q k) (hi k) (hleft k) (hf k) (hK k) (hT k) (pole k)
      (hIn (some k)) (hc (some k)) (xs k) hkf.1 (2 * ρ) ((2 * ρ) ^ 2) Tp
      (by positivity) le_rfl hTpR hkf.2 hkR
    obtain ⟨-, qt, hqt, hfloor⟩ :=
      exists_terminalPoint_sliceVolume_ball_ge_uniform_of_originalSupport
        (Q k) (hi k) (hreg k) (hleft k) (hf k) (hK k) ⟨T, (hT k).1⟩ (hT k)
        A TmP δ hδ (by positivity : 0 < ρ / 8) hsl hwait hτ hpast (pole k) hkN
    have hmem' : (xs k) ∈ (sources k).flow.parabolicNeighborhood
        ⟨⟨T, (hT k).1⟩, qt⟩ A TmP 0
        (hsl ⟨by linarith only [hwait, δ.coe_nonneg], sub_le_self _ TmP.coe_nonneg⟩) := by
      apply (MetricFlowPair.mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k)) _ _ _ _ _ _).mpr
      obtain ⟨hb, hm⟩ := hkm
      rw [hqt]
      exact hm
    have hsmall : ENNReal.ofReal (ρ / 8) < curvatureRadius (Q k) (xs k).point.val (xs k).time :=
      (ENNReal.ofReal_le_ofReal (by linarith : ρ / 8 ≤ 2 * ρ)).trans_lt hkR
    refine ⟨hq, hu, hRm, ?_⟩
    rw [regularBallVolume, dite_eq_left hq]
    exact hfloor (hIn (some k)) (hc (some k)) ⟨xs k, hq⟩ hkf.1 hmem' hsmall
  have hlarge : ∀ᶠ k in atTop, ∃ hq : xs k ∈ (P (some k)).flow.regularPart,
      (regularSpacetime hI hIn hc (some k)).IsOpenUnscathed
        ⟨xs k, hq⟩ (2 * ρ) ((2 * ρ) ^ 2) Tp ∧
      (regularSpacetime hI hIn hc (some k)).RmBoundedOn
        ((regularSpacetime hI hIn hc (some k)).openParabolicNbhd
          ⟨xs k, hq⟩ (2 * ρ) ((2 * ρ) ^ 2) Tp) (((2 * ρ) ^ 2)⁻¹) ∧
      ENNReal.ofReal α ≤ regularBallVolume hI hIn hc (some k) (xs k) (2 * ρ) := by
    filter_upwards [hall] with k hk
    obtain ⟨hq, hu, hRm, hv⟩ := hk
    refine ⟨hq, hu, hRm, hv.trans ?_⟩
    simp only [regularBallVolume, dite_eq_left hq]
    exact RicciFlowSpacetime.sliceVolume_mono
      ((regularSpacetime hI hIn hc (some k)).sliceBall_mono _
        (by linarith : ρ / 8 ≤ 2 * ρ))
  obtain ⟨s, hs, hst⟩ := hS.leftOpen none xInf.time ((P none).subset xInf.time.2)
  obtain ⟨a, ha, ha0⟩ := exists_between
    (show max (-((2 * ρ) ^ 2)) (s - xInf.time) < 0 from
      max_lt (neg_lt_zero.mpr (pow_pos (by positivity : 0 < 2 * ρ) 2)) (sub_neg.mpr hst))
  have hma : -((2 * ρ) ^ 2) < a := (le_max_left _ _).trans_lt ha
  have hsa : s < (xInf.time : ℝ) + a := by
    have := (le_max_right (-((2 * ρ) ^ 2)) (s - xInf.time)).trans_lt ha
    linarith
  have htop : ∃ z ∈ Iinf, (xInf.time : ℝ) + Tp / 2 < z := ⟨T, hTInf, by linarith⟩
  obtain ⟨St⟩ := exists_parabolicStage hS hI hIn hc xInf xs hconv
    (by positivity : 0 < 2 * ρ) hα hlarge hma ha0 (half_pos hTp) (half_lt_self hTp)
    ⟨s, hs, hsa⟩ htop (by positivity : 0 < 3 * ρ / 2) (by linarith : 3 * ρ / 2 < 2 * ρ)
  refine ⟨hTp, a, hma, ha0, ⟨s, hs, hsa⟩, St, ?_⟩
  filter_upwards [St.strictMono_sub.tendsto_atTop.eventually hall] with k hk
  exact hk.choose_spec.2.2

end Bamler.SmoothFlow
