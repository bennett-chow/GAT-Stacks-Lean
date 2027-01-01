/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessOriginalStage
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessLimitLowerVolume
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionBasic

/-! # A uniform actual limit-ball floor from original Ricci flows

Original Nash, P-star and curvature-radius bounds construct an actual parabolic
stage with source-ball floor at radius ρ/8. The stage's radius 3ρ/2 leaves room
for the limiting radius-ρ ball. Shrink the positive time margins of the actual
regular smooth neighborhood to the stage interval, then transfer the source
floor. Its explicit H-dependent lower constant is fixed before all centers.
-/

set_option autoImplicit false
noncomputable section
universe u v
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure

/-- Original source data and an actual regular smooth limit neighborhood give
one explicit positive lower bound for every eligible limiting radius-ρ ball.
The stage and its lower-volume premise are constructed; only the original
geometric inputs and the actual target neighborhood are assumed. -/
theorem sliceVolume_ball_ge_uniform_of_original_sequence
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
      (hc : RegularPartsCompatible P),
      let β := α / (2 : ℝ) ^ ⌊(H : ℝ) / 4⌋₊
      0 < β ∧ ∀ (xInf : (P none).flow.SpaceTime)
        (xs : ∀ k, (P (some k)).flow.SpaceTime),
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
        ∀ (hx : xInf ∈ (P none).flow.regularPart) (τm τp : ℝ),
          0 < τm → 0 < τp →
          (regularSpacetime hI hIn hc none).IsOpenUnscathed ⟨xInf, hx⟩ ρ τm τp →
          Subtype.val '' (regularSpacetime hI hIn hc none).openParabolicNbhd
            ⟨xInf, hx⟩ ρ τm τp ⊆ smoothSet C J hI hIn hc →
          ENNReal.ofReal β ≤ (regularSpacetime hI hIn hc none).sliceVolume xInf.time
            ((regularSpacetime hI hIn hc none).sliceBall ⟨xInf, hx⟩ ρ) := by
  intro η B α sources domains P
  obtain ⟨hα, hstage⟩ := exists_parabolicStage_of_originalSupport
    Q hi hreg hleft hf hK A TmP δ hδ hρ hT pole hslab hwait hτ hpast hN Pinf hTInf
  refine ⟨hα, ?_⟩
  intro A₀ C J H hS hI hIn hc β
  refine ⟨div_pos hα (by positivity), ?_⟩
  intro xInf xs htime hconv hradius hmem hx τm τp hm hp hU hR
  let Tp := min ((2 * ρ) ^ 2) ((T - xInf.time) / 2)
  obtain ⟨hTp, a, -, ha0, hbot, St, hvolume⟩ :=
    hstage C J hS hI hIn hc xInf xs htime hconv hradius hmem
  let sm := min τm (-a)
  let sp := min τp (Tp / 2)
  have hsm : 0 < sm := lt_min hm (neg_pos.mpr ha0)
  have hsp : 0 < sp := lt_min hp (half_pos hTp)
  have ham : a ≤ -sm := by
    have h := min_le_right τm (-a)
    dsimp only [sm]
    linarith
  have hbp : sp ≤ Tp / 2 := min_le_right _ _
  have hbot' : ∃ s ∈ Iinf, s ≤ (xInf.time : ℝ) - sm := by
    obtain ⟨s, hs, hsa⟩ := hbot
    exact ⟨s, hs, by linarith⟩
  have htop' : ∃ s ∈ Iinf, (xInf.time : ℝ) + sp ≤ s := by
    have hTpT : Tp ≤ (T - xInf.time) / 2 := min_le_right _ _
    exact ⟨T, hTInf, by linarith⟩
  have hU' : (regularSpacetime hI hIn hc none).IsOpenUnscathed
      ⟨xInf, hx⟩ ρ sm sp :=
    (hU.mono le_rfl (min_le_left _ _)).mono_right (min_le_left _ _)
  have hR' : Subtype.val '' (regularSpacetime hI hIn hc none).openParabolicNbhd
      ⟨xInf, hx⟩ ρ sm sp ⊆ smoothSet C J hI hIn hc := by
    apply (image_mono ((regularSpacetime hI hIn hc none).openParabolicNbhd_mono_right
      ⟨xInf, hx⟩ (min_le_left _ _))).trans
    exact (image_mono (RicciFlowSpacetime.openParabolicNbhd_mono le_rfl
      (min_le_left _ _))).trans hR
  have hv := (St.le_regularBallVolume_uniform_of_eventually_lower hS hconv hx
    hρ (by linarith : ρ < 3 * ρ / 2) hsm hsp ham hbp hbot' htop' hU' hR' hvolume hα).2
  simpa only [regularBallVolume, dite_eq_left hx] using hv

end RicciFlow.Bamler.Structure
