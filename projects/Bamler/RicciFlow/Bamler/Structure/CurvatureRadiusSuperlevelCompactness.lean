/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessOriginalPacking
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessExtendedNeighborhood

/-! # Compact closure of the actual limiting-radius superlevel set

Universal original-point convergence supplies the strict source radius floor on
smooth witness approximations. The full extended-radius neighborhood from III(g)
shrinks to the finite unscathed geometry needed by original-sequence packing.
The set and its compact closure retain the original regular-slice topology.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

/-- The selected radius's original-point limits and full smooth unscathed
neighborhoods give compact closure of its actual strict superlevel set in a
bounded P-star region. The finite cover uses half the superlevel threshold. -/
theorem isCompact_closure_radius_superlevel_of_original_sequence
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ s ∈ (D k).carrier, ∃ r ∈ (D k).carrier, r < s)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {a₀ T t τ₀ Y : ℝ} (A₀ A₁ m₀ m₁ δ θ : ℝ≥0)
    (hδ : 0 < δ) (hθ : 0 < θ) (hA : A₀ + θ / 4 < A₁) (hm : m₀ < m₁)
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    (hslab : ∀ᶠ k in atTop, Icc a₀ T ⊆ (D k).carrier)
    (hwait : a₀ ≤ T - m₁ - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a₀ ≤ T - τ₀)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
    (ht : T - m₀ ≤ t) (htt : t < T)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : T ∈ Pinf.times)
    (pInf : Pinf.flow.Slice ⟨T, hTInf⟩) (hbase₁ : T - m₁ ∈ Pinf.times) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let x : ∀ o, (P o).flow.SpaceTime := fun o => match o with
      | none => ⟨⟨T, hTInf⟩, pInf⟩
      | some k => ⟨⟨T, (hT k).1⟩,
          Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
    ∀ {J : Set ℝ} {H : ℝ≥0} (C : Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (hS : Setting P C J H),
      C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ →
      let hb₀ : T - m₀ ∈ Pinf.times := (hS.ordConnected_times none).out hbase₁ hTInf
        ⟨sub_le_sub_left (by exact_mod_cast hm.le) T, sub_le_self _ m₀.coe_nonneg⟩
      let hI := hS.ordConnected_times
      let hIn := fun o => hS.nontrivial_times o ⟨_, (x o).time.2⟩
      let hc := hS.regularPartsCompatible'
      let 𝓢 := regularSpacetime (P := P) hI hIn hc
      ∀ r : Pinf.flow.SpaceTime → ℝ≥0∞,
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
          z ∉ smoothSet C J hI hIn hc → r z = 0) →
        (∀ (z : Pinf.flow.SpaceTime), (z.time : ℝ) < T →
          ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
            C.PointConvergesWithin (fun o => (extend z xs o).time)
              (fun o => (extend z xs o).point) J →
            Tendsto (fun k => curvatureRadius (Q k) (xs k).point.val (xs k).time)
              atTop (𝓝 (r z))) →
        (∀ q : Pinf.flow.regularPart,
          q.val ∈ smoothSet C J hI hIn hc → (q.val.time : ℝ) < T → 0 < r q.val →
          ∃ Tp : ℝ, 0 < Tp ∧
            (𝓢 none).IsExtendedOpenUnscathed q (r q.val) Tp ∧
            Subtype.val '' (𝓢 none).extendedOpenParabolicNbhd q (r q.val) Tp ⊆
              smoothSet C J hI hIn hc) →
        let S : Set Pinf.flow.regularPart := {q | ENNReal.ofReal (θ : ℝ) < r q.val ∧
          q.val ∈ Pinf.flow.parabolicNeighborhood (x none) A₀ m₀ 0 hb₀ ∧
          q ∈ (𝓢 none).slice t}
        (∃ Z : Set Pinf.flow.regularPart, Z ⊆ S ∧ Z.Finite ∧
          S ⊆ ⋃ q ∈ Z, (𝓢 none).sliceBall q ((θ : ℝ) / 2)) ∧
        IsCompact (closure (((↑) : (𝓢 none).slice t → Pinf.flow.regularPart) ⁻¹' S)) := by
  classical
  intro sources domains P x J H C hS hx hb₀ hI hIn hc 𝓢 r hzero hlim hfull S
  let R : ℝ≥0 := θ / 2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hθr : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hAr : A₀ + R / 2 < A₁ := by
    convert hA using 1
    dsimp only [R]
    ring
  have htwo : 2 * (R : ℝ) = θ := by change 2 * ((θ : ℝ) / 2) = θ; ring
  have hRθ : ENNReal.ofReal (R : ℝ) < ENNReal.ofReal (θ : ℝ) := by
    apply (ENNReal.ofReal_lt_ofReal_iff hθr).mpr
    change (θ : ℝ) / 2 < θ
    linarith only [hθr]
  have htime (q : Pinf.flow.regularPart) (hq : q ∈ S) : (q.val.time : ℝ) = t := hq.2.2
  have hpos (q : Pinf.flow.regularPart) (hq : q ∈ S) : 0 < r q.val :=
    (ENNReal.ofReal_pos.mpr hθr).trans hq.1
  have hsmooth (q : Pinf.flow.regularPart) (hq : q ∈ S) :
      q.val ∈ smoothSet C J hI hIn hc := by
    by_contra hnot
    have hz := hzero q.val ((htime q hq) ▸ htt) hnot
    exact (ne_of_gt (hpos q hq)) hz
  have happ : ∀ q ∈ S, ∃ xs : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend q.val xs o).time)
        (fun o => (extend q.val xs o).point) J ∧
      ∀ᶠ k in atTop, ENNReal.ofReal (R : ℝ) <
        curvatureRadius (Q k) (xs k).point.val (xs k).time := by
    intro q hq
    obtain ⟨w⟩ := hsmooth q hq
    refine ⟨w.point, w.converges, ?_⟩
    exact (hlim q.val ((htime q hq) ▸ htt) w.point w.converges).eventually
      (Ioi_mem_nhds (hRθ.trans hq.1))
  have hgeom : ∀ q ∈ S, ∃ τm τp : ℝ, 0 < τm ∧ 0 < τp ∧
      (𝓢 none).IsOpenUnscathed q (2 * (R : ℝ)) τm τp ∧
      Subtype.val '' (𝓢 none).openParabolicNbhd q (2 * (R : ℝ)) τm τp ⊆
        smoothSet C J hI hIn hc := by
    intro q hq
    obtain ⟨Tp, hTp, hu, hsub⟩ :=
      hfull q (hsmooth q hq) ((htime q hq) ▸ htt) (hpos q hq)
    have huθ := hu.mono hq.1.le le_rfl
    have hu' := ((𝓢 none).isExtendedOpenUnscathed_ofReal_iff q hθr Tp).mp huθ
    have hsub' : Subtype.val ''
        (𝓢 none).openParabolicNbhd q (θ : ℝ) ((θ : ℝ) ^ 2) Tp ⊆
          smoothSet C J hI hIn hc := by
      rw [← (𝓢 none).extendedOpenParabolicNbhd_ofReal q hθr Tp]
      exact (image_mono ((𝓢 none).extendedOpenParabolicNbhd_mono hq.1.le le_rfl)).trans hsub
    refine ⟨(θ : ℝ) ^ 2, Tp, sq_pos_of_pos hθr, hTp, ?_, ?_⟩
    · simpa only [htwo] using hu'
    · simpa only [htwo] using hsub'
  exact exists_finite_sliceBall_cover_and_isCompact_closure_of_original_sequence
    Q hi hreg hleft hf hK A₀ A₁ m₀ m₁ δ R hδ hR hAr hm hT pole hslab
    hwait hτ hpast hN ht htt Pinf hTInf pInf hbase₁ C hS hx S
    (fun _ hq => hq.2.2) (fun _ hq => hq.2.1) happ hgeom

end RicciFlow.Bamler.Structure
