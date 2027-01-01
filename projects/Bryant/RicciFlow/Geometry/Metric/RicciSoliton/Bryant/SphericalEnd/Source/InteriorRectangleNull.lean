/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorRectangleBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorMissingLeft

/-! # Null measure of compact families of failed rectangle queries -/
noncomputable section
open Set Filter Topology MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving Function
open scoped Function
open scoped ContDiff Manifold Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}


local notation "P" => ofConjugateHeatFlowSupport ν

/-- At almost every time, each compact family with low left, high right, and
no intervening regular height crossing has zero probability under bounded
absolutely continuous sampling laws. The core family and the diagonal
of actual closed flow stages are supplied by the atlas. -/
theorem ZoomAtlas.ae_compact_failed_rectangles_null (A : E.ZoomAtlas p)
    (hH : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ hs : s < 0,
    ∀ (j : (P).flow.Slice ⟨s, hs.le⟩ → Euc 4), Isometry j →
    ∀ T : Euc 4 ≃L[ℝ] Euc 3 × ℝ, MeasurePreserving T volume (volume.prod volume) →
    ∀ (m : Measure (Euc 3)) (l r a : Measure ℝ),
      ∀ [IsProbabilityMeasure m] [IsProbabilityMeasure l] [IsProbabilityMeasure r]
      [IsProbabilityMeasure a], m ≪ volume → l ≪ volume → ∀ d : ℝ≥0,
      (∀ W : Set (Euc 3 × ℝ), (m.prod l) W ≤ (d:ℝ≥0∞)*(volume.prod volume) W ∧
        (m.prod r) W ≤ (d:ℝ≥0∞)*(volume.prod volume) W ∧
        (m.prod a) W ≤ (d:ℝ≥0∞)*(volume.prod volume) W) →
    ∀ (b : ℝ) (V : Set (Euc 3 × ℝ × ℝ × ℝ)), IsCompact V →
    (∀ v ∈ V, v.2.1 < v.2.2.1 ∧ v.2.2.2 ≤ b ∧
      T.symm (v.1, v.2.1) ∈ j '' A.interiorChartDomain ⟨s, hs.le⟩) →
    (∀ (i : A.chartIndex) (hi : s ∈ interior (A.chart i).lim.times) (v), v ∈ V →
      ∀ x : (A.chart i).lim.Carrier,
      let y := T (j ((A.chart i).lim.slice ⟨s, interior_subset hi⟩ x))
      let f := A.potential i s x
      y.1 = v.1 → (y.2 = v.2.1 → f < v.2.2.2) ∧
        (y.2 = v.2.2.1 → v.2.2.2 < f) ∧ (y.2 ∈ Icc v.2.1 v.2.2.1 → f ≠ v.2.2.2)) →
    (m.prod (l.prod (r.prod a))) V = 0 := by
  classical
  obtain ⟨ρ, hρ, Z, _, _, _, hnull, _, _, hwise⟩ :=
    A.setting.converges.exists_subsequence_timewise (A.setting.ordConnected none)
  filter_upwards [A.ae_euclidean_compact_density_floor hH, A.ae_disjoint_compact_cores hH,
    measure_eq_zero_iff_ae_notMem.mp hnull] with s hfloor hcore hgood
  intro hs j hj T hT m l r a _ _ _ _ hmvol hlvol d hdom b V hV hVw htests
  let t : (P).times := ⟨s, hs.le⟩
  let K := (fun v : Euc 3 × ℝ × ℝ × ℝ => (v.1, v.2.1)) '' V
  have hK : IsCompact K := hV.image (continuous_fst.prodMk continuous_snd.fst)
  have hKt : IsCompact (T ⁻¹' K) := T.toHomeomorph.isCompact_preimage.mpr hK
  obtain ⟨c, hc, hcD⟩ := hfloor hs.le hs j hj _ hKt (by
    rintro x ⟨v, hv, he⟩
    simpa only [he, T.symm_apply_apply] using (hVw v hv).2.2)
  have htw := hwise s ⟨hs.le, hgood⟩
  let S₁ := A.setting.subsequence htw
  obtain ⟨N, hN⟩ := eventually_atTop.mp (S₁.eventually_mem_commonTimes (t := s) (Or.inr rfl) hs.le)
  let e : ℕ → ℕ := (· + N)
  have he : StrictMono e := fun _ _ h => Nat.add_lt_add_right h N
  have htw' : ConvergesWithinOnCompacts (fun o => E.supportedPairs A.index (o.map (ρ ∘ e)))
      (A.terminalCorrespondence.reindex (Option.map (ρ ∘ e))) ({0} ∪ {s}) :=
    by
      let Φ (k : Option ℕ → Option ℕ) := ConvergesWithinOnCompacts
        (fun o => E.supportedPairs A.index (k o)) (A.terminalCorrespondence.reindex k) ({0} ∪ {s})
      have hΦ : Φ (Option.map ρ ∘ Option.map e) := (S₁.comp_strictMono he).converges
      have heq : Option.map ρ ∘ Option.map e = Option.map (ρ ∘ e) := by
        funext o
        cases o <;> rfl
      change Φ (Option.map (ρ ∘ e))
      rwa [← heq]
  have hcom (n : ℕ) : s ∈ A.terminalCorrespondence.commonTimes (some ((ρ ∘ e) n)) none :=
    hN (n+N) le_add_self
  obtain ⟨k, C, hC, hrect⟩ := A.rectangle_probability_bound hs (hρ.comp he) htw' hcom j hj T b
    m l r a hmvol hlvol d hdom
  let L (q : ℝ≥0) := (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (1 - (q:ℝ))
  let U (q : ℝ≥0) := (k:ℝ≥0∞)^3 * ((k:ℝ≥0∞) * ENNReal.ofReal (C * (1-q)))
  let W (q : ℝ≥0) := (k:ℝ≥0∞)^3 * ENNReal.ofReal (C * Real.sqrt (1-q))
  let G (q : ℝ≥0) := d * L q + d * U q + d * U q + d * W q
  have hG : Continuous G := by
    have hu : Continuous U := (ENNReal.continuous_const_mul (by finiteness)).comp
      ((ENNReal.continuous_const_mul (by finiteness)).comp (ENNReal.continuous_ofReal.comp
        (by fun_prop)))
    have hw : Continuous W := (ENNReal.continuous_const_mul (by finiteness)).comp
      (ENNReal.continuous_ofReal.comp (by fun_prop))
    have hl : Continuous L := (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr hc).ne')).comp (ENNReal.continuous_ofReal.comp (by fun_prop))
    have hd := ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := d))
    exact (((hd.comp hl).add (hd.comp hu)).add (hd.comp hu)).add (hd.comp hw)
  have hbound (q : ℝ≥0) (hq : q < 1) : (m.prod (l.prod (r.prod a))) V ≤ G q := by
    obtain ⟨D⟩ := hcore hs.le hs q hq
    have hmiss := D.splitMissing_volume_bound A j hj T hT hK hc hcD
    have hleft := (hdom (K \ D.splitMarked A j T)).1.trans (mul_le_mul_right hmiss _)
    have hb := hrect q D V hV (fun v hv => ⟨(hVw v hv).1, (hVw v hv).2.1⟩)
      (fun i _ v hv x _ => htests (D.chartIndex i) (D.interior_time i) v hv x)
    exact hb.trans (add_le_add_left (add_le_add_left (add_le_add_left hleft _) _) _)
  let : NeBot (𝓝[<] (1:ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hq : ∀ᶠ q : ℝ≥0 in 𝓝[<] (1:ℝ≥0), q < 1 := self_mem_nhdsWithin
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds (hG.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1:ℝ≥0)))) (hq.mono hbound)
  apply le_antisymm _ (show (0:ℝ≥0∞) ≤ _ from zero_le)
  simpa only [G, L, U, W, NNReal.coe_one, sub_self, ENNReal.ofReal_zero, Real.sqrt_zero, mul_zero,
    add_zero] using hh

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
