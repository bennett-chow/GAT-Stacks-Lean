/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RicciFlowParabolicMass
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodMassNonTimewise

/-! # Original-source P-star mass control at non-timewise limit slices

The actual distinguished target is concentrated and has an actual time above
the measured band. Original Ricci data produce every source estimate internally.
The future extension uses terminal gap m/2, recorded in the explicit coefficient.
No replacement of the target by a conull representative is made.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, CompactSpace (M k)]
private local instance (k : ℕ) : MeasurableSpace (M k) := borel (M k)
private local instance (k : ℕ) : BorelSpace (M k) := ⟨rfl⟩

/-- Original Ricci-flow data yield whole-slice mass bounds at every actual
separated limit time, with no timewise convergence assumption there. An actual
later target time and concentration of that SAME target flow are explicit. -/
theorem conjugate_measure_parabolicNeighborhood_le_of_original_ricciFlow_sequence_nonTimewise
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := I) (M := M k) (D k))
    (hinterval : ∀ k, OrdConnected (D k).carrier)
    (hregular : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hflow : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {a u v T Y L δ m α : ℝ} (A₀ A₁ A₂ Tm₀ Tm₁ Tm₂ Tp₀ Tp₁ Tp₂ : ℝ≥0)
    (hA₀ : A₀ < A₁) (hA₁ : A₁ < A₂) (hTm₀ : Tm₀ ≤ Tm₁) (hTm₁ : Tm₁ < Tm₂)
    (hTp₀ : Tp₀ < Tp₁) (hTp₁ : Tp₁ < Tp₂)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hslab : ∀ k, Icc a T ⊆ (D k).carrier)
    (huv : u ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u - a) (hspan : T - u ≤ L)
    (hm : 0 < m) (hgap : m ≤ T - v) (hα : 0 < α) (p : ∀ k, M k)
    (hN : ∀ k, -Y ≤ pointedNashEntropy (S k).base.metric (K k) u T (p k)) :
    have haT : a < T := by linarith only [huv, hδ, hbuffer, hm, hgap]
    haveI : ∀ k, PreconnectedSpace (M k) :=
      fun k => (hK k a T haT (hslab k)).preconnectedSpace haT
    haveI : ∀ k, ConnectedSpace (M k) := fun k => ⟨⟨p k⟩⟩
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hinterval k) (hflow k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (p k))
    ∀ {Iinf 𝓐 J : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf),
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) :=
        fun o => match o with | none => Pinf | some k => sources k
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐),
        MetricFlowPair.ConvergesWithinOnCompacts P C J →
        OrdConnected Iinf → OrdConnected Pinf.times →
        ∀ {Hc : ℝ≥0}, Pinf.flow.IsHConcentrated Hc →
          ∀ (w : Pinf.times), v < (w : ℝ) →
          ∀ (x : ∀ o, (P o).flow.SpaceTime),
            C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ →
            ∀ (s : Pinf.times), (s : ℝ) ∈ Icc u v →
              ∀ (r : ℝ≥0), 0 < r →
                ∀ (hb₀ : ((x none).time : ℝ) - (Tm₀ * r ^ 2 : ℝ≥0) ∈ Pinf.times),
                  ((x none).time : ℝ) - (Tm₁ * r ^ 2 : ℝ≥0) ∈ Pinf.times →
                  ((x none).time : ℝ) - (Tm₂ * r ^ 2 : ℝ≥0) ∈ Pinf.times →
                  a < ((x none).time : ℝ) - ((Tm₂ : ℝ) + α) * (r : ℝ) ^ 2 →
                    (Pinf.conjugate.probability s : Measure _) {y |
                      (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈
                        parabolicNeighborhood Pinf.flow (x none) (A₀ * r) (Tm₀ * r ^ 2)
                          (Tp₀ * r ^ 2) hb₀} ≤
                      ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
                        Y L δ (m / 2) A₂ Tm₂ Tp₂ α * (r : ℝ) ^ Module.finrank ℝ E)
 := by
  intro haT sources Iinf 𝓐 J Pinf domains P C hconv hI hTimes Hc hH w hw
    x hx s hsband r hr hb₀ hb₁ hb₂ hpast
  let : ∀ k, PreconnectedSpace (M k) :=
    fun k => (hK k a T haT (hslab k)).preconnectedSpace haT
  let : ∀ k, ConnectedSpace (M k) := fun k => ⟨⟨p k⟩⟩
  by_cases htime : ((x none).time : ℝ) - (Tm₀ * r ^ 2 : ℝ≥0) ≤ s ∧
      (s : ℝ) ≤ ((x none).time : ℝ) + (Tp₀ * r ^ 2 : ℝ≥0)
  · let b : ℝ := min (w : ℝ)
      (min (v + m / 2) (((x none).time : ℝ) + (Tp₁ * r ^ 2 : ℝ≥0)))
    have hp01 : (Tp₀ * r ^ 2 : ℝ≥0) < Tp₁ * r ^ 2 :=
      mul_lt_mul_of_pos_right hTp₀ (sq_pos_of_pos hr)
    have hsb : (s : ℝ) < b := by
      apply lt_min (hsband.2.trans_lt hw)
      apply lt_min (by linarith only [hsband.2, hm])
      exact htime.2.trans_lt (add_lt_add_right (NNReal.coe_lt_coe.mpr hp01) _)
    have hband : Ioo (s : ℝ) b ⊆ Pinf.times := by
      intro t ht
      exact hTimes.out s.2 w.2 ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have hupper : b ≤ ((x none).time : ℝ) + (Tp₁ * r ^ 2 : ℝ≥0) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hcenter : a + ((Tm₂ : ℝ) + α) * (r : ℝ) ^ 2 < ((x none).time : ℝ) := by
      linarith only [hpast]
    have hpast_event : ∀ᶠ k in atTop,
        a ≤ ((x (some k)).time : ℝ) - ((Tm₂ : ℝ) + α) * (r : ℝ) ^ 2 :=
      (hx.1.eventually (eventually_gt_nhds hcenter)).mono fun k hk => by linarith only [hk]
    refine conjugate_measure_parabolicNeighborhood_slice_le_of_future_source_bounds
      (p₀ := Tp₀ * r ^ 2)
      (B := ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
        Y L δ (m / 2) A₂ Tm₂ Tp₂ α * (r : ℝ) ^ Module.finrank ℝ E))
      hconv hI hTimes hH x hx (mul_lt_mul_of_pos_right hA₀ hr)
      (mul_lt_mul_of_pos_right hA₁ hr)
      (mul_le_mul_of_nonneg_right hTm₀ (sq_nonneg r))
      (mul_lt_mul_of_pos_right hTm₁ (sq_pos_of_pos hr))
      (mul_lt_mul_of_pos_right hTp₁ (sq_pos_of_pos hr)) hb₀ hb₁ hb₂ s htime.1 hsb hband hupper ?_
    intro t ht
    have htband : t ∈ Icc u (v + m / 2) :=
      ⟨hsband.1.trans ht.1.le, ht.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hat : a ≤ t := by linarith only [htband.1, hδ, hbuffer]
    have htT : t ≤ T := by linarith only [htband.2, hm, hgap]
    filter_upwards [hpast_event] with k hk
    have htk : t ∈ (P (some k)).times := hslab k ⟨hat, htT⟩
    have hbase : ((x (some k)).time : ℝ) - (Tm₂ * r ^ 2 : ℝ≥0) ∈ (D k).carrier := by
      apply hslab k
      constructor
      · simp only [NNReal.coe_mul, NNReal.coe_pow]
        nlinarith only [hk, mul_nonneg hα.le (sq_nonneg (r : ℝ))]
      · exact (sub_le_self _ (Tm₂ * r ^ 2).coe_nonneg).trans ((hT k).2 (x (some k)).time.2)
    refine ⟨htk, hbase, ?_⟩
    exact support_probability_parabolicNeighborhood_le_of_ricciFlowOn
      (S k) (hinterval k) (hregular k) (hflow k) (hK k) A₂ Tm₂ Tp₂
      (hT k) (hslab k) (by linarith only [huv, hm]) hδ hbuffer hspan (half_pos hm)
      (by linarith only [hm, hgap]) hα (p k) (hN k) (x (some k)) r hr hk ⟨t, htk⟩ htband
  · have he : {y : Pinf.flow.Slice s | (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈
        parabolicNeighborhood Pinf.flow (x none) (A₀ * r) (Tm₀ * r ^ 2)
          (Tp₀ * r ^ 2) hb₀} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hlo, hhi, -⟩ := hy
      exact htime ⟨hlo, hhi⟩
    rw [he, measure_empty]
    exact bot_le

end RicciFlow.Bamler.Structure
