/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalLimitMassNonTimewise

/-! # Uniform small-radius P-star mass bound from original source flows

A fixed past margin gives the actual base-time admission and all enlargement
buffers. The smaller neighborhood has the standard budgets (r,r²,r²), and the
explicit coefficient is independent of its center and radius. Radius zero is
included with its empty spatial neighborhood.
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

/-- Standard P-star neighborhoods with a fixed center-past margin have one
explicit common-measure mass bound. Actual base-time admission is constructed;
no enlarged budget or past-buffer proof is required from the caller. -/
theorem exists_unitParabolicNeighborhood_mass_bound_of_original_sequence
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := I) (M := M k) (D k))
    (hinterval : ∀ k, OrdConnected (D k).carrier)
    (hregular : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hflow : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {a u v T Y L δ m σ : ℝ}
    (hT : ∀ k, IsGreatest (D k).carrier T) (hslab : ∀ k, Icc a T ⊆ (D k).carrier)
    (huv : u ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u - a) (hspan : T - u ≤ L)
    (hm : 0 < m) (hgap : m ≤ T - v) (hσ : 0 < σ) (p : ∀ k, M k)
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
        OrdConnected Iinf → OrdConnected Pinf.times → a ∈ Pinf.times →
        ∀ {Hc : ℝ≥0}, Pinf.flow.IsHConcentrated Hc →
          ∀ (w : Pinf.times), v < (w : ℝ) →
          ∀ (x : ∀ o, (P o).flow.SpaceTime),
            C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ →
            a + σ ≤ ((x none).time : ℝ) →
            ∀ (s : Pinf.times), (s : ℝ) ∈ Icc u v →
              ∀ (r : ℝ≥0), (r : ℝ) ^ 2 ≤ σ / 4 →
                ∃ hb : ((x none).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                  (Pinf.conjugate.probability s : Measure _) {y |
                    (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈
                      parabolicNeighborhood Pinf.flow (x none) r (r ^ 2) (r ^ 2) hb} ≤
                    ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
                      Y L δ (m / 2) 3 2 3 1 * (r : ℝ) ^ Module.finrank ℝ E)
 := by
  intro haT sources Iinf 𝓐 J Pinf domains P C hconv hI hTimes ha Hc hH w hw
    x hx hcenter s hsband r hcap
  let : ∀ k, PreconnectedSpace (M k) :=
    fun k => (hK k a T haT (hslab k)).preconnectedSpace haT
  let : ∀ k, ConnectedSpace (M k) := fun k => ⟨⟨p k⟩⟩
  have hb : ((x none).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times := by
    apply hTimes.out ha (x none).time.2
    constructor
    · simp only [NNReal.coe_pow]
      linarith only [hcenter, hcap, hσ]
    · exact sub_le_self _ (r ^ 2).coe_nonneg
  refine ⟨hb, ?_⟩
  by_cases hr : r = 0
  · subst r
    simp only [Pinf.flow.parabolicNeighborhood_zero, Set.mem_empty_iff_false,
      Set.ofPred_false, measure_empty]
    exact bot_le
  have hrpos : 0 < r := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ r) (Ne.symm hr)
  have hb₂ : ((x none).time : ℝ) - (2 * r ^ 2 : ℝ≥0) ∈ Pinf.times := by
    apply hTimes.out ha (x none).time.2
    constructor
    · simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow]
      linarith only [hcenter, hcap, hσ]
    · exact sub_le_self _ (2 * r ^ 2).coe_nonneg
  have hpast : a < ((x none).time : ℝ) - ((2 : ℝ) + 1) * (r : ℝ) ^ 2 := by
    linarith only [hcenter, hcap, hσ]
  have hmass :=
    conjugate_measure_parabolicNeighborhood_le_of_original_ricciFlow_sequence_nonTimewise
    S hinterval hregular hflow hK (α := 1) 1 2 3 1 1 2 1 2 3
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    hT hslab huv hδ hbuffer hspan hm hgap (by norm_num) p hN
    Pinf C hconv hI hTimes hH w hw x hx s hsband r hrpos
    (by simpa only [one_mul] using hb) (by simpa only [one_mul] using hb) hb₂ hpast
  have hsubset := Pinf.flow.parabolicNeighborhood_mono (x none)
    (show r ≤ 1 * r by simp) (show r ^ 2 ≤ 1 * r ^ 2 by simp)
    (show r ^ 2 ≤ 1 * r ^ 2 by simp) hb (by simpa only [one_mul] using hb)
  have hmeasure :
      (Pinf.conjugate.probability s : Measure _) {y |
        (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈
          parabolicNeighborhood Pinf.flow (x none) r (r ^ 2) (r ^ 2) hb} ≤
      (Pinf.conjugate.probability s : Measure _) {y |
        (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈
          parabolicNeighborhood Pinf.flow (x none) (1 * r) (1 * r ^ 2) (1 * r ^ 2)
            (by simpa only [one_mul] using hb)} :=
    measure_mono fun _ hy => hsubset hy
  exact hmeasure.trans (by simpa only [NNReal.coe_ofNat] using hmass)

end RicciFlow.Bamler.Structure
