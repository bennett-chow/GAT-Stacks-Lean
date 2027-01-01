/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSupport
import RicciFlow.Bamler.Volume.TransportSliceKernelMass

/-! # A common measure bound for original Ricci-flow P-star slices

The smooth common-pole estimate is transported through the actual original
metric-flow construction, retaining the positive waiting time and terminal gap.
No mass, volume or density bound and no connectedness is supplied by the caller.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Volume Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.SmoothFlow
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One later-pole measure bounds every whole original P-star slice in a separated
band, with the same explicit coefficient for all covering centers and radii. -/
theorem kernel_parabolicNeighborhood_le_of_ricciFlowOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {a u v T Y L δ m α : ℝ} (A Tminus Tplus : ℝ≥0)
    (hslab : Icc a T ⊆ D.carrier) (huv : u ≤ v)
    (hδ : 0 < δ) (hbuffer : δ ≤ u - a) (hspan : T - u ≤ L)
    (hm : 0 < m) (hgap : m ≤ T - v) (hα : 0 < α) (p : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K u T p) :
    let haT : a < T := by linarith only [huv, hδ, hbuffer, hm, hgap]
    letI : PreconnectedSpace M := (hK a T haT hslab).preconnectedSpace haT
    letI : ConnectedSpace M := ⟨⟨p⟩⟩
    let F := metricFlowOfRicciFlowOn hinterval hflow hK
    ∀ (q : SpaceTime F) (hq : (q.time : ℝ) ≤ T),
      ∀ (r : ℝ≥0), 0 < r →
        ∀ (hpast : a ≤ (q.time : ℝ) - ((Tminus : ℝ) + α) * (r : ℝ) ^ 2),
          let hb : (q.time : ℝ) - (Tminus * r ^ 2 : ℝ≥0) ∈ D.carrier :=
            hslab ⟨by simp only [NNReal.coe_mul, NNReal.coe_pow]
                      nlinarith only [hpast, mul_nonneg hα.le (sq_nonneg (r : ℝ))],
                    (sub_le_self _ (Tminus * r ^ 2).coe_nonneg).trans hq⟩
          ∀ (t : D.carrier) (ht : (t : ℝ) ∈ Icc u v),
            F.kernel t ⟨T, hslab ⟨haT.le, le_rfl⟩⟩
              (by change (t : ℝ) ≤ T; linarith only [ht.2, hm, hgap]) p
                {y | (⟨t, y⟩ : SpaceTime F) ∈
                  parabolicNeighborhood F q (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hb} ≤
              ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
                Y L δ m A Tminus Tplus α * (r : ℝ) ^ Module.finrank ℝ E)
 := by
  have haT : a < T := by linarith only [huv, hδ, hbuffer, hm, hgap]
  let hKs := hK a T haT hslab
  let : PreconnectedSpace M := hKs.preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  let F := metricFlowOfRicciFlowOn hinterval hflow hK
  dsimp only
  intro q hq r hr hpast t ht
  have hqa : a ≤ (q.time : ℝ) := by
    nlinarith only [hpast, mul_nonneg (add_nonneg Tminus.coe_nonneg hα.le)
      (sq_nonneg (r : ℝ))]
  have hta : a ≤ (t : ℝ) := by linarith only [hδ, hbuffer, ht.1]
  have htT : (t : ℝ) ≤ T := by linarith only [ht.2, hm, hgap]
  let q' : SlabPoint M a T := (q.point, ⟨q.time, hqa, hq⟩)
  let t' : Icc a T := ⟨t, hta, htT⟩
  have hpast' : a ≤ (q.time : ℝ) - (Tminus * r ^ 2 : ℝ≥0) := by
    simp only [NNReal.coe_mul, NNReal.coe_pow]
    nlinarith only [hpast, mul_nonneg hα.le (sq_nonneg (r : ℝ))]
  have hbound := conjugateKernelMeasure_transportNeighborhood_slice_le_on_interval
    S hinterval hregular hflow hK (Tplus := (Tplus : ℝ)) hslab huv hδ hbuffer hspan hm hgap
    A.coe_nonneg Tminus.coe_nonneg hα (Nat.pos_of_ne_zero (NeZero.ne _)) p hN
    q' r (by exact_mod_cast hr) hpast t' ht
  have hset : {y : M | (⟨t, y⟩ : SpaceTime F) ∈ parabolicNeighborhood F q
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)
      (hslab ⟨hpast', (sub_le_self _ (Tminus * r ^ 2).coe_nonneg).trans hq⟩)} =
      {y : M | (y, t') ∈ transportNeighborhood S.base.metric K hKs q'
        ((A : ℝ) * r) ((Tminus : ℝ) * (r : ℝ) ^ 2)
        ((Tplus : ℝ) * (r : ℝ) ^ 2)} := by
    ext y
    exact mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
      hinterval _ _ _ haT.le (hslab ⟨le_rfl, haT.le⟩) (hslab ⟨haT.le, le_rfl⟩)
      q' (y, t') (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hpast'
  have hrow := metricFlowOfRicciFlowOn_kernel hinterval hflow hK
    (s := t) (t := ⟨T, hslab ⟨haT.le, le_rfl⟩⟩) htT p
  exact (congrArg₂ (fun (ν : Measure M) (B : Set M) => ν B) hrow hset).trans_le hbound

/-- The SAME terminal-pole distinguished probability on its actual support flow
obeys the common bound for every whole P-star slice in the separated band. -/
theorem support_probability_parabolicNeighborhood_le_of_ricciFlowOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {a u v T Y L δ m α : ℝ} (A Tminus Tplus : ℝ≥0)
    (hT : IsGreatest D.carrier T) (hslab : Icc a T ⊆ D.carrier) (huv : u ≤ v)
    (hδ : 0 < δ) (hbuffer : δ ≤ u - a) (hspan : T - u ≤ L)
    (hm : 0 < m) (hgap : m ≤ T - v) (hα : 0 < α) (p : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K u T p) :
    let haT : a < T := by linarith only [huv, hδ, hbuffer, hm, hgap]
    letI : PreconnectedSpace M := (hK a T haT hslab).preconnectedSpace haT
    letI : ConnectedSpace M := ⟨⟨p⟩⟩
    let F := metricFlowOfRicciFlowOn hinterval hflow hK
    let μ := F.conjugateHeatKernelOfGreatest hT p
    let P := MetricFlowPair.ofConjugateHeatFlowSupport μ
    ∀ (q : SpaceTime P.flow),
      ∀ (r : ℝ≥0), 0 < r →
        ∀ (hpast : a ≤ (q.time : ℝ) - ((Tminus : ℝ) + α) * (r : ℝ) ^ 2),
          let hb : (q.time : ℝ) - (Tminus * r ^ 2 : ℝ≥0) ∈ D.carrier :=
            hslab ⟨by simp only [NNReal.coe_mul, NNReal.coe_pow]
                      nlinarith only [hpast, mul_nonneg hα.le (sq_nonneg (r : ℝ))],
                    (sub_le_self _ (Tminus * r ^ 2).coe_nonneg).trans (hT.2 q.time.2)⟩
          ∀ (t : D.carrier), (t : ℝ) ∈ Icc u v →
            (P.conjugate.probability t : Measure (P.flow.Slice t))
                {y | (⟨t, y⟩ : SpaceTime P.flow) ∈
                  parabolicNeighborhood P.flow q (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hb} ≤
              ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
                Y L δ m A Tminus Tplus α * (r : ℝ) ^ Module.finrank ℝ E)
 := by
  have haT : a < T := by linarith only [huv, hδ, hbuffer, hm, hgap]
  let : PreconnectedSpace M := (hK a T haT hslab).preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  let F := metricFlowOfRicciFlowOn hinterval hflow hK
  let μ := F.conjugateHeatKernelOfGreatest hT p
  let P := MetricFlowPair.ofConjugateHeatFlowSupport μ
  dsimp only
  intro q r hr hpast t ht
  have hpast' : a ≤ (q.time : ℝ) - (Tminus * r ^ 2 : ℝ≥0) := by
    simp only [NNReal.coe_mul, NNReal.coe_pow]
    nlinarith only [hpast, mul_nonneg hα.le (sq_nonneg (r : ℝ))]
  let hb := hslab ⟨hpast',
    (sub_le_self _ (Tminus * r ^ 2).coe_nonneg).trans (hT.2 q.time.2)⟩
  have hmass := kernel_parabolicNeighborhood_le_of_ricciFlowOn S hinterval hregular hflow hK
    A Tminus Tplus hslab huv hδ hbuffer hspan hm hgap hα p hN
    ⟨q.time, q.point.val⟩ (hT.2 q.time.2) r hr hpast t ht
  have heq := MetricFlowPair.measure_parabolicNeighborhood_ofConjugateHeatFlowSupport
    μ q (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hb t
  have hrow := F.conjugateHeatKernelOfGreatest_probability hT p t
  exact heq.trans_le ((congrArg (fun ν : Measure (F.Slice t) => ν _) hrow).trans_le hmass)

end Bamler.SmoothFlow
