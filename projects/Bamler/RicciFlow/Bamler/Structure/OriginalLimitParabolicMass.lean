/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RicciFlowParabolicMass
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodMassTransfer

/-! # A common-measure P-star mass bound from original Ricci flows to a limit

At a retained time, the distinguished probability of the actual limit pair
inherits a uniform whole-slice Cr^n bound. The source pairs are constructed
from the original metrics, full kernels and fixed terminal poles. Their mass
bounds are proved from the original Ricci data and uniform entropy/time budgets.
This is a corrected later-common-pole result for III Lem_nu_Pstar_bound;
no assertion at an unseparated pole or non-timewise extension is made.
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

/-- Original Ricci data on possibly different compact manifolds yield a bound
for the SAME distinguished limit probability, at every retained separated time.
The bound is uniform over all converging covering centers and positive radii;
no source mass estimate or connectedness is assumed. -/
theorem conjugate_measure_parabolicNeighborhood_le_of_original_ricciFlow_sequence
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := I) (M := M k) (D k))
    (hinterval : ∀ k, OrdConnected (D k).carrier)
    (hregular : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hflow : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {a u v T Y L δ m α : ℝ} (A₀ A₁ Tm₀ Tm₁ Tp₀ Tp₁ : ℝ≥0)
    (hA : A₀ < A₁) (hTm : Tm₀ < Tm₁) (hTp : Tp₀ < Tp₁)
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
        ∀ (x : ∀ o, (P o).flow.SpaceTime),
          C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ →
          ∀ {s : ℝ} (hs : ∀ o, s ∈ C.times o), s ∈ J → s ∈ Icc u v →
            ∀ (r : ℝ≥0), 0 < r →
              ∀ (hb₀ : ((x none).time : ℝ) - (Tm₀ * r ^ 2 : ℝ≥0) ∈ Pinf.times),
                ((x none).time : ℝ) - (Tm₁ * r ^ 2 : ℝ≥0) ∈ Pinf.times →
                a < ((x none).time : ℝ) - ((Tm₁ : ℝ) + α) * (r : ℝ) ^ 2 →
                  (Pinf.conjugate.probability ⟨s, C.subset_domain none (hs none)⟩ : Measure _)
                    {y | (⟨⟨s, C.subset_domain none (hs none)⟩, y⟩ : Pinf.flow.SpaceTime) ∈
                      parabolicNeighborhood Pinf.flow (x none) (A₀ * r) (Tm₀ * r ^ 2)
                        (Tp₀ * r ^ 2) hb₀} ≤
                    ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
                      Y L δ m A₁ Tm₁ Tp₁ α * (r : ℝ) ^ Module.finrank ℝ E)
 := by
  intro haT sources Iinf 𝓐 J Pinf domains P C hconv hI hTimes
    x hx s hs hsJ hsband r hr hb₀ hb₁ hpast
  let : ∀ k, PreconnectedSpace (M k) :=
    fun k => (hK k a T haT (hslab k)).preconnectedSpace haT
  let : ∀ k, ConnectedSpace (M k) := fun k => ⟨⟨p k⟩⟩
  have hcenter : a + ((Tm₁ : ℝ) + α) * (r : ℝ) ^ 2 < ((x none).time : ℝ) := by
    linarith only [hpast]
  have hpast_event : ∀ᶠ k in atTop,
      a ≤ ((x (some k)).time : ℝ) - ((Tm₁ : ℝ) + α) * (r : ℝ) ^ 2 :=
    (hx.1.eventually (eventually_gt_nhds hcenter)).mono fun k hk => by linarith only [hk]
  refine conjugate_measure_parabolicNeighborhood_slice_le_of_eventually_le
    hconv hI hTimes x hx hs hsJ (mul_lt_mul_of_pos_right hA hr)
    (mul_lt_mul_of_pos_right hTm (sq_pos_of_pos hr))
    (mul_lt_mul_of_pos_right hTp (sq_pos_of_pos hr)) hb₀ hb₁ ?_
  filter_upwards [hpast_event] with k hk
  have hbase : ((x (some k)).time : ℝ) - (Tm₁ * r ^ 2 : ℝ≥0) ∈ (D k).carrier := by
    apply hslab k
    constructor
    · simp only [NNReal.coe_mul, NNReal.coe_pow]
      nlinarith only [hk, mul_nonneg hα.le (sq_nonneg (r : ℝ))]
    · exact (sub_le_self _ (Tm₁ * r ^ 2).coe_nonneg).trans ((hT k).2 (x (some k)).time.2)
  refine ⟨hbase, ?_⟩
  exact support_probability_parabolicNeighborhood_le_of_ricciFlowOn
    (S k) (hinterval k) (hregular k) (hflow k) (hK k) A₁ Tm₁ Tp₁
    (hT k) (hslab k) huv hδ hbuffer hspan hm hgap hα (p k) (hN k)
    (x (some k)) r hr hk ⟨s, C.subset_domain (some k) (hs (some k))⟩ hsband

end RicciFlow.Bamler.Structure
