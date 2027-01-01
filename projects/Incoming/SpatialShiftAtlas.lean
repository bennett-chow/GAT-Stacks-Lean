/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialShiftLocal
import SpatialShiftSecond
import SpatialGramFloor

/-! # Uniform velocity bounds on the covering balls -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

local notation "d" => Module.finrank ℝ E
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

open private start_jets from SpatialJetStart
open private jet_mono jet_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem larger_data {x : G} {b : Frame} {r l R C D : ℝ} {k : ℕ}
    {h θ Ω : Form₂} {u : Sc} {f : E → ℝ}
    (data : SpatialJetData x b r l R C k h θ Ω u f) (le : C ≤ D) :
    SpatialJetData x b r l R D k h θ Ω u f := by
  obtain ⟨hh,ph,ht,cl,ho,po,form,ratio,reg,bg,order,size⟩ := data
  exact ⟨hh,ph,ht,cl,ho,po,form,ratio,jet_mono reg le,jet_mono bg le,order,
    fun y hy => (size y hy).trans le⟩

omit [FiniteDimensional ℂ E] in
private theorem larger_order {V : Set E} {g : E → Bilin} {R T : ℝ}
    (h : SpatialMetricFirst V g R) (le : R ≤ T) (hr : 1 ≤ R) : SpatialMetricFirst V g T := by
  intro y hy
  obtain ⟨ord,der⟩ := h y hy
  refine ⟨fun v => ?_,fun v w a hv hw ha => (der v w a hv hw ha).trans le⟩
  have pos := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (ord v).1)
    (zero_lt_one.trans_le hr)
  exact ⟨(ord v).1.trans (mul_le_mul_of_nonneg_right le pos),
    (ord v).2.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))⟩

/-- The first derivatives of the current metric are controlled
before the shifted atlas estimate. Only after its absorption
do we use the higher estimates for the velocity. -/
theorem spatial_shift_atlas [Nontrivial E] [T2Space G] (b : Frame) (l R C : ℝ) (k : ℕ) :
    SpatialShiftAtlas (G := G) b l R C k := by
  intro N x r c U V p hr cov hl hR hb hc
  let s := fun i => 5 * r i / 4
  let O := fun i => ball (c i (x i)) (s i)
  have hs (i) : r i ≤ s i ∧ s i < 2 * r i := by
    unfold s
    constructor <;> linarith [(hr i).1]
  have big (i) : ball (c i (x i)) (3 * r i) ⊆ (c i).target :=
    ball_subset_closedBall.trans (hr i).2
  have vt (i) : V i ⊆ (c i).target :=
    (ball_subset_ball (show 2 * r i ≤ 3 * r i by linarith [(hr i).1])).trans (big i)
  choose T _B hT _hB first using fun i => start_jets (x i) b (r i) l R C k
    (hr i).1 (big i) hl hR hb hc
  obtain ⟨D,hD,hd⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (T i))).exists
  obtain ⟨A,_,second⟩ := spatial_shift_second (-2 * l) x r s hr cov hs D C hD hc
  have cm : C ≤ max C A := le_max_left _ _
  choose K _hK localBound using fun i => spatial_shift_local (x i) b (r i) l R (max C A) k
    (hr i).1 (big i) hl hR hb (hc.trans cm)
  obtain ⟨L,hL,le⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (K i))).exists
  refine ⟨L,hL,?_⟩
  intro h θ Ω u f data ho po q w z law cap src
  have hw : ∀ i, nativeJetBound (O i) A 2 (w ∘ p i) := by
    refine second w cap ?_
    intro i
    have a := data i
    have closed : DifferentialForm.exteriorDerivative Ω = 0 := by
      obtain ⟨_,_,_,cl,_,_,form,_⟩ := a
      rw [form]
      unfold manifoldDdc
      rw [DifferentialForm.exteriorDerivative_add,cl,DifferentialForm.exteriorDerivative_sq,
        zero_add]
    obtain ⟨pos,frame,eq⟩ := spatial_velocity_chart (x i) Ω ho po closed
    have ord := (first i h θ Ω u (f ∘ p i) a).1
    exact ⟨fun y hy => (native_chart_ddc (x i) w y (vt i hy)).1,spatialTensor (x i) Ω,
      fun y => (-2) * z (p i y),pos,frame,larger_order ord (hd i) (hT i),jet_zero (src i),
      fun y hy => eq l w z law y (vt i hy)⟩
  intro i
  have inc : O i ⊆ V i := ball_subset_ball (hs i).2.le
  obtain ⟨ma,mv,jets⟩ := localBound i h θ Ω u (f ∘ p i) (larger_data (data i) cm)
    ho po w z law (jet_mono (native_jet_restrict inc (src i)) cm)
    (jet_mono (hw i) (le_max_right _ _))
  refine ⟨jet_mono ma (le i),jet_mono mv (le i),jet_mono jets (le i),?_⟩
  have floor := spatial_gram_floor (x i) b (r i) l R C (k + 3) (big i)
    h θ Ω u (f ∘ p i) (data i)
  exact fun y hy => floor y (ball_subset_ball (by linarith [(hr i).1] : r i ≤ 3 * r i) hy)


end MMPCheck.Projective
end
