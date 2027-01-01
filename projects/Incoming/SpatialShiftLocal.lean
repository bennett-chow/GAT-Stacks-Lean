/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialVariation
import SpatialVelocityChart
import SpatialShiftHigher
import SpatialNoLoss

/-! # Full-order matrix bounds on a smaller ball -/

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
open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Use the five-quarter ball both for the inverse trace and
as input to the shifted higher estimates. The velocity bound
then supplies the variation in exactly the original jet order. -/
theorem spatial_shift_local [Nontrivial E] [T2Space G] (x : G) (b : Frame) (r l R C : ℝ) (k : ℕ) :
    SpatialShiftLocal x b r l R C k := by
  unfold SpatialShiftLocal
  intro c U V hr sub hl hR hb hc
  have uv : U ⊆ V := ball_subset_ball (by linarith)
  have vv : V ⊆ ball (c x) (2 * r) := ball_subset_ball (by linarith)
  have vw : V ⊆ ball (c x) (3 * r) := ball_subset_ball (by linarith)
  have vt := vw.trans sub
  obtain ⟨T,_,ht,_,first⟩ := start_jets x b r l R C k hr sub hl hR hb hc
  obtain ⟨P,hp,full⟩ := spatial_no_loss x b r l R C k hr sub hl hR hb hc
    (5 * r / 4) (by linarith)
  obtain ⟨B,_,trace⟩ := native_trace_jets E (k + 3) T (C + P) ht (by linarith)
  obtain ⟨A,ha,step⟩ := spatial_shift_higher (c x) r (5 * r / 4) (-2 * l) (k + 3)
    hr (by linarith) T (max B C) ht (hc.trans (le_max_right _ _))
  obtain ⟨D,_,matrix⟩ := native_gram_jets E b
  let L := max A (max (D * (C + P)) (D * A))
  refine ⟨L,ha.trans (le_max_left _ _),?_⟩
  intro h θ Ω u f data ho po q w z eq src hw
  have hu := full h θ Ω u f data
  have hfirst : SpatialMetricFirst V (spatialTensor x Ω) T :=
    fun y hy => (first h θ Ω u f data).1 y (vv hy)
  obtain ⟨_,_,htheta,cl,_,_,form,_,_,bg,_,_⟩ := data
  have closed : DifferentialForm.exteriorDerivative Ω = 0 := by
    rw [form]
    unfold manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add,cl,DifferentialForm.exteriorDerivative_sq,
      zero_add]
  obtain ⟨pos,frame,law⟩ := spatial_velocity_chart x Ω ho po closed
  let g := spatialTensor x Ω
  have sym := fun y hy => pos.1.2.2.1 y (vt hy)
  have gm : nativeJetBound V (C + P) (k + 3) g := by
    refine native_metric_jet_lift E V g (spatialTensor x θ) (u ∘ c.symm) isOpen_ball
      (fun y hy => (pos.2 y (vt hy)).1) sym
      (fun y hy => (native_chart_swap θ htheta cl x).1.2.2.1 y (vt hy))
      ?_ (k + 3) P C (zero_le_one.trans hp) (zero_le_one.trans hc) hu
      (native_jet_restrict vw bg)
    intro y hy v
    unfold g
    rw [form]
    exact congrArg (fun t : ℝ => spatialTensor x θ y v v + t)
      ((native_chart_ddc x u y (vt hy)).2 v)
  obtain ⟨Q,hQ,hframe⟩ := trace V g isOpen_ball gm
    (fun y hy v => ((hfirst y hy).1 v).1) sym
  have high : nativeJetBound U A (k + 3 + 2) (w ∘ c.symm) := by
    refine step c.target g pos frame vt hfirst Q (w ∘ c.symm) (fun y => (-2) * z (c.symm y))
      hframe (jet_mono hQ (le_max_left _ _)) (jet_mono hw (le_max_right _ _))
      (jet_mono src (le_max_right _ _)) ?_
    intro y hy
    obtain ⟨e,he⟩ := frame y (vt hy)
    rw [hframe y hy e he]
    simpa [nativeFrozenTraceMap,nativeMetricTrace] using! law l w z eq y (vt hy) e he
  have variation := spatial_variation x U (k + 3) isOpen_ball (uv.trans vt) A
    (zero_le_one.trans ha) w high
  exact ⟨jet_mono (matrix U _ _ g isOpen_ball (native_jet_restrict uv gm))
      ((le_max_left _ _).trans (le_max_right _ _)),
    jet_mono (matrix U _ _ _ isOpen_ball variation) ((le_max_right _ _).trans (le_max_right _ _)),
    jet_mono high (le_max_left _ _)⟩


end MMPCheck.Projective
end
