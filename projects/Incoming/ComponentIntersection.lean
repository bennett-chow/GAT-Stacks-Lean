/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SectionCurvature

/-! # From component charts to the compact step -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open private closed_restrict from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
open private chart_onto from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCoverForms

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [CompactSpace G] [T2Space G] in
private theorem chart_nonneg {d : ℕ} (hd : Module.finrank ℂ E = d + 2) (L : Sc)
    (h : SmoothRiemannianMetric I G) (Θ : Form E G 2) {V : Set G}
    (data : nativeDiscAdaptedPatch L h Θ d V) (p : G) (hp : p ∈ V) (w : TangentSpace I p) :
    0 ≤ Θ p ![w, J p w] := by
  obtain ⟨r, hr, g, F, s, q, ψ, _, hF, _, _, _, chart, cov⟩ := data
  obtain ⟨x, hx, hs, rfl⟩ := cov p hp
  have hi : x ∈ Metric.ball (0 : Model (d + 2)) (2 * r) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨_, ref, endpt, _⟩ := chart x hi hs
  let e := mfderiv 𝓘(ℝ, Model (d + 2)) I ψ x
  obtain ⟨v, rfl⟩ := chart_onto g x hi hd h (ψ x) e ref w
  exact (hF.2.2.1 x hi v).trans_eq (endpt v v)

/-- Distinct components may use distinct charts and deleted loci.
The logarithm and curvature are both derived from the given section. -/
theorem component_intersection {d : ℕ} (b : Module.Basis (Fin ((d + 2) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A χ : Form E G 2) (t : Sc) :
    ComponentIntersection b h A χ t := by
  intro dim orient kh closed law charts
  obtain ⟨Ω, ae, pos, loc⟩ := charts
  have null : vol h {x | t x = 0} = 0 := by
    apply measure_mono_null (t := (Ω : Set G)ᶜ) _ (ae_iff.mp ae)
    intro x hx he
    exact (pos ⟨x, he⟩).ne' hx
  have sm : ContMDiff I 𝓘(ℝ) ∞ (fun x : Ω => Real.log (t x.val)) :=
    fun x => (Real.contDiffAt_log.mpr (pos x).ne').contMDiffAt.comp x
      ((t.contMDiff.comp contMDiff_subtype_val) x)
  let L : C^∞⟮I, Ω; ℝ⟯ := ⟨fun x => 1 - Real.log (t x.val), contMDiff_const.sub sm⟩
  have rel (x : Ω) : t x.val = Real.exp (1 - L x) := by
    change _ = Real.exp (1 - (1 - Real.log (t x.val)))
    rw [sub_sub_cancel, Real.exp_log (pos x)]
  choose O ho mem patch using loc L (fun _ => rfl)
  have cover : (univ : Set G) ⊆ ⋃ z, O z := fun z _ => mem_iUnion.mpr ⟨z, mem z⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O ho cover
  let V : s → Set Ω := fun i => {x | x.val ∈ O i}
  have hits (x : Ω) : ∃ i, x ∈ V i := by
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hs (mem_univ x.val))
    exact ⟨⟨i, hi⟩, hi'⟩
  refine ⟨null, exceptional_intersection b h A χ t Ω L orient kh closed ?_ law.2.1 ae rel
    (section_curvature t χ law Ω pos L (fun _ => rfl)) V hits (fun i => patch i)⟩
  refine ⟨(closed_restrict Ω A closed).2, fun x v => ?_⟩
  exact chart_nonneg dim L _ _ (patch x.val) x (mem x.val) v

end MMPCheck.Projective
end
