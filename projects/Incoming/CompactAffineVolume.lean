/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AffineContinuity

/-! # Recovering the compact affine equation from the adapted open volume -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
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
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicci
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
variable {ι : Type*} [Fintype ι]

open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints
open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest


omit [CompactSpace G] in
private theorem open_ddc {Ω : TopologicalSpace.Opens G} {f : G → ℝ}
    (hf : ∀ z ∈ Ω, ContMDiffAt II 𝓘(ℝ) ∞ f z) (x : Ω) (v : TangentSpace II x) :
    localDdc (fun z : Ω => f z.val) x v (J x v) = localDdc f x.val v (J x.val v) := by
  obtain ⟨L, hL⟩ := smooth_extension (isCompact_singleton (x := x.val)) Ω.isOpen
    (singleton_subset_iff.mpr x.property) f hf
  have eq := hL x.val rfl
  have hi : ContMDiff IC IC ∞ (Subtype.val : Ω → G) := contMDiff_subtype_val
  have comp := L.contMDiff.comp (contMDiff_subtype_val (U := Ω))
  have ha : pullback (Subtype.val : Ω → G) contMDiff_subtype_val
      (manifoldDdc J L L.contMDiff) = manifoldDdc J _ comp := by
    rw [pullback_manifoldDdc J J _
      (fun y w => canonicalRealTangentJ_mfderiv (hi.mdifferentiable (by simp) y) w)]
  have e := open_pair Ω (manifoldDdc J L L.contMDiff) x v (J x v)
  rw [ha, manifoldDdc_eq_localDdc, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen] at e
  have hsub : (⇑L ∘ (Subtype.val : Ω → G)) =ᶠ[𝓝 x] fun z => f z.val :=
    eq.comp_tendsto continuous_subtype_val.continuousAt
  rw [← localDdc_congr hsub, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x v]
  exact e.trans ((manifoldDdc_eq_localDdc L L.contMDiff x.val v (J x.val v)).trans
    (localDdc_congr eq v (J x.val v)))

omit [CompactSpace G] [T2Space G] [Fintype ι] in
private theorem sum_at (s : Finset ι) (p : ι → G → ℝ)
    (hp : ∀ i, ContMDiff II 𝓘(ℝ) ∞ (p i)) :
    ContMDiff II 𝓘(ℝ) ∞ (fun x => ∑ i ∈ s, p i x) ∧
    ∀ x (v w : TangentSpace II x), localDdc (fun y => ∑ i ∈ s, p i y) x v w =
      ∑ i ∈ s, localDdc (p i) x v w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contMDiff_const, localDdc_const 0⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hp i).add ih.1, fun x v w => ?_⟩
    rw [localDdc_add isOpen_univ (hp i).contMDiffOn ih.1.contMDiffOn (mem_univ x), ih.2]

omit [CompactSpace G] in
/-- Identify the signed divisor correction in the open volume and
carry the resulting smooth equation across its complement. -/
theorem compact_affine_volume (Ω : TopologicalSpace.Opens G) (W : Ω → ℝ)
    (h : SmoothRiemannianMetric II G) (A A₀ : Form E G 2)
    (t : ι → Sc) (χ : ι → Form E G 2) (a : ι → ℝ) (q : Sc) (l : ℝ) :
    OpenAffine Ω W h A A₀ t χ a q l := by
  rintro laws ⟨hd, pos, wt, slope⟩
  apply extend_affine Ω h A A₀ χ a q l hd
  intro y hy v
  let x : Ω := ⟨y, hy⟩
  let L := fun i (z : G) => Real.log (t i z)
  have smooth (i : ι) (z : G) (hz : z ∈ Ω) : ContMDiffAt II 𝓘(ℝ) ∞ (L i) z :=
    (Real.contDiffAt_log.mpr (pos ⟨z, hz⟩ i).ne').contMDiffAt.comp z ((t i).contMDiff z)
  let P := fun i (z : Ω) => a i * L i z.val
  have hP (i : ι) : ContMDiff II 𝓘(ℝ) ∞ (P i) :=
    contMDiff_const.mul fun z => (smooth i z.val z.property).comp z (contMDiff_subtype_val z)
  have logW : (fun z => Real.log (W z)) =
      fun z => q z.val + ∑ i, P i z := by
    funext z
    have hp (i) (_ : i ∈ Finset.univ) := Real.rpow_pos_of_pos (pos z i) (a i)
    rw [wt z, Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos hp).ne', Real.log_exp,
      Real.log_prod (fun i hi => (hp i hi).ne')]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Real.log_rpow (pos z i) (a i)
  have triv : ContMDiff II 𝓘(ℝ) ∞ (fun z : Ω => q z.val) :=
    q.contMDiff.comp contMDiff_subtype_val
  have hs := sum_at Finset.univ P hP
  let w : TangentSpace II x := v
  have hx := slope x w
  have ric : ricciFormAt (h.restrictOpen Ω) x w (J x w) = ricciFormAt h y v (J y v) := by
    unfold ricciFormAt
    rw [ricciTensor_restrictOpen, mfderiv_subtype_val_apply Ω x _,
      HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x w]
  have es (i : ι) :
      localDdc (P i) x w (J x w) = -(a i * χ i y ![v, J y v]) := by
    change localDdc (fun z : Ω => a i * L i z.val) x w (J x w) = _
    rw [localDdc_const_mul, open_ddc (smooth i)]
    exact (congrArg (a i * ·) ((laws i).2.2 y (pos x i) v)).trans (mul_neg ..)
  have eq := open_ddc (Ω := Ω) (f := q) (fun z _ => q.contMDiff z) x w
  rw [ric, logW, localDdc_add isOpen_univ triv.contMDiffOn hs.1.contMDiffOn (mem_univ x),
    hs.2, eq] at hx
  simp only [es, Finset.sum_neg_distrib] at hx
  exact hx.trans (by dsimp only [w, x]; ring)

end MMPCheck.Projective
end
