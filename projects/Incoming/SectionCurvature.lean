/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolvedStepInputs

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

open FCapacityPotentialRicciFlowProof
open private closed_restrict ddc_closed
  from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [CompactSpace G] [T2Space G] [FiniteDimensional ℂ E] in
private theorem same_diagonal (A B : Form E G 2) (ha : IsClosedReal11 A)
    (hb : IsClosedReal11 B) (eq : ∀ x v, A x ![v, J x v] = B x ![v, J x v]) : A = B := by
  have diag (x : G) (v : TangentSpace I x) :
      A.twistedBilinear J x v v = B.twistedBilinear J x v v := by
    rw [DifferentialForm.twistedBilinear_apply, DifferentialForm.twistedBilinear_apply, eq]
  have pair (x : G) (v w : TangentSpace I x) :
      A.twistedBilinear J x v w = B.twistedBilinear J x v w := by
    have h := diag x (v + w)
    simp only [map_add, _root_.add_apply] at h
    have sq (y : G) (z : TangentSpace I y) : J y (J y z) = -z :=
      canonicalRealTangentJ_sq y z
    rw [A.twistedBilinear_symm J sq ha.2 x w v, B.twistedBilinear_symm J sq hb.2 x w v] at h
    linarith only [h, diag x v, diag x w]
  ext x m
  have ident : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  have e := pair x (m 0) (-(J x (m 1)))
  rw [DifferentialForm.twistedBilinear_apply, DifferentialForm.twistedBilinear_apply,
    map_neg, show J x (J x (m 1)) = -m 1 from canonicalRealTangentJ_sq x (m 1), neg_neg] at e
  rw [ident]
  exact e

omit [CompactSpace G] [T2Space G] [IsManifold 𝓘(ℂ, E) ∞ G] in
private theorem restrict_local (Ω : TopologicalSpace.Opens G) (u : G → ℝ)
    (x : Ω) (v w : E) :
    localDdc (u ∘ (Subtype.val : Ω → G)) x v w = localDdc u x.val v w := by
  have eq : (fun z => u ((extChartAt I x.val).symm z)) =ᶠ[𝓝 (extChartAt I x.val x.val)]
      (fun z => u ((extChartAt I x).symm z).val) :=
    (Ω.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := x)).fun_comp u
  have sec : fderiv ℝ (fderiv ℝ (fun z => u ((extChartAt I x.val).symm z)))
      (extChartAt I x.val x.val) =
      fderiv ℝ (fderiv ℝ (fun z => u ((extChartAt I x).symm z).val))
        (extChartAt I x.val x.val) := eq.fderiv.fderiv_eq
  symm
  refine (localDdc_eq_modelDdc u x.val v w).trans (Eq.trans ?_
    (localDdc_eq_modelDdc _ x v w).symm)
  rw [modelDdc, sec]
  rfl

omit [CompactSpace G] [T2Space G] in
/-- The diagonal section law already determines the full pulled-back
curvature of the original logarithm on any regular subopen. -/
theorem section_curvature (t : Sc) (χ : Form E G 2) (hs : SectionLaw t χ)
    (Ω : TopologicalSpace.Opens G) (ht : ∀ x : Ω, 0 < t x.val)
    (L : C^∞⟮I, Ω; ℝ⟯) (hl : ∀ x, L x = 1 - Real.log (t x.val)) :
    pullback (Subtype.val : Ω → G) contMDiff_subtype_val χ = manifoldDdc J L L.contMDiff := by
  apply same_diagonal _ _ (closed_restrict Ω χ hs.1) (ddc_closed L)
  intro x v
  have val (w : TangentSpace I x) :
      pullback (Subtype.val : Ω → G) contMDiff_subtype_val χ x ![v, w] = χ x.val ![v, w] := by
    simp only [DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      mfderiv_subtype_val_apply]
    rfl
  let f := fun z => Real.log (t z)
  let u := f ∘ (Subtype.val : Ω → G)
  have he : ⇑L = fun z => -u z + 1 := by
    funext z
    rw [hl, sub_eq_neg_add]
    rfl
  rw [val, manifoldDdc_eq_localDdc, he, localDdc_add_const, localDdc_neg]
  erw [restrict_local (E := E) Ω f x v (J x v)]
  simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
  exact (neg_eq_iff_eq_neg.mp (hs.2.2 x.val (ht x) v).symm)

end MMPCheck.Projective
end
