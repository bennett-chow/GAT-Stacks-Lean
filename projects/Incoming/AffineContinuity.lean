/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OpenAffineInputs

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

open Bundle
open scoped TangentBundle

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] in
private theorem form_eval (A : Form E G 2) (V : Fin 2 → (y : G) → TangentSpace II y)
    (hv : ∀ j, Continuous (fun y => (⟨y, V j y⟩ : TangentBundle II G))) :
    Continuous (fun y => A y (fun j => V j y)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := trivializationAt E (TangentSpace II) p
  have h := (FiberBundle.continuousAt_totalSpace _ _).mp
    (A.contMDiff.continuous.continuousAt (x := p))
  have vec : ContinuousAt (fun y => fun j => (e ⟨y, V j y⟩).2) p :=
    continuousAt_pi.mpr fun j => ((FiberBundle.continuousAt_totalSpace _ _).mp
      ((hv j).continuousAt (x := p))).2
  apply (h.2.eval vec).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.eventually_mem (mem_baseSet_trivializationAt E
    (TangentSpace II) p)] with y hy
  change A y _ = (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace II) ℝ
      (Bundle.Trivial G ℝ)) p ⟨y,A y⟩).2 _
  rw [continuousAlternatingMap_trivializationAt_apply]
  change A y _ = A y (fun j => e.symmL ℝ y (e ⟨y, V j y⟩).2)
  simp only [e.symmL_apply hy, e.symm_apply_apply_mk hy]

omit [CompactSpace G] [T2Space G] [FiniteDimensional ℂ E] in
private theorem diagonal {V : (y : G) → TangentSpace II y} (A : Form E G 2)
    (hv : ContMDiff II ((II).prod II) ∞ (fun y => (⟨y, V y⟩ : TangentBundle II G))) :
    Continuous (fun y => A y ![V y, J y (V y)]) := by
  let U := fun (i : Fin 2) (y : G) => ![V y, J y (V y)] i
  apply form_eval A U
  intro i
  fin_cases i
  · exact hv.continuous
  · exact (show ContMDiff II ((II).prod II) ∞
      (fun y => (⟨y, J y (V y)⟩ : TangentBundle II G)) from
        fun y => CanonicalKahler.canonicalJ_apply_contMDiffAt V y (hv y)).continuous

omit [CompactSpace G] in
/-- Test the smooth equation on one global vector field through an
arbitrary vector. Only the logarithmic formula on the open is needed. -/
theorem extend_affine (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric II G)
    (A A₀ : Form E G 2) (χ : ι → Form E G 2) (a : ι → ℝ) (q : Sc) (l : ℝ)
    (hd : Dense (Ω : Set G))
    (eq : ∀ x ∈ Ω, ∀ v,
      l * (A₀ x ![v, J x v] - A x ![v, J x v]) =
        ricciFormAt h x v (J x v) - localDdc q x v (J x v) + ∑ i, a i * χ i x ![v, J x v]) :
    ∀ x v, l * (A₀ x ![v, J x v] - A x ![v, J x v]) =
      ricciFormAt h x v (J x v) - localDdc q x v (J x v) + ∑ i, a i * χ i x ![v, J x v] := by
  intro x v
  obtain ⟨V, hv, val⟩ := Riemannian.exists_contMDiff_vectorField_eq (I := II) x v
  have hj : ContMDiff II ((II).prod II) ∞
      (fun y => (⟨y, J y (V y)⟩ : TangentBundle II G)) :=
    fun y => CanonicalKahler.canonicalJ_apply_contMDiffAt V y (hv y)
  have hc : Continuous (fun y => ricciFormAt h y (V y) (J y (V y))) :=
    (ricciTensor_pairing_contMDiff h hj hj).continuous
  have hq : Continuous (fun y => localDdc q y (V y) (J y (V y))) := by
    simpa only [manifoldDdc_eq_localDdc] using diagonal (manifoldDdc J q q.contMDiff) hv
  have sum : Continuous (fun y => ∑ i, a i * χ i y ![V y, J y (V y)]) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (diagonal (χ i) hv)
  have full := Continuous.ext_on hd
    (continuous_const.mul ((diagonal A₀ hv).sub (diagonal A hv)))
    ((hc.sub hq).add sum) (fun y hy => eq y hy (V y))
  rw [← val]
  exact congrFun full x

end MMPCheck.Projective
end
