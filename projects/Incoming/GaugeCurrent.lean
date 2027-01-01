/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming weak initial condition.
-/
import GaugeIntegrable

/-! # The initial current under a smooth change of background

For the ordered pair (v,w), polarize the Levi identity at v + i w.
Integration by parts then transfers the smooth correction to the test.
Only the pullback germ near the support of the test is needed.
-/

open Bundle Manifold ComplexManifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
open FCapacityPotentialRicciFlowProof
open private canonicalJ_in_preferred_coordinates from
  RicciFlow.Analysis.Complex.CanonicalRealTangentJMap

noncomputable section
namespace MMPCheck

open private scalar_chart_extension from ScalarCoefficient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := V)

omit [FiniteDimensional ℂ E] in
private theorem gauge_model_polarization {F : E → ℝ} {z : E}
    (h : ContDiffAt ℝ 2 F z) (v w : E) :
    nativeDiscLevi F z (v + Complex.I • w) =
      nativeDiscLevi F z v + nativeDiscLevi F z w - 2 * modelDdc F z v w := by
  have hs := h.isSymmSndFDerivAt (by simp)
  simp only [nativeDiscLevi, modelDdc, smul_add, smul_smul, Complex.I_mul_I,
    neg_one_smul, map_add, map_neg, _root_.add_apply, _root_.neg_apply]
  rw [hs (Complex.I • v) w, hs (Complex.I • w) v]
  ring

omit [FiniteDimensional ℂ E] in
private theorem gauge_form_polarization (B : DifferentialForm II V 2)
    (hB : FCapacityCanonicalApproximation.IsReal11 B)
    (x : V) (v w : TangentSpace II x) :
    B x ![v + J x w, J x (v + J x w)] =
      B x ![v, J x v] + B x ![w, J x w] - 2 * B x ![v, w] := by
  rw [map_add, canonicalRealTangentJ_sq, ← B.toBilinear_apply]
  simp only [map_add, map_neg, _root_.add_apply, DifferentialForm.toBilinear_apply]
  rw [hB x w v, form_swap B x v w, form_swap B x w (J x w)]
  ring

/-- The model coefficient equals the pullback coefficient on every ordered pair. -/
theorem gauge_current_component (a : C^∞⟮II, V; ℝ⟯) {ψ : E → V} {F : E → ℝ} {z : E}
    (hψ : ContMDiffAt IC IC ∞ ψ z) (hF : F =ᶠ[𝓝 z] (⇑a ∘ ψ)) (v w : E) :
    modelDdc F z v w = currentComponent (manifoldDdc J a a.contMDiff) ψ v w z := by
  let d := mfderiv II II ψ z
  let B := manifoldDdc J a a.contMDiff
  have e := canonicalRealTangentJ_mfderiv (hψ.mdifferentiableAt (by simp)) w
  have hJ := canonicalJ_in_preferred_coordinates (E := E) (M := E) z w
  erw [hJ] at e
  have hadd : d (v + Complex.I • w) = d v + J (ψ z) (d w) := by
    exact (map_add d v (Complex.I • w)).trans (congrArg (d v + ·) e)
  have hdiag (u : E) : nativeDiscLevi F z u = B (ψ z) ![d u, J (ψ z) (d u)] :=
    (native_disc_intrinsic_levi a ψ z F hψ hF).2 u
  have hp := gauge_model_polarization (native_disc_intrinsic_levi a ψ z F hψ hF).1 v w
  rw [hdiag, hdiag, hdiag, hadd, gauge_form_polarization B
    (FCapacityCanonicalApproximation.isReal11_manifoldDdc a.contMDiff)] at hp
  change _ = B (ψ z) ![d v, d w]
  linarith only [hp]

/-- The smooth change in the background and its distributional pairing agree.
The parametrization is allowed to be arbitrary outside D. -/
theorem gauge_current_parts (a : C^∞⟮II, V; ℝ⟯) (D : Set E) (ψ : E → V)
    (ho : IsOpen D) (hψ : ∀ z ∈ D, ContMDiffAt IC IC ∞ ψ z)
    (v w : E) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hs : tsupport η ⊆ D) :
    (∫ z, a (ψ z) * modelDdc η z v w ∂modelHaar) =
      ∫ z, currentComponent (manifoldDdc J a a.contMDiff) ψ v w z * η z ∂modelHaar := by
  have hcomp : ContDiffOn ℝ ∞ (⇑a ∘ ψ) (interior D) := by
    intro z hz
    have hc := hψ z (interior_subset hz)
    have hr : ContMDiffAt II II ∞ ψ z := by
      rw [contMDiffAt_iff] at hc ⊢
      refine ⟨hc.1, ?_⟩
      simpa only [mfld_simps] using hc.2.restrict_scalars ℝ
    exact (contMDiffAt_iff_contDiffAt.mp ((a.contMDiff _).comp z hr)).contDiffWithinAt
  obtain ⟨F, hF, he⟩ := scalar_chart_extension hcomp hk (by rwa [ho.interior_eq])
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [← integral_const_mul, ← integral_const_mul]
  refine Eq.trans ?_ ((current_transpose_parts_ddc (μ := modelHaar) hF hη hk v w).trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    by_cases hz : z ∈ tsupport η
    · rw [(he z hz).self_of_nhds, Function.comp_apply, current_transpose_ddc hη]
      ring
    have hzero := current_transpose_zero_off v w hz
    rw [current_transpose_ddc hη] at hzero
    rw [current_transpose_zero_off v w hz, mul_zero, mul_left_comm, hzero, mul_zero]
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    by_cases hz : z ∈ tsupport η
    · rw [gauge_current_component a (hψ z (hs hz)) (he z hz), mul_assoc]
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero, mul_zero]

/-- Changing A by ddᶜa and subtracting a from the bounded initial potential
leaves all the original two-slot weak limits unchanged. -/
theorem weak_initial_gauge [T2Space V] [SigmaCompactSpace V]
    {ωₜ : ℝ → DifferentialForm II V 2} {A : DifferentialForm II V 2} {u : V → ℝ}
    (hw : WeakInitialForms ωₜ A u) (a : C^∞⟮II, V; ℝ⟯)
    (ha : ∃ L : ℝ, ∀ v, |a v| ≤ L) (hu : UpperSemicontinuous u)
    (hub : ∃ L : ℝ, ∀ v, |u v| ≤ L) :
    WeakInitialForms ωₜ (A + manifoldDdc J a a.contMDiff) (fun x => u x - a x) := by
  intro D ψ ho hi hψ v w η hη hk hs
  let B := manifoldDdc J a a.contMDiff
  have hA := gauge_form_integrable A D ψ ho hψ v w η hη hk hs
  have hB := gauge_form_integrable B D ψ ho hψ v w η hη hk hs
  have hU := gauge_pair_integrable u hu hub D ψ ho hψ v w η hη hk hs
  have hV := gauge_pair_integrable (⇑a) a.contMDiff.continuous.upperSemicontinuous ha
    D ψ ho hψ v w η hη hk hs
  have hsum (z : E) : currentComponent (A + manifoldDdc J a a.contMDiff) ψ v w z =
      currentComponent A ψ v w z + currentComponent B ψ v w z := rfl
  have hp : (∫ z, a (ψ z) * modelDdc η z v w ∂modelHaar) =
      ∫ z, currentComponent B ψ v w z * η z ∂modelHaar :=
    gauge_current_parts a D ψ ho (fun z hz => (hψ z hz).1) v w η hη hk hs
  simp only [hsum, add_mul, sub_mul]
  rw [integral_add hA hB, integral_sub hU hV, hp]
  rw [add_assoc, add_comm _ (_ - _), sub_add_cancel]
  exact hw D ψ ho hi hψ v w η hη hk hs

end MMPCheck
end
