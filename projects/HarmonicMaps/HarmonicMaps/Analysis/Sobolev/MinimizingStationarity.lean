/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.SourceEnergyVariation
import HarmonicMaps.Analysis.Calculus.SourcePerturbation
import HarmonicMaps.Analysis.Sobolev.CoefficientStationarity
import HarmonicMaps.Analysis.Sobolev.SourcePullback
import HarmonicMaps.MeasureTheory.LipschitzNonsingular
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Trace

/-!
# Energy minimality implies domain stationarity

Finite-coordinate source variation has derivative minus the actual domain
stress pairing for the unhalved Dirichlet energy. An ordinary minimizing map
admits the constructed compactly supported H1 source competitors with the same
trace and a.e. target constraint, so this derivative vanishes at a local minimum.

The target is an arbitrary subset of finite-dimensional Euclidean space. This
proves the domain equation in every source dimension, not the separate target
Euler--Lagrange equation. It fills the Euclidean Sobolev justification following
Chapter3, `t:stationary` and `l:stationary:source_competitors`, in revision V133;
the original smooth-flow and Riemannian argument retains its own scope.
-/

section
noncomputable section
open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology InnerProductSpace

namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

private theorem source_trace_eq_coordinate_sum (T : E →L[ℝ] E) :
    LinearMap.trace ℝ E T.toLinearMap =
      ∑ i : Fin d, (T (EuclideanSpace.single i 1)) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rfl

private theorem source_energy_derivative_eq_neg_stress
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (X : E → E) (x : E) :
    (∑ a : Fin n, (2 * ⟪(hu a).weakGrad x,
        (fderiv ℝ X x).adjoint ((hu a).weakGrad x)⟫_ℝ -
      LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap * ‖(hu a).weakGrad x‖ ^ 2)) =
      -(∑ i : Fin d, ∑ j : Fin d, weakStressEnergy hu x i j *
        (fderiv ℝ X x (EuclideanSpace.single i 1)) j) := by
  rw [← weakCoefficientStressPairing_id hu X x]
  change (∑ a : Fin n, (2 * ⟪(hu a).weakGrad x,
      (fderiv ℝ X x).adjoint ((hu a).weakGrad x)⟫_ℝ -
    LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap * ‖(hu a).weakGrad x‖ ^ 2)) =
    -(∑ a : Fin n, inner ℝ ((hu a).weakGrad x)
      (((∑ i : Fin d, (fderiv ℝ X x (EuclideanSpace.single i 1)) i) •
          ContinuousLinearMap.id ℝ E -
        (fderiv ℝ X x).comp (ContinuousLinearMap.id ℝ E) -
        (ContinuousLinearMap.id ℝ E).comp (fderiv ℝ X x).adjoint +
        (fderiv ℝ (fun _ : E => ContinuousLinearMap.id ℝ E) x) (X x))
        ((hu a).weakGrad x)))
  rw [fderiv_const_apply, source_trace_eq_coordinate_sum]
  have hadj (w : E) : inner ℝ w ((fderiv ℝ X x).adjoint w) =
      inner ℝ w (fderiv ℝ X x w) := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  simp only [zero_apply, add_zero, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hadj,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The finite-vector source energy has derivative equal to minus the actual
domain stress pairing. The scalar densities all use the same source family;
their derivative integrability follows from the original coordinate H1 data. -/
theorem hasDerivAt_sum_integral_source_energy_density
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (Φ : ℝ → E ≃ₜ E) {X : E → E} {L : ℝ≥0}
    (hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x)
    (hLipX : LipschitzWith L X) (hX : ContDiff ℝ 1 X) :
    HasDerivAt (fun t => ∑ a : Fin n, ∫ y in Ω,
      |(fderiv ℝ (Φ t).symm y).det| *
        ‖(fderiv ℝ (Φ t) ((Φ t).symm y)).adjoint ((hu a).weakGrad y)‖ ^ 2)
      (-(∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        weakStressEnergy hu x i j * (fderiv ℝ X x (EuclideanSpace.single i 1)) j))
      0 := by
  have hs (a : Fin n) := Homeomorph.hasDerivAt_integral_source_energy_density
    Φ hΦ hLipX hX (hu a).weakGrad_memLp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => (hs a).2)
  have hvalue : (∑ a : Fin n, ∫ x in Ω,
      2 * ⟪(hu a).weakGrad x, (fderiv ℝ X x).adjoint ((hu a).weakGrad x)⟫_ℝ -
        LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap * ‖(hu a).weakGrad x‖ ^ 2) =
      -(∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        weakStressEnergy hu x i j * (fderiv ℝ X x (EuclideanSpace.single i 1)) j) := by
    rw [← integral_finsetSum Finset.univ (fun a _ => (hs a).1)]
    calc
      _ = ∫ x in Ω, -(∑ i : Fin d, ∑ j : Fin d,
          weakStressEnergy hu x i j *
            (fderiv ℝ X x (EuclideanSpace.single i 1)) j) := by
        apply integral_congr_ae
        exact Eventually.of_forall (source_energy_derivative_eq_neg_stress hu X)
      _ = _ := integral_neg _
  rw [hvalue] at hsum
  exact hsum

private theorem source_integral_energy_eq_coordinate_sum
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    (∫ x in Ω, weakEnergyDensity hu x) =
      ∑ a : Fin n, ∫ x in Ω, ‖(hu a).weakGrad x‖ ^ 2 := by
  simp_rw [weakEnergyDensity_eq_sum_norm_weakGrad]
  exact integral_finsetSum Finset.univ (fun a _ => (hu a).weakGrad_memLp.norm.integrable_sq)

private theorem source_minimality_le_transported_energy [NeZero d]
    (hΩ : IsOpen Ω) (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {N : Set F} (huN : ∀ᵐ x ∂volume.restrict Ω, u x ∈ N)
    (hmin : ∀ (v : E → F) (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω),
      (∀ a, MemW01p 2 (fun x => v x a - u x a) Ω) →
      (∀ᵐ x ∂volume.restrict Ω, v x ∈ N) →
      (∫ x in Ω, weakEnergyDensity hu x) ≤ ∫ x in Ω, weakEnergyDensity hv x)
    (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ) (hi : ContDiff ℝ 1 Φ.symm)
    {K : ℝ≥0} (hK : LipschitzWith K Φ.symm)
    {C : Set E} (hC : IsCompact C) (hCΩ : C ⊆ Ω)
    (hfix : ∀ x ∉ C, Φ x = x) :
    (∫ x in Ω, weakEnergyDensity hu x) ≤
      ∑ a : Fin n, ∫ y in Ω, |(fderiv ℝ Φ.symm y).det| *
        ‖(fderiv ℝ Φ (Φ.symm y)).adjoint ((hu a).weakGrad y)‖ ^ 2 := by
  classical
  have hcoord (a : Fin n) :
      ∃ hv : MemW1pWitness 2 (fun x => u (Φ x) a) Ω,
        MemW01p 2 (fun x => u (Φ x) a - u x a) Ω ∧
        (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) =
          ∫ y in Ω, |(fderiv ℝ Φ.symm y).det| *
            ‖(fderiv ℝ Φ (Φ.symm y)).adjoint ((hu a).weakGrad y)‖ ^ 2 := by
    obtain ⟨_, _, _, hv, _, _, _, hz, _, he⟩ :=
      (hu a).exists_compC1Diffeomorph_compact_energy hΩ Φ hΦ hi hK hC hCΩ hfix
    exact ⟨hv, hz, he⟩
  choose hv hz he using hcoord
  have himage : Φ '' Ω = Ω := by
    apply Φ.toEquiv.image_eq_self_of_eqOn_compl
    intro x hx
    exact hfix x (fun hxC => hx (hCΩ hxC))
  have hmaps : MapsTo Φ Ω Ω := by
    intro x hx
    have hm : Φ x ∈ Φ '' Ω := ⟨x, hx, rfl⟩
    simpa only [himage] using hm
  have htarget : ∀ᵐ x ∂volume.restrict Ω, u (Φ x) ∈ N :=
    Φ.ae_comp_restrict_of_lipschitz_symm (volume : Measure E) hK hmaps huN
  calc
    (∫ x in Ω, weakEnergyDensity hu x) ≤
        ∫ x in Ω, weakEnergyDensity hv x := hmin (fun x => u (Φ x)) hv hz htarget
    _ = ∑ a : Fin n, ∫ x in Ω, ‖(hv a).weakGrad x‖ ^ 2 :=
      source_integral_energy_eq_coordinate_sum hv
    _ = _ := Finset.sum_congr rfl (fun a _ => he a)

/-- Energy minimality among the actual target-valued H1 competitors with
zero-trace difference implies the domain stress equation. This does not assert
the target Euler--Lagrange equation. The target is an arbitrary set: a.e.
membership is transported by the actual source homeomorphism. -/
private theorem source_isDomainStationary_of_minimality_of_neZero [NeZero d]
    (hΩ : IsOpen Ω) (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {N : Set F} (huN : ∀ᵐ x ∂volume.restrict Ω, u x ∈ N)
    (hmin : ∀ (v : E → F) (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω),
      (∀ a, MemW01p 2 (fun x => v x a - u x a) Ω) →
      (∀ᵐ x ∂volume.restrict Ω, v x ∈ N) →
      (∫ x in Ω, weakEnergyDensity hu x) ≤ ∫ x in Ω, weakEnergyDensity hv x) :
    IsDomainStationary hu := by
  classical
  intro X hX hXc hXs
  have hX1 : ContDiff ℝ 1 X := hX.of_le (by simp)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hXc hX1 one_ne_zero
  have hex (t : ℝ) : ∃ Φ : E ≃ₜ E, ‖t‖₊ * L < 1 →
      (∀ x, Φ x = x + t • X x) ∧ LipschitzWith (1 - ‖t‖₊ * L)⁻¹ Φ.symm ∧
      (∀ x ∉ tsupport X, Φ x = x) := by
    by_cases ht : ‖t‖₊ * L < 1
    · obtain ⟨Φ, hf, _, hi, hfix, _⟩ := hL.exists_homeomorph_add_smul t ht
      refine ⟨Φ, fun _ => ⟨hf, hi, ?_⟩⟩
      intro x hx
      exact (hfix x (fun hs => hx (subset_tsupport X hs))).1
    · exact ⟨Homeomorph.refl E, fun ht' => False.elim (ht ht')⟩
  choose Φ hchosen using hex
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖₊ * L < 1 := by
    have hc : Continuous (fun t : ℝ => ‖t‖₊ * L) := continuous_nnnorm.mul_const L
    have hp : ‖(0 : ℝ)‖₊ * L < 1 := by simp
    exact hc.continuousAt.eventually (eventually_lt_nhds hp)
  have hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x := by
    filter_upwards [hsmall] with t ht
    exact (hchosen t ht).1
  let energy (t : ℝ) : ℝ := ∑ a : Fin n, ∫ y in Ω,
    |(fderiv ℝ (Φ t).symm y).det| *
      ‖(fderiv ℝ (Φ t) ((Φ t).symm y)).adjoint ((hu a).weakGrad y)‖ ^ 2
  have hzero : (Φ 0 : E → E) = id := by
    funext x
    simpa only [zero_smul, add_zero, id_eq] using hΦ.self_of_nhds x
  have hizero : ((Φ 0).symm : E → E) = id := by
    funext y
    have hh := (Φ 0).apply_symm_apply y
    rw [hzero] at hh
    exact hh
  have henergy0 : energy 0 = ∫ x in Ω, weakEnergyDensity hu x := by
    rw [source_integral_energy_eq_coordinate_sum hu]
    apply Finset.sum_congr rfl
    intro a _
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    rw [hizero, hzero]
    simp only [fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id, abs_one, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, one_mul]
  have hlocal : IsLocalMin energy 0 := by
    filter_upwards [hsmall] with t ht
    rw [henergy0]
    obtain ⟨hf, hi, hfix⟩ := hchosen t ht
    obtain ⟨hforward, hinverse, _, _, _, _⟩ :=
      (Φ t).contDiff_symm_of_eq_add_smul t hf hX1 hL ht
    exact source_minimality_le_transported_energy hΩ hu huN hmin (Φ t)
      hforward hinverse hi hXc hXs hfix
  have hderiv : HasDerivAt energy
      (-(∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        weakStressEnergy hu x i j * (fderiv ℝ X x (EuclideanSpace.single i 1)) j)) 0 :=
    hasDerivAt_sum_integral_source_energy_density hu Φ hΦ hL hX1
  exact neg_eq_zero.mp (hlocal.hasDerivAt_eq_zero hderiv)

/-- Ordinary target-constrained H1 minimality with zero-trace differences implies
the domain stress equation in every source dimension. In dimension zero the
stress sum is empty; positive dimensions use the actual source competitors. -/
theorem isDomainStationary_of_minimality
    (hΩ : IsOpen Ω) (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {N : Set F} (huN : ∀ᵐ x ∂volume.restrict Ω, u x ∈ N)
    (hmin : ∀ (v : E → F) (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω),
      (∀ a, MemW01p 2 (fun x => v x a - u x a) Ω) →
      (∀ᵐ x ∂volume.restrict Ω, v x ∈ N) →
      (∫ x in Ω, weakEnergyDensity hu x) ≤ ∫ x in Ω, weakEnergyDensity hv x) :
    IsDomainStationary hu := by
  by_cases hd : d = 0
  · subst d
    intro X _ _ _
    simp
  · let : NeZero d := ⟨hd⟩
    exact source_isDomainStationary_of_minimality_of_neZero hΩ hu huN hmin

end DeGiorgi
end

end
