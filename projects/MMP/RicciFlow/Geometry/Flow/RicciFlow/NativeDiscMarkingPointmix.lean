/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpullratio
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineLevi
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullback

/-! # Strict ambient positivity at an earlier terminal clock -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- A positive ambient representative in the source chart with the exact
interpolated Levi form in the resolution chart. -/
def nativeDiscPointMixedChart {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    (ψ : E → A) (ρ : E → B) (P : A → ℝ) (Q : B → ℝ) (x : E) (θ : ℝ) : Prop :=
  ∃ R : A → ℝ, ∀ᶠ z in 𝓝 x,
    R (ψ z) = (1 - θ) * P (ψ z) + θ * Q (ρ z) ∧ ContDiffAt ℝ 2 R (ψ z) ∧
    (∀ v, v ≠ 0 → 0 < nativeDiscLevi R (ψ z) v) ∧
    ∀ w, nativeDiscLevi (R ∘ ψ) z w =
      (1 - θ) * nativeDiscLevi (P ∘ ψ) z w + θ * nativeDiscLevi (Q ∘ ρ) z w

/-- Only the source ambient potential must be strictly positive.
Both spatial maps may have a kernel, including at the center. -/
def nativeDiscMarkingPointmixContract : Prop :=
  ∀ {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (ψ : E → A) (ρ : E → B) (P : A → ℝ) (Q : B → ℝ) (x : E),
    nativeDiscPointRatioGerm ψ ρ x →
    (∀ᶠ z in 𝓝 x, ContDiffAt ℂ 2 ψ z ∧ ContDiffAt ℝ 2 P (ψ z) ∧
      (∀ v, v ≠ 0 → 0 < nativeDiscLevi P (ψ z) v) ∧
      ContDiffAt ℝ 2 Q (ρ z) ∧ ∀ v, 0 ≤ nativeDiscLevi Q (ρ z) v) →
    ∀ θ ∈ Ioo (0 : ℝ) 1, nativeDiscPointMixedChart ψ ρ P Q x θ

private lemma levi_mix {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (P Q : A → ℝ) (θ : ℝ) (x : A)
    (hp : ContDiffAt ℝ 2 P x) (hq : ContDiffAt ℝ 2 Q x) (w : A) :
    nativeDiscLevi (fun y => (1 - θ) * P y + θ * Q y) x w =
      (1 - θ) * nativeDiscLevi P x w + θ * nativeDiscLevi Q x w := by
  have h := (native_disc_affine_levi (fun _ => 0) P x (1 - θ) 0 contDiffAt_const hp).2 w
  have hz : nativeDiscLevi (fun _ : A => 0) x w = 0 := by simp [nativeDiscLevi]
  simp only [hz, zero_add, add_zero] at h
  have h' := (native_disc_affine_levi (fun y => (1 - θ) * P y) Q x θ 0
    (contDiffAt_const.mul hp) hq).2 w
  simpa only [add_zero, h] using h'

/-- Work in the ambient source space for the sign. Pull back the value
identity on a neighborhood for the exact second derivative. -/
theorem native_disc_marking_pointmix : nativeDiscMarkingPointmixContract := by
  intro E A B _ _ _ _ _ _ ψ ρ P Q x hr h θ hθ
  obtain ⟨G, hG, he⟩ := hr
  let R := fun y => (1 - θ) * P y + θ * Q (G y)
  have hc : ContinuousAt ψ x := h.self_of_nhds.1.continuousAt
  have hval : (R ∘ ψ) =ᶠ[𝓝 x] fun z => (1 - θ) * P (ψ z) + θ * Q (ρ z) := by
    filter_upwards [he] with z hz
    change G (ψ z) = ρ z at hz
    simp only [Function.comp_apply, R, hz]
  refine ⟨R, ?_⟩
  filter_upwards [h, hc.eventually hG, eventually_eventually_nhds.mpr he,
    eventually_eventually_nhds.mpr hval] with z hz hGz hez hev
  change G ∘ ψ =ᶠ[𝓝 z] ρ at hez
  change (R ∘ ψ) =ᶠ[𝓝 z] fun t => (1 - θ) * P (ψ t) + θ * Q (ρ t) at hev
  obtain ⟨hψ, hp, hpos, hq, hnn⟩ := hz
  have hgz : ContDiffAt ℂ 2 G (ψ z) := hGz.of_le (by simp)
  have hρ : ContDiffAt ℂ 2 ρ z := (hgz.comp z hψ).congr_of_eventuallyEq hez.symm
  have he' : ρ z = G (ψ z) := hez.self_of_nhds.symm
  have hq' := hq
  rw [he'] at hq' hnn
  obtain ⟨hs, hL⟩ := native_disc_pullback G Q (ψ z) hgz hq'
  refine ⟨hev.self_of_nhds, (contDiffAt_const.mul hp).add (contDiffAt_const.mul hs), ?_, ?_⟩
  · intro v hv
    rw [show R = (fun y => (1 - θ) * P y + θ * (Q ∘ G) y) from rfl,
      levi_mix P (Q ∘ G) θ _ hp hs, hL]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hθ.2) (hpos v hv))
      (mul_nonneg hθ.1.le (hnn _))
  intro w
  refine Eq.trans ?_ (levi_mix (P ∘ ψ) (Q ∘ ρ) θ z (native_disc_pullback ψ P z hψ hp).1
    (native_disc_pullback ρ Q z hρ hq).1 w)
  unfold nativeDiscLevi
  rw [(hev.fderiv (𝕜 := ℝ)).fderiv_eq]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
