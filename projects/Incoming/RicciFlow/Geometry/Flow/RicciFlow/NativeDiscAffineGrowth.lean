/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipalTrace

/-! # Growth of a smooth source affine in the spatial derivative -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation

/-- For the state (w,Dw) use the second projection of its
spatial derivative as the Hessian. The principal directions
still depend only on w. -/
def nativeDiscLiftSource {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (p : (F × (X →L[ℝ] F)) × (X →L[ℝ] F × (X →L[ℝ] F))) : F × (X →L[ℝ] F) :=
  let h := (ContinuousLinearMap.snd ℝ F (X →L[ℝ] F)).comp p.2
  (f p.1, (fderiv ℝ f p.1).comp (p.1.2.prod h) +
    ∑ i, (h (b i)).comp ((fderiv ℝ (A i) p.1.1).comp p.1.2))

/-- It suffices to check affine dependence on each real ray
in the derivative variable. Bounds are local in the state alone. -/
def nativeDiscAffineGrowthContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (U : Set F) (f : F × (X →L[ℝ] F) → F), IsOpen U →
    ContDiffOn ℝ ∞ f (U ×ˢ univ) →
    (∀ x ∈ U, ∀ (d : X →L[ℝ] F) (r : ℝ),
      f (x, r • d) = f (x, 0) + r • (f (x, d) - f (x, 0))) →
    nativeDiscJetGrowth U f

section Affine

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "D₁" => (X →L[ℝ] F)

private theorem recover_source (f : F × D₁ → F) (x : F)
    (hf : DifferentiableAt ℝ f (x, 0))
    (h : ∀ (d : D₁) (r : ℝ), f (x, r • d) = f (x, 0) + r • (f (x, d) - f (x, 0)))
    (d : D₁) :
    f (x, d) = f (x, 0) + fderiv ℝ f (x, 0) (0, d) := by
  have hp : HasDerivAt (fun r : ℝ => (x, r • d)) (0, d) 0 := by
    simpa only [one_smul] using
      (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id' (0 : ℝ)).smul_const d)
  have hl : HasDerivAt (fun r : ℝ => f (x, r • d)) (fderiv ℝ f (x, 0) (0, d)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have hr : HasDerivAt (fun r : ℝ => f (x, r • d)) (f (x, d) - f (x, 0)) 0 := by
    rw [funext (h d)]
    simpa only [one_smul, zero_add] using! (hasDerivAt_const (0 : ℝ) (f (x, 0))).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (f (x, d) - f (x, 0)))
  rw [hl.unique hr]
  abel

private theorem affine_rate (U : Set F) (f : F × D₁ → F)
    (A : F → F) (B : F → D₁ →L[ℝ] F) (x : F) (d : D₁) (h : X →L[ℝ] D₁)
    (ho : IsOpen U) (hx : x ∈ U) (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) (he : ∀ y ∈ U, ∀ u, f (y, u) = A y + B y u)
    (v : X) :
    (fderiv ℝ f (x, d)).comp (d.prod h) v =
      fderiv ℝ A x (d v) + (B x (h v) + fderiv ℝ B x (d v) d) := by
  have h₁ : HasFDerivAt (fun p : F × D₁ => p.1) (ContinuousLinearMap.fst ℝ F D₁) (x, d) :=
    (ContinuousLinearMap.fst ℝ F D₁).hasFDerivAt
  have h₂ : HasFDerivAt (fun p : F × D₁ => p.2) (ContinuousLinearMap.snd ℝ F D₁) (x, d) :=
    (ContinuousLinearMap.snd ℝ F D₁).hasFDerivAt
  have hl : f =ᶠ[𝓝 (x, d)] (fun p => A p.1 + B p.1 p.2) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ho.mem_nhds hx)] with p hp
    exact he p.1 hp p.2
  have hd := (ha.hasFDerivAt.comp (x, d) h₁).add
    ((hb.hasFDerivAt.comp (x, d) h₁).clm_apply h₂)
  rw [hl.fderiv_eq]
  exact congrArg (fun L => L (d v, h v)) hd.fderiv

private theorem rate_norm (A : F → F) (B : F → D₁ →L[ℝ] F) (x : F) (d : D₁)
    (h : X →L[ℝ] D₁) (C : ℝ) (hc : 0 ≤ C) (h₁ : ‖B x‖ ≤ C)
    (h₂ : ‖fderiv ℝ A x‖ ≤ C) (h₃ : ‖fderiv ℝ B x‖ ≤ C)
    (v : X) (hv : ‖v‖ = 1) :
    ‖fderiv ℝ A x (d v) + (B x (h v) + fderiv ℝ B x (d v) d)‖ ≤
      2 * C * (1 + ‖d‖ ^ 2 + ‖h‖) := by
  have hd := d.le_opNorm v
  have hh := h.le_opNorm v
  rw [hv, mul_one] at hd hh
  have hu := (fderiv ℝ A x).le_of_opNorm_le_of_le h₂ hd
  have hw := (B x).le_of_opNorm_le_of_le h₁ hh
  have hm := (fderiv ℝ B x).le_of_opNorm_le_of_le h₃ hd
  have hk := (fderiv ℝ B x (d v)).le_of_opNorm_le hm d
  refine (norm_add_le _ _).trans (le_trans (add_le_add hu
    ((norm_add_le _ _).trans (add_le_add hw hk))) ?_)
  linarith only [mul_nonneg hc (sq_nonneg (‖d‖ - 1)), hc,
    mul_nonneg hc (norm_nonneg h), mul_nonneg hc (norm_nonneg d)]

end Affine

/-- Recover the linear part at zero and bound its derivative
on the compact state set before taking arbitrary derivative values. -/
theorem native_disc_affine_growth : nativeDiscAffineGrowthContract := by
  intro X F _ _ _ _ _ _ U f ho hf h K hk hu
  let A := fun x => f (x, 0)
  let B := fun x => (fderiv ℝ f (x, 0)).comp (ContinuousLinearMap.inr ℝ F (X →L[ℝ] F))
  have hs (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ f (x, 0) :=
    hf.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
  have ha (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ A x :=
    (hs x hx).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hb (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ B x :=
    (((hs x hx).fderiv_right (m := ∞) (by simp)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).clm_comp contDiffAt_const
  have he (x) (hx : x ∈ U) (d) : f (x, d) = A x + B x d :=
    recover_source f x ((hs x hx).differentiableAt (by simp)) (h x hx) d
  have hcont : ContinuousOn (fun x => ((A x, B x), (fderiv ℝ A x, fderiv ℝ B x))) K := by
    intro x hx
    have hA := ha x (hu hx)
    have hB := hb x (hu hx)
    apply ContinuousAt.continuousWithinAt
    exact ((hA.continuousAt.prodMk_nhds hB.continuousAt).prodMk_nhds
      ((hA.continuousAt_fderiv (by simp)).prodMk_nhds
        (hB.continuousAt_fderiv (by simp))))
  obtain ⟨N, hn⟩ := hk.exists_bound_of_continuousOn hcont
  let C := max N 0
  have hc : 0 ≤ C := le_max_right _ _
  refine ⟨2 * C, by positivity, ?_⟩
  intro x hx d H
  have hM := (hn x hx).trans (show N ≤ C from le_max_left _ _)
  simp only [Prod.norm_def, max_le_iff] at hM
  refine ⟨?_, ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_⟩
  · rw [he x (hu hx)]
    refine (norm_add_le _ _).trans
      ((add_le_add hM.1.1 ((B x).le_of_opNorm_le hM.1.2 d)).trans ?_)
    linarith only [hc, mul_nonneg hc (norm_nonneg d)]
  intro v hv
  rw [affine_rate U f A B x d H ho (hu hx) ((ha x (hu hx)).differentiableAt (by simp))
    ((hb x (hu hx)).differentiableAt (by simp)) he v]
  exact rate_norm A B x d H C hc hM.1.2 hM.2.1 hM.2.2 v hv

end DifferentialGeometry.PDE.RicciFlow
end
