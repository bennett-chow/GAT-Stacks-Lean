/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSystemAbsorption
import OriginalDiscSquareRateSources

/-! # A delayed derivative bound for systems in arbitrary fixed norms -/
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

/-- The two forcing bounds involve the same physical frame.
The principal operator on the two unknowns is the same and
the bound on the Hessian enters only linearly. -/
def nativeDiscSystemGradientContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Ω : Set X) (s T : ℝ) (w : ℝ → X → F),
    let D := fun t => fderiv ℝ (w t)
    let W := Ico s T ×ˢ Ω
    IsOpen Ω → ContinuousOn (Function.uncurry w) W → ContinuousOn (Function.uncurry D) W →
    (∀ L : Set X, IsCompact L → L ⊆ Ω → ∃ R : ℝ, 1 ≤ R ∧
      ∀ t ∈ Ico s T, ∀ z ∈ L, ‖w t z‖ ≤ R ∧
      (s < t → ContDiffAt ℝ ∞ (w t) z ∧
        ∃ (g : X →L[ℝ] X →L[ℝ] ℝ) (e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
          (p : F) (q : X →L[ℝ] F),
          (∀ u, ‖u‖ ^ 2 ≤ R * g u u ∧ g u u ≤ R * ‖u‖ ^ 2) ∧
          Matrix.of (fun i j => g (e i) (e j)) = 1 ∧
          HasDerivAt (fun r => w r z) p t ∧ HasDerivAt (fun r => D r z) q t ∧
          ‖p - ∑ i, fderiv ℝ (D t) z (e i) (e i)‖ ≤ R * (1 + ‖D t z‖) ∧
          ‖q - ∑ i, fderiv ℝ (fderiv ℝ (D t)) z (e i) (e i)‖ ≤
            R * (1 + ‖D t z‖ ^ 2 + ‖fderiv ℝ (D t) z‖))) →
    ∀ K : Set X, IsCompact K → K ⊆ Ω → ∀ σ ∈ Ioo s T, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ico σ T, ∀ z ∈ K, ‖D t z‖ ≤ B

private theorem lift_rate_bound (x L P A R M J : ℝ)
    (hx : 0 ≤ x) (hp : 0 ≤ P) (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hl : L ≤ M) (hr : R ≤ M) (h : P ≤ R * A) (hj : 0 ≤ J) :
    2 * x * (L * P) - 2 * J ≤ 2 * x * (M * (M * A)) - 2 * Real.sqrt J ^ 2 := by
  rw [Real.sq_sqrt hj]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (mul_le_mul hl (h.trans (mul_le_mul_of_nonneg_right hr ha)) hp hm) (by positivity)) le_rfl

private theorem norm_by_coordinates {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F ≃L[ℝ] G) (x : F) :
    ‖x‖ ≤ ‖(B.symm : G →L[ℝ] F)‖ * ‖B x‖ := by
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
    (B.symm : G →L[ℝ] F).le_opNorm (B x)

/-- Use separate fixed coordinates on the state and on the
space of its spatial derivatives. All pointwise rates use the
same frame in the base and the same physical clock. -/
theorem native_disc_system_gradient : nativeDiscSystemGradientContract := by
  intro X F _ _ _ _ _ _ Ω s T w D W ho hw hD hdata K hK hsub σ hσ
  let G := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ (X →L[ℝ] F)))
  let A : F ≃L[ℝ] G := ContinuousLinearEquiv.ofFinrankEq (by simp [G])
  let B : (X →L[ℝ] F) ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  let V := fun t z => ‖A (w t z)‖ ^ 2
  let Y := fun t z => ‖B (D t z)‖ ^ 2
  have hv : ContinuousOn (Function.uncurry V) W :=
    (A.continuous.comp_continuousOn hw).norm.pow 2
  have hy : ContinuousOn (Function.uncurry Y) W :=
    (B.continuous.comp_continuousOn hD).norm.pow 2
  let a₀ := ‖(A : F →L[ℝ] G)‖
  let a₁ := ‖(A.symm : G →L[ℝ] F)‖
  let b₀ := ‖(B : (X →L[ℝ] F) →L[ℝ] H)‖
  let b₁ := ‖(B.symm : H →L[ℝ] X →L[ℝ] F)‖
  have h : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ico σ T, ∀ z ∈ K, Y t z ≤ L := by
    refine native_disc_interior_energy Ω s T Y V ho hy hv ?_ K hK hsub σ hσ
    intro L hL hi
    obtain ⟨R, hR, h⟩ := hdata L hL hi
    let M := max R (max (max a₀ a₁) (max b₀ b₁))
    have hr : R ≤ M := le_max_left _ _
    have ha₀ : a₀ ≤ M := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
    have ha₁ : a₁ ≤ M := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    have hb₀ : b₀ ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have hb₁ : b₁ ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
    have hm := (zero_le_one.trans hR).trans hr
    obtain ⟨C, a, c, hc, ha, hd, hV, hpair⟩ := native_disc_system_absorption M (hR.trans hr)
    refine ⟨R, C, a, c, hR, hc, ha, hd, ?_⟩
    intro t ht z hz
    have hx : ‖A (w t z)‖ ≤ M * M :=
      (A : F →L[ℝ] G).le_of_opNorm_le_of_le ha₀ ((h t ht z hz).1.trans hr)
    refine ⟨sq_nonneg _, hV _ (norm_nonneg _) hx, ?_⟩
    intro hst _
    obtain ⟨hs, g, e, p, q, hg, he, dp, dq, hp, hq⟩ := (h t ht z hz).2 hst
    have h' (u) := (hg u).2
    obtain ⟨h₀, _, h₁, u, du, hu⟩ :=
      native_disc_coercive_rate e z A w t p hs dp g R hR h' he
    have hds : ContDiffAt ℝ ∞ (D t) z := hs.fderiv_right (by simp)
    obtain ⟨h₂, h₃, h₄, v, dv, hve⟩ :=
      native_disc_coercive_rate e z B D t q hds dq g R hR h' he
    let I := ∑ i, ‖A (D t z (e i))‖ ^ 2
    let J := ∑ i, ‖B (fderiv ℝ (D t) z (e i))‖ ^ 2
    have hI : 0 ≤ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₅ : ‖D t z‖ ≤ M * M * Real.sqrt I :=
      h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul ha₁ hr (zero_le_one.trans hR) hm)
        (Real.sqrt_nonneg _))
    have h₆ : ‖fderiv ℝ (D t) z‖ ≤ M * M * Real.sqrt J :=
      h₄.trans (mul_le_mul_of_nonneg_right (mul_le_mul hb₁ hr (zero_le_one.trans hR) hm)
        (Real.sqrt_nonneg _))
    have h₇ : ‖D t z‖ ≤ M * ‖B (D t z)‖ :=
      (norm_by_coordinates B _).trans (mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _))
    have hu' := hu.trans (lift_rate_bound _ _ _ _ R M I (norm_nonneg _) (norm_nonneg _)
      (by positivity) hm ha₀ hr hp hI)
    have hv' := hve.trans (lift_rate_bound _ _ _ _ R M J (norm_nonneg _) (norm_nonneg _)
      (by positivity) hm hb₀ hr hq hJ)
    obtain ⟨hpu, hpv⟩ := hpair _ _ _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hx
      ((B : (X →L[ℝ] F) →L[ℝ] H).le_of_opNorm_le hb₀ (D t z)) h₇ h₅ h₆ hu' hv'
    rw [Real.sq_sqrt hJ] at hpu
    exact ⟨h₂, h₀, g, e, v, u, J, hg, he, dv, du, h₃, hpu, hpv⟩
  obtain ⟨L, _, hL⟩ := h
  refine ⟨b₁ * Real.sqrt L, mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  intro t ht z hz
  exact (norm_by_coordinates B _).trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (hL t ht z hz)) (norm_nonneg _))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_system_gradient))

end DifferentialGeometry.PDE.RicciFlow
end
