/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipalTrace
import OriginalDiscSpatialRateSources

/-! # A uniform derivative estimate for a system with variable principal directions -/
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

/-- Differentiate the actual system before changing to a
pointwise physical frame. No differentiated law is an input. -/
def nativeDiscVariableGradientContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ)
    (s T : ℝ) (Ω : Set X) (U : Set F),
    nativeDiscJetSystem b A f w g s T Ω U → nativeDiscJetGrowth U f →
    ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖fderiv ℝ (w t) z‖ ≤ B

private theorem coefficient_terms {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} (b : Fin m → X)
    (H : X →L[ℝ] X →L[ℝ] F) (A : Fin m → X →L[ℝ] X) (R : ℝ)
    (ha : ∀ i, ‖A i‖ ≤ R) :
    ‖∑ i, (H (b i)).comp (A i)‖ ≤ (∑ i, ‖b i‖) * R * ‖H‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine ((H (b i)).opNorm_comp_le (A i)).trans ?_
  rw [show ‖b i‖ * R * ‖H‖ = ‖H‖ * ‖b i‖ * R by ring]
  exact mul_le_mul (H.le_opNorm _) (ha i) (norm_nonneg _) (by positivity)

private theorem increase_order {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X →L[ℝ] X →L[ℝ] ℝ) (R M : ℝ) (hr : 1 ≤ R) (hm : R ≤ M)
    (h : ∀ u, ‖u‖ ^ 2 ≤ R * g u u ∧ g u u ≤ R * ‖u‖ ^ 2) (u : X) :
    ‖u‖ ^ 2 ≤ M * g u u ∧ g u u ≤ M * ‖u‖ ^ 2 := by
  have h₀ : 0 ≤ g u u :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h u).1) (zero_lt_one.trans_le hr)
  exact ⟨(h u).1.trans (mul_le_mul_of_nonneg_right hm h₀),
    (h u).2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩

/-- The physical frame is picked after the point, at both
orders simultaneously. Its derivatives never occur. -/
theorem native_disc_variable_gradient : nativeDiscVariableGradientContract := by
  intro X F _ _ _ _ _ _ b A f w g s T Ω U hsys hgrowth L hL hsub σ hσ
  obtain ⟨ho, hu, ha, hf, hw, he, hbounds⟩ := hsys
  obtain ⟨r, hsr, hrσ⟩ := exists_between hσ.1
  have hrt := hrσ.trans hσ.2
  have hI : Ico r T ⊆ Ioo s T := fun _ ht => ⟨hsr.trans_le ht.1, ht.2⟩
  let D := fun t => fderiv ℝ (w t)
  let H := fun t => fderiv ℝ (D t)
  have hD : ContDiffOn ℝ ∞ (Function.uncurry D) (Ioo s T ×ˢ Ω) :=
    hw.fderiv_snd ho (by simp)
  have hW := Set.prod_mono hI (Subset.refl Ω)
  refine native_disc_system_gradient Ω r T w ho (hw.continuousOn.mono hW)
    (hD.continuousOn.mono hW) ?_ L hL hsub σ ⟨hrσ, hσ.2⟩
  intro V hv hvΩ
  obtain ⟨K, hK, hKU, R, hR, h⟩ := hbounds V hv hvΩ r ⟨hsr, hrt⟩
  obtain ⟨C, hC, hcost⟩ := hgrowth K hK hKU
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  let B := (∑ i, ‖b i‖) * R
  have hB : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (zero_le_one.trans hR)
  let M := max N (max R (C + B))
  have hr : R ≤ M := le_max_of_le_right (le_max_left _ _)
  have hm : C + B ≤ M := le_max_of_le_right (le_max_right _ _)
  refine ⟨M, hR.trans hr, ?_⟩
  intro t ht z hz
  obtain ⟨hk, hell, ⟨e, hframe⟩, hder⟩ := h t ht z hz
  refine ⟨(hN _ hk).trans (le_max_left _ _), ?_⟩
  intro _
  have ht' := hI ht
  have hz' := hvΩ hz
  have hs : ContDiffAt ℝ ∞ (w t) z :=
    (hw.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds ⟨ht', hz'⟩)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hA (i) : DifferentiableAt ℝ (A i) (w t z) :=
    ((ha i).contDiffAt (hu.mem_nhds (hKU hk))).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ f (w t z, D t z) :=
    (hf.contDiffAt ((hu.prod isOpen_univ).mem_nhds ⟨hKU hk, mem_univ _⟩)).differentiableAt
      (by simp)
  have dp := (he t ht' z hz').2.2
  have dq := native_disc_prolongation (fun i => b i) A f w (Ioo s T) Ω isOpen_Ioo ho hw
    (fun u htu y hy => (he u htu y hy).2.2) t ht' z hz' hA hF
  refine ⟨hs, g t z, e, _, _, increase_order _ _ _ hR hr hell, hframe, dp, dq, ?_, ?_⟩
  · have htrace := native_disc_principal_trace b e (g t z) _ hframe (he t ht' z hz').2.1
      (H t z)
    erw [htrace, add_sub_cancel_left]
    exact (hcost _ hk _ (H t z)).1.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hB).trans hm) (by positivity))
  · have htrace := native_disc_principal_trace b e (g t z) _ hframe (he t ht' z hz').2.1
      (fderiv ℝ (H t) z)
    erw [htrace, add_assoc, add_sub_cancel_left]
    have hb (i) : ‖(fderiv ℝ (A i) (w t z)).comp (D t z)‖ ≤ R := by
      unfold D
      rw [← fderiv_comp z (hA i) (hs.differentiableAt (by simp))]
      exact hder i
    have hv' := coefficient_terms (fun i => b i) (H t z) _ R hb
    have hlin := (hcost _ hk (D t z) (H t z)).2
    refine (norm_add_le _ _).trans ((add_le_add hlin hv').trans ?_)
    have hc : ‖H t z‖ ≤ 1 + ‖D t z‖ ^ 2 + ‖H t z‖ :=
      le_add_of_nonneg_left (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hB)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_variable_gradient))

end DifferentialGeometry.PDE.RicciFlow
end
