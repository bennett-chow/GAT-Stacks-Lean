/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTimeLimit
import OriginalDiscJetChainSources

/-! # The same smooth terminal limit for every spatial derivative -/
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

universe u v

/-- The limit of each derivative is the actual derivative of
one smooth limit, with a local linear terminal error. -/
def nativeDiscSmoothLimitContract : Prop :=
  ∀ {X : Type u} {F : Type (max u v)}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ)
    (s T : ℝ) (Ω : Set X) (U : Set F),
    s < T → nativeDiscJetSystem b A f w g s T Ω U →
    (∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖fderiv ℝ (w t) z‖ ≤ B) →
    ∃ v : X → F, ContDiffOn ℝ ∞ v Ω ∧ TendstoLocallyUniformlyOn w v (𝓝[<] T) Ω ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (w t))
        (iteratedFDeriv ℝ k v) (𝓝[<] T) Ω ∧
      ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L,
          ‖iteratedFDeriv ℝ k v z - iteratedFDeriv ℝ k (w t) z‖ ≤ B * (T - t)

private theorem terminal_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s T : ℝ} {Ω : Set X}
    (w : ℝ → X → Y) (v : X → Y) (D : X → X →L[ℝ] Y)
    (hst : s < T) (ho : IsOpen Ω)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo s T ×ˢ Ω))
    (hw : TendstoLocallyUniformlyOn w v (𝓝[<] T) Ω)
    (hd : TendstoLocallyUniformlyOn (fun t => fderiv ℝ (w t)) D (𝓝[<] T) Ω)
    (x : X) (hx : x ∈ Ω) : HasFDerivAt v (D x) x := by
  have h := tendstoLocallyUniformlyOn_iff_filter.mp hd x hx
  rw [ho.nhdsWithin_eq hx] at h
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := w) h ?_ ?_
  · filter_upwards [prod_mem_prod (Ioo_mem_nhdsLT hst) (ho.mem_nhds hx)] with p hp
    have h₁ : ContDiffAt ℝ ∞ (Function.uncurry w) (p.1, p.2) :=
      hs.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds hp)
    have ht : ContDiffAt ℝ ∞ (w p.1) p.2 :=
      h₁.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    exact (ht.differentiableAt (by simp)).hasFDerivAt
  · filter_upwards [ho.mem_nhds hx] with y hy using hw.tendsto_at hy

/-- Take the full left limit for each derivative before
identifying it by local uniform convergence. The same field
at order zero realizes every higher order. -/
theorem native_disc_smooth_limit : nativeDiscSmoothLimitContract := by
  intro X F _ _ _ _ _ _ b A f w g s T Ω U hst hsys hfirst
  have ho := hsys.1
  have hm := native_disc_mixed_jets b A f w g s T Ω U hsys hfirst
  let W := fun (k : ℕ) (t : ℝ) => iteratedFDeriv ℝ k (w t)
  have hs (k : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (W k)) (Ioo s T ×ˢ Ω) := by
    simpa only [iteratedDeriv_zero] using (hm k 0).1
  have hl (k : ℕ) := by
    have hb := (hm k 1).2
    simp only [iteratedDeriv_one] at hb
    let : CompleteSpace F := FiniteDimensional.complete ℝ F
    exact native_disc_time_limit (W k) s T Ω hst ho (hs k) hb
  choose V hcont hv hr using hl
  let L := continuousMultilinearCurryFin0 ℝ X F
  let v := L ∘ V 0
  have hw : TendstoLocallyUniformlyOn w v (𝓝[<] T) Ω := by
    refine (L.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hv 0)).congr ?_
    intro t z _
    exact L.apply_symm_apply _
  have hd (k : ℕ) (x : X) (hx : x ∈ Ω) :
      HasFDerivAt (V k) (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => X) F (V (k + 1) x)) x := by
    let P := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) F
    exact terminal_derivative (W k) (V k) (P ∘ V (k + 1)) hst ho (hs k) (hv k)
      (P.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hv (k + 1))) x hx
  have he (k : ℕ) : EqOn (V k) (iteratedFDeriv ℝ k v) Ω := by
    induction k with
    | zero =>
      intro x _
      exact (L.symm_apply_apply _).symm
    | succ k ih =>
      intro x hx
      let P := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) F
      have h₁ : V k =ᶠ[𝓝 x] iteratedFDeriv ℝ k v := by
        filter_upwards [ho.mem_nhds hx] with y hy using ih hy
      apply P.injective
      exact (hd k x hx).fderiv.symm.trans h₁.fderiv_eq
  refine ⟨v, ?_, hw, fun k => ⟨(hv k).congr_right (he k), ?_⟩⟩
  · apply contDiffOn_of_differentiableOn
    intro k _
    have h : DifferentiableOn ℝ (V k) Ω :=
      fun x hx => (hd k x hx).differentiableAt.differentiableWithinAt
    exact h.congr ((iteratedFDerivWithin_of_isOpen k ho).trans (he k).symm)
  intro K hK hsub σ hσ
  obtain ⟨B, hb, hB⟩ := hr k K hK hsub σ hσ
  refine ⟨B, hb, ?_⟩
  intro t ht z hz
  rw [← he k (hsub hz)]
  exact hB t ht z hz

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_smooth_limit))

end DifferentialGeometry.PDE.RicciFlow
end
