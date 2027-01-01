/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingOverlap

/-! # Smooth localization with paired directional control -/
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

/-- Localize both functions near the same closed weight support. Retain the
paired energy inequality after pullback by any holomorphic parameterization. -/
def nativeDiscMarkingLocalizeContract : Prop :=
  ∀ {E A Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y] (K O : Set Y) (p : Y → A) (f g : A → ℝ) (k : ℝ),
    IsClosed K → IsOpen O → K ⊆ O →
    (∀ x ∈ O, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, A) ∞ p x ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ p x ∧
      ContDiffAt ℝ ∞ f (p x) ∧ ContDiffAt ℝ ∞ g (p x) ∧
      ∀ v, (fderiv ℝ f (p x) v) ^ 2 + (fderiv ℝ f (p x) (Complex.I • v)) ^ 2 ≤
        nativeDiscLevi g (p x) v) →
    ∃ U V : Y → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ U ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ V ∧
      (∀ᶠ x in 𝓝ˢ K, U x = f (p x) ∧ V x = g (p x) - k) ∧
      ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] (G : N → Y) (z : N),
        ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, E) 2 G z → G z ∈ K →
        ∀ v : N, (fderiv ℝ (U ∘ G) z v) ^ 2 +
          (fderiv ℝ (U ∘ G) z (Complex.I • v)) ^ 2 ≤ nativeDiscLevi (V ∘ G) z v

private theorem paired_germs {A N : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup N] [NormedSpace ℂ N] (f g : A → ℝ) (p : N → A)
    (U V : N → ℝ) (x : N) (k : ℝ) (hp : ContDiffAt ℂ 2 p x)
    (hf : ContDiffAt ℝ ∞ f (p x)) (hg : ContDiffAt ℝ ∞ g (p x))
    (h : ∀ v, (fderiv ℝ f (p x) v) ^ 2 + (fderiv ℝ f (p x) (Complex.I • v)) ^ 2 ≤
      nativeDiscLevi g (p x) v) (hu : U =ᶠ[𝓝 x] f ∘ p)
    (hv : V =ᶠ[𝓝 x] fun z => g (p z) - k) (v : N) :
    (fderiv ℝ U x v) ^ 2 + (fderiv ℝ U x (Complex.I • v)) ^ 2 ≤ nativeDiscLevi V x v := by
  have hd : fderiv ℝ V =ᶠ[𝓝 x] fderiv ℝ (g ∘ p) := by
    filter_upwards [hv.fderiv (𝕜 := ℝ)] with z hz
    rw [hz, fderiv_sub_const]
    rfl
  have he : nativeDiscLevi V x v = nativeDiscLevi (g ∘ p) x v := by
    unfold nativeDiscLevi
    rw [hd.fderiv_eq]
  have hpr := (hp.restrict_scalars ℝ).differentiableAt (by decide)
  have hp' := hp.differentiableAt (by decide)
  rw [hu.fderiv_eq, fderiv_comp x (hf.differentiableAt (by simp)) hpr,
    hp'.fderiv_restrictScalars ℝ, he, (native_disc_pullback p g x hp (hg.of_le (by simp))).2]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    map_smul] using h (fderiv ℂ p x v)

/-- A common smooth cutoff leaves both germs unchanged at the support.
Only the resulting local holomorphic composite enters the derivative proof. -/
theorem native_disc_marking_localize : nativeDiscMarkingLocalizeContract := by
  intro E A Y _ _ _ _ _ _ _ _ _ _ _ K O p f g k hK hO hsub h
  obtain ⟨a, h₀, h₁, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, E) hO.isClosed_compl hK (disjoint_left.mpr fun _ hx hy => hx (hsub hy)) (n := ⊤)
  have hglue (F : Y → ℝ) (hF : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ F x) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => a x * F x) := by
    intro x
    by_cases hx : x ∈ O
    · exact (a.contMDiff x).mul (hF x hx)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show x ∈ Oᶜ from hx))] with b hb
    rw [hb, zero_mul]
  let U := fun x => a x * f (p x)
  let V := fun x => a x * (g (p x) - k)
  have hag : ∀ᶠ x in 𝓝ˢ K, U x = f (p x) ∧ V x = g (p x) - k := by
    filter_upwards [h₁] with x hx
    simp only [U, V, hx, one_mul, and_self]
  refine ⟨U, V, hglue (f ∘ p) ?_, hglue (fun x => g (p x) - k) ?_, hag, ?_⟩
  · intro x hx
    exact (contMDiffAt_iff_contDiffAt.mpr (h x hx).2.2.1).comp x (h x hx).2.1
  · intro x hx
    exact ((contMDiffAt_iff_contDiffAt.mpr (h x hx).2.2.2.1).comp x
      (h x hx).2.1).sub contMDiffAt_const
  · intro N _ _ G z hg hz v
    obtain ⟨hp, _, hf, hg', he⟩ := h (G z) (hsub hz)
    have hc := hg.continuousAt.tendsto.eventually (hag.filter_mono (nhds_le_nhdsSet hz))
    exact paired_germs f g (p ∘ G) (U ∘ G) (V ∘ G) z k
      (contMDiffAt_iff_contDiffAt.mp ((hp.of_le (by simp)).comp z hg)) hf hg' he
      (hc.mono fun _ hx => hx.1) (hc.mono fun _ hx => hx.2) v

end DifferentialGeometry.PDE.RicciFlow
end
