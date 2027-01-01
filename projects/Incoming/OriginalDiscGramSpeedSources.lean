/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGramSpeed
import OriginalDiscPrimitiveRateSources

/-! # Terminal primitives of the physical volume speed -/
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

/-- Integrate the volume speed of the same metric system, allowing
an arbitrary fixed smooth spatial normalization. -/
def nativeDiscVolumePrimitiveContract : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (G : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ) (s T : ℝ) (Ω : Set X)
    (w : ℝ → X → ℝ) (h : X → ℝ),
    s < T → nativeDiscJetSystem b (nativeDiscDual b) (nativeDiscMetricSource b) G G s T Ω
      {g | g.IsInvertible} →
    (∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖fderiv ℝ (G t) z‖ ≤ B) →
    ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo s T ×ˢ Ω) → ContDiffOn ℝ ∞ h Ω →
    (∀ t ∈ Ioo s T, ∀ z ∈ Ω, HasDerivAt (fun r => w r z)
      (2 * Real.log (Real.sqrt (Matrix.of (fun i j => G t z (b i) (b j))).det) + h z) t) →
    ∃ v : X → ℝ, ContDiffOn ℝ ∞ v Ω ∧ TendstoLocallyUniformlyOn w v (𝓝[<] T) Ω ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (w t))
        (iteratedFDeriv ℝ k v) (𝓝[<] T) Ω ∧
      ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L,
          ‖iteratedFDeriv ℝ k v z - iteratedFDeriv ℝ k (w t) z‖ ≤ B * (T - t)

open private represented rep_estimates rep_mixed from OriginalDiscJetChainSources

universe u

private theorem gram_bound {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (G : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ) (s T : ℝ) (Ω : Set X)
    (hs : nativeDiscJetSystem b (nativeDiscDual b) (nativeDiscMetricSource b) G G s T Ω
      {g | g.IsInvertible})
    (hf : ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖fderiv ℝ (G t) z‖ ≤ B)
    (φ : (X →L[ℝ] X →L[ℝ] ℝ) → ℝ) (hφ : ContDiffOn ℝ ∞ φ {g | g.IsInvertible})
    (k : ℕ) (L : Set X) (hL : IsCompact L) (hl : L ⊆ Ω) (σ : ℝ) (hσ : σ ∈ Ioo s T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖iteratedFDeriv ℝ k (φ ∘ G t) z‖ ≤ B := by
  let e : ℝ ≃ₗᵢ[ℝ] ULift.{u} ℝ := (LinearIsometryEquiv.ulift ℝ ℝ).symm
  have hr : represented.{u, 0} b G s T Ω (fun t => e ∘ (φ ∘ G t)) :=
    ⟨X →L[ℝ] X →L[ℝ] ℝ, inferInstance, inferInstance, inferInstance, nativeDiscDual b,
      nativeDiscMetricSource b, G, _, e ∘ φ, hs, hf, e.contDiff.comp_contDiffOn hφ,
      fun _ _ _ _ => rfl⟩
  have hb := (rep_estimates (rep_mixed hr k 0)).2 L hL hl σ hσ
  simpa only [iteratedDeriv_zero, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left] using hb

/-- Use compact ranges for the moving part and spatial smoothness
for the fixed part. No uniform estimate at the initial clock is used. -/
theorem native_disc_volume_primitive : nativeDiscVolumePrimitiveContract := by
  intro X _ _ _ b G s T Ω w h hst hs hf hw hh he
  let φ := fun A : X →L[ℝ] X →L[ℝ] ℝ =>
    2 * Real.log (Real.sqrt (Matrix.of (fun i j => A (b i) (b j))).det)
  have hφ : ContDiffOn ℝ ∞ φ {g | g.IsInvertible} := native_disc_gram_speed b
  have ho := hs.1
  refine native_disc_primitive_limit w (fun t => (φ ∘ G t) + h) s T Ω hst ho hw he ?_
  intro k K hK hsub σ hσ
  obtain ⟨B, hb, hB⟩ := gram_bound b G s T Ω hs hf φ hφ k K hK hsub σ hσ
  have hc : ContinuousOn (iteratedFDeriv ℝ k h) Ω :=
    (hh.continuousOn_iteratedFDerivWithin (m := k) (by simp) ho.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen k ho).symm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨B + max C 0, add_nonneg hb (le_max_right _ _), ?_⟩
  intro t ht z hz
  have ht' : t ∈ Ioo s T := ⟨hσ.1.trans_le ht.1, ht.2⟩
  have hg : ContDiffOn ℝ ∞ (G t) Ω :=
    hs.2.2.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => ⟨ht', hy⟩)
  have hm : ContDiffOn ℝ ∞ (φ ∘ G t) Ω :=
    hφ.comp hg (fun y hy => (hs.2.2.2.2.2.1 t ht' y hy).1)
  have hn := ho.mem_nhds (hsub hz)
  rw [iteratedFDeriv_add_apply ((hm.contDiffAt hn).of_le (by simp))
    ((hh.contDiffAt hn).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hB t ht z hz) ((hC z hz).trans (le_max_left _ _)))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_volume_primitive))

end DifferentialGeometry.PDE.RicciFlow
end
