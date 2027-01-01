/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMetricSystem

/-! # Spatial and time derivatives of smooth functions of a parabolic state -/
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

/-- A fixed smooth function of the state has a spatial
derivative and a time derivative given by smooth functions
of the twice enlarged state on the same cylinder. -/
def nativeDiscJetChainContract : Prop :=
  ∀ {X F Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ)
    (s T : ℝ) (Ω : Set X) (U : Set F) (φ : F → Y) (u : ℝ → X → Y),
    nativeDiscJetSystem b A f w g s T Ω U → ContDiffOn ℝ ∞ φ U →
    (∀ t ∈ Ioo s T, ∀ z ∈ Ω, u t z = φ (w t z)) →
    let V := U ×ˢ (univ : Set (X →L[ℝ] F))
    let J := fun t z => (w t z, fderiv ℝ (w t) z)
    ∃ R : (F × (X →L[ℝ] F)) × (X →L[ℝ] F × (X →L[ℝ] F)) → (X →L[ℝ] Y) × Y,
      ContDiffOn ℝ ∞ R (V ×ˢ univ) ∧ ∀ t ∈ Ioo s T, ∀ z ∈ Ω,
        let p := (J t z, fderiv ℝ (J t) z)
        HasFDerivAt (u t) (R p).1 z ∧ HasDerivAt (fun r => u r z) (R p).2 t

/-- Read the time derivative from the equation. The second
projection of the spatial derivative of the first pair is
precisely the Hessian in the original principal term. -/
theorem native_disc_jet_chain : nativeDiscJetChainContract := by
  intro X F Y _ _ _ _ _ _ _ _ b A f w g s T Ω U φ u hsys hφ he V J
  obtain ⟨ho, hu, ha, hf, hw, hP, _⟩ := hsys
  let W := F × (X →L[ℝ] F)
  let S := V ×ˢ (univ : Set (X →L[ℝ] W))
  let D := fun p : W × (X →L[ℝ] W) => fderiv ℝ φ p.1.1
  let B := fun p : W × (X →L[ℝ] W) =>
    (∑ i, (p.2 (b i)).2 (A i p.1.1)) + f p.1
  have hd : ContDiffOn ℝ ∞ D S :=
    (hφ.fderiv_of_isOpen (m := ∞) hu (by simp)).comp contDiffOn_fst.fst (fun _ hp => hp.1.1)
  have hb : ContDiffOn ℝ ∞ B S := by
    refine ContDiffOn.add (ContDiffOn.sum fun i _ => ?_)
      (hf.comp contDiffOn_fst (fun _ hp => hp.1))
    exact (contDiffOn_snd.clm_apply contDiffOn_const).snd.clm_apply
      ((ha i).comp contDiffOn_fst.fst (fun _ hp => hp.1.1))
  refine ⟨fun p => ((D p).comp p.1.2, D p (B p)),
    (hd.clm_comp contDiffOn_fst.snd).prodMk (hd.clm_apply hb), ?_⟩
  intro t ht z hz p
  have hs : ContDiffAt ℝ ∞ (w t) z :=
    (hw.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds ⟨ht, hz⟩)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have h₁ := (hs.differentiableAt (by simp)).hasFDerivAt
  have h₂ := (hs.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  obtain ⟨hx, _, ht'⟩ := hP t ht z hz
  have h := ((hφ.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  constructor
  · apply (h.comp z h₁).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with y hy using he t ht y hy
  have hp : fderiv ℝ (J t) z = (fderiv ℝ (w t) z).prod (fderiv ℝ (fderiv ℝ (w t)) z) :=
    (h₁.prodMk h₂).fderiv
  have hv : HasDerivAt (fun r => w r z) (B p) t := by
    unfold B p
    rw [hp]
    exact ht'
  apply (h.comp_hasDerivAt t hv).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using he r hr z hz

end DifferentialGeometry.PDE.RicciFlow
end
