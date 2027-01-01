/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTouchLap

/-! # Gluing the moving Laplacian from a set of full measure -/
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

/-- Extend a trace given on a full-measure set by local smooth
potentials. All other compatible germs give the same field. -/
def nativeDiscTraceGlueContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a b : ℝ, Ioo a b ⊆ D.regular →
    (∀ t ∈ Ioo a b, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    ∀ (h : SmoothRiemannianMetric II M) (W : Set M) (B : ℝ → M → ℝ),
      (∀ᵐ y ∂riemannianVolumeMeasure II M h, y ∈ W) →
      let g := S.family.metric
      let Δ := fun t => laplacian (LeviCivita (g t)) (g t)
      let Fit := fun p (F : C^∞⟮II, M; ℝ⟯) =>
        ∀ᶠ y in 𝓝 p, y ∈ W → ∀ t ∈ Ioo a b, Δ t F y = B t y
      (∀ p, ∃ F, Fit p F) →
      ∃ Q : ℝ → M → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
          (fun z : ℝ × M => Q z.1 z.2) (Ioo a b ×ˢ univ) ∧
        (∀ p ∈ W, ∀ t ∈ Ioo a b, 4 * Q t p = B t p) ∧
        ∀ p F, Fit p F → ∀ᶠ y in 𝓝 p, ∀ t ∈ Ioo a b, 4 * Q t y = Δ t F y

local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- At each point take the trace of one compatible potential.
Full support identifies every competing germ on an open overlap.
Joint smoothness then follows from the trace of a fixed form. -/
theorem native_disc_trace_glue {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscTraceGlueContract S := by
  intro hS a b hr hk h W B hW g Δ Fit hex
  choose F hf using hex
  let μ := riemannianVolumeMeasure II M h
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  let Q := fun t p => (1 / 4 : ℝ) * Δ t (F p) p
  have hfour (t p) : 4 * Q t p = Δ t (F p) p := by unfold Q; ring
  have agree (p) (f : Sc) (he : Fit p f) :
      ∀ᶠ y in 𝓝 p, ∀ t ∈ Ioo a b, 4 * Q t y = Δ t f y := by
    unfold Fit at he
    filter_upwards [he.eventually_nhds] with y hy
    intro t ht
    rw [hfour]
    obtain ⟨O, hO, ho, hyo⟩ := mem_nhds_iff.mp (inter_mem (hf y) hy)
    have hae : Δ t (F y) =ᵐ[μ.restrict O] Δ t f := by
      filter_upwards [ae_restrict_mem ho.measurableSet, ae_restrict_of_ae hW] with z hz hw
      exact ((hO hz).1 hw t ht).trans ((hO hz).2 hw t ht).symm
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae ho
      (contMDiff_laplacian_leviCivita (g t) (F y).contMDiff).continuous.continuousOn
      (contMDiff_laplacian_leviCivita (g t) f.contMDiff).continuous.continuousOn hyo
  refine ⟨Q, ?_, ?_, agree⟩
  · intro z hz
    let f := F z.2
    let θ := DifferentialForm.exteriorDerivative (canonicalDC f)
    have hs := SchwarzPotential.complexTrace_joint_contMDiffOn g (Ioo a b) isOpen_Ioo
      (fun p i j => hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) hr p i j) θ
    have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
        (fun v : ℝ × M => (1 / 2 : ℝ) * MixedTrace.complexTrace (g v.1) θ v.2)
        (Ioo a b ×ˢ univ) := contMDiffOn_const.mul hs
    have hz' := (isOpen_Ioo.prod isOpen_univ).mem_nhds hz
    apply ContMDiffAt.contMDiffWithinAt
    apply (hsm.contMDiffAt hz').congr_of_eventuallyEq
    filter_upwards [hz', (continuous_snd.tendsto z) (agree z.2 f (hf z.2))] with v hv he
    have h₁ : 4 * Q v.1 v.2 = Δ v.1 f v.2 := he v.1 hv.1
    have h₂ : Δ v.1 f v.2 = ΔG (g v.1) f v.2 :=
      laplacian_levi_eq (g v.1) f.contMDiff v.2
    have hg := hk v.1 hv.1
    have h₃ : ΔG (g v.1) f v.2 = 2 * MixedTrace.complexTrace (g v.1) θ v.2 :=
      laplacian_canonicalDC (g v.1) hg.1 hg.2 f v.2
    linarith only [h₁, h₂, h₃]
  intro p hp t ht
  exact (hfour t p).trans ((hf p).self_of_nhds hp t ht)

end DifferentialGeometry.PDE.RicciFlow
end
