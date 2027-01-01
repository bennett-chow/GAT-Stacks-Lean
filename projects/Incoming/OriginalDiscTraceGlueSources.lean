/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceGlue
import OriginalDiscTouchLapSources

/-! # A smooth global Schwarz field from local lifts -/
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

/-- The open logarithm fixes a single jointly smooth trace even
where the logarithm is undefined. It satisfies Schwarz everywhere. -/
def nativeDiscTraceSchwarzContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a b : ℝ, a < b → Ioo a b ⊆ D.regular →
    (∀ t ∈ Ioo a b, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    ∀ {β : Type*} [Fintype β] (h : SmoothRiemannianMetric II M)
      (W : TopologicalSpace.Opens M) (L : M → ℝ),
      (∀ᵐ y ∂riemannianVolumeMeasure II M h, y ∈ W) →
      let g := S.family.metric
      let Δ := fun t => laplacian (LeviCivita (g t)) (g t)
      let Fit := fun p (F : C^∞⟮II, M; ℝ⟯) =>
        ∀ᶠ y in 𝓝 p, y ∈ W → ∀ t ∈ Ioo a b, Δ t F y = Δ t L y
      (∀ p, ∃ (F : C^∞⟮II, M; ℝ⟯) (c : OpenPartialHomeomorph M E) (Z : E → β → ℂ),
        Fit p F ∧ c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M ∧ p ∈ c.source ∧
        (∃ i, Z (c p) i ≠ 0) ∧ (∀ᶠ z in 𝓝 (c p), ContDiffAt ℂ ∞ Z z) ∧
        (⇑F ∘ c.symm =ᶠ[𝓝 (c p)] fun z => Real.log (∑ i, ‖Z z i‖ ^ 2))) →
      ∃ Q : ℝ → M → ℝ,
        let U := fun t y => Real.log (1 + Q t y)
        ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
          (fun z : ℝ × M => Q z.1 z.2) (Ioo a b ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
          (fun z : ℝ × M => U z.1 z.2) (Ioo a b ×ˢ univ) ∧
        (∀ p ∈ W, ∀ t ∈ Ioo a b, 4 * Q t p = Δ t L p) ∧
        (∀ p F, Fit p F → ∀ᶠ y in 𝓝 p, ∀ t ∈ Ioo a b, 4 * Q t y = Δ t F y) ∧
        ∀ t ∈ Ioo a b, ∀ p, 0 ≤ Q t p ∧ deriv (fun r => U r p) t - Δ t (U t) p ≤ 8 * Q t p

/-- The field supplied by physical volume agreement works at
every center, including those outside the auxiliary open. -/
theorem native_disc_trace_schwarz {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscTraceSchwarzContract S := by
  intro hS a b hab hr hk β _ h W L hW g Δ Fit hex
  have hloc (p) : ∃ F, Fit p F := by
    obtain ⟨F, _, _, hF, _⟩ := hex p
    exact ⟨F, hF⟩
  obtain ⟨Q, hQ, hopen, he⟩ := native_disc_trace_glue S hS a b hr hk h W
    (fun t => Δ t L) hW hloc
  refine ⟨Q, ?_⟩
  intro U
  have htest (t) (ht : t ∈ Ioo a b) (p) :
      0 ≤ Q t p ∧ deriv (fun r => U r p) t - Δ t (U t) p ≤ 8 * Q t p := by
    obtain ⟨F, c, Z, hF, hc, hp, hn, hd, hz⟩ := hex p
    have hg (r) (hr : r ∈ Ioo a b) : ∀ᶠ y in 𝓝 p, 4 * Q r y = Δ r F y := by
      filter_upwards [he p F hF] with y hy using hy r hr
    obtain ⟨hs, _, hl⟩ := native_disc_chart_schwarz S hS a b hab hr hk c p Z F Q
      hc hp hn hd F.contMDiff hz hg t ht
    exact ⟨hs, hl⟩
  refine ⟨hQ, ?_, hopen, he, htest⟩
  intro z hz
  have hp : 0 < 1 + Q z.1 z.2 := add_pos_of_pos_of_nonneg one_pos (htest _ hz.1 z.2).1
  apply ContMDiffAt.contMDiffWithinAt
  exact (Real.contDiffAt_log.mpr hp.ne').contMDiffAt.comp z
    (contMDiffAt_const.add (hQ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_trace_schwarz))

end DifferentialGeometry.PDE.RicciFlow
end
