/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLagReaction

/-! # Compatible logarithmic trace germs from a chart cover -/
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

/-- On any auxiliary open, agreement of the local Levi forms
suffices to recover compatible trace germs on the entire carrier. -/
def nativeDiscLogAtlasContract : Prop :=
  ∀ {ι : Type*} (W : TopologicalSpace.Opens M) (L : M → ℝ)
    (c : ι → OpenPartialHomeomorph M E) (U : ι → Set E) (H : ι → E → ℝ),
    (∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) → (∀ i, IsOpen (U i)) →
    (∀ x, ∃ i, x ∈ (c i).source ∧ c i x ∈ U i) →
    (∀ i, ∀ y ∈ U i, ContDiffAt ℝ ∞ (H i) y) →
    (∀ i, ∀ y ∈ U i ∩ (c i).target, (c i).symm y ∈ W →
      ContDiffAt ℝ ∞ (L ∘ (c i).symm) y ∧
      ∀ w, nativeDiscLevi (L ∘ (c i).symm) y w = nativeDiscLevi (H i) y w) →
    ContMDiffOn II 𝓘(ℝ) ∞ L (W : Set M) ∧
    ∀ i, ∀ z ∈ U i ∩ (c i).target,
      ∃ F : C^∞⟮II, M; ℝ⟯, (⇑F ∘ (c i).symm =ᶠ[𝓝 z] H i) ∧
        (∀ w, let v := mfderiv II II (c i).symm z w
          nativeDiscLevi (H i) z w =
            manifoldDdc J F F.contMDiff ((c i).symm z) ![v, J ((c i).symm z) v]) ∧
        ∀ᶠ x in 𝓝 ((c i).symm z), x ∈ W →
          ∀ g : SmoothRiemannianMetric II M, CanonicalKahlerPotential.IsKahler g →
            laplacian (LeviCivita g) g F x = laplacian (LeviCivita g) g L x

omit [SigmaCompactSpace M] in
/-- Use smoothness on the matching open only. Apply each
ambient chart potential even at points off the matching open. -/
theorem native_disc_log_atlas : nativeDiscLogAtlasContract (E := E) (M := M) := by
  intro ι W L c U H hc hu hcov hH hp
  have hl : ContMDiffOn II 𝓘(ℝ) ∞ L (W : Set M) := by
    intro x hx
    obtain ⟨i, hi, hz⟩ := hcov x
    have hy : (c i).symm (c i x) ∈ W := by rwa [(c i).left_inv hi]
    have hd : ContMDiffAt II 𝓘(ℝ) ∞ (L ∘ (c i).symm) (c i x) :=
      contMDiffAt_iff_contDiffAt.mpr (hp i _ ⟨hz, (c i).map_source hi⟩ hy).1
    have ht := ComplexManifold.maximalAtlas_real (hc i)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas ht hi)).congr_of_eventuallyEq
    filter_upwards [(c i).open_source.mem_nhds hi] with y hy'
    simp only [Function.comp_apply, (c i).left_inv hy']
  refine ⟨hl, ?_⟩
  intro i z hz
  refine native_disc_levi_overlap W L (c i) (U i) (H i) z hl (hc i) (hu i) hz (hH i) ?_
  intro g hg y hy hw w
  have h := (native_disc_germ_hessian g hg W L hl).1
  exact (h (c i).symm y hw (contMDiffAt_symm_of_mem_maximalAtlas (hc i) hy.2) w).trans
    ((hp i y hy hw).2 w)

end DifferentialGeometry.PDE.RicciFlow
end
