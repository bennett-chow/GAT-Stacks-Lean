/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelVolume
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # Scalar heat integrals across the open inclusion -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Zero outside the open carrier. No derivative at the level is prescribed. -/
def nativeSublevelLift (W : TopologicalSpace.Opens M) (f : W → ℝ) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ W then f ⟨x, hx⟩ else 0

/-- Every scalar integrand in the two energy estimates uses the same
value, gradient square, scalar curvature, Ricci contraction and Laplacian. -/
def nativeSublevelJetAgreement (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (f : nativeStrictSublevel ρ l → ℝ) : Prop :=
  let W := nativeStrictSublevel ρ l
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
  let h := g.restrictOpen W
  let F := nativeSublevelLift W f
  let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) W h
  (∀ x : W, F x = f x ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ F (x : M)) ∧
    (∀ x ∉ (W : Set M), F x = 0) ∧
    ∀ p : M → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      let A := fun x => p x (F x) (normGradSqFun g F x) (metricScalarAt g x)
        (ricciTensor g x (gradFun g F x) (gradFun g F x)) (laplacian (LeviCivita g) g F x)
      let B := fun x : W => p x (f x) (normGradSqFun h f x) (metricScalarAt h x)
        (ricciTensor h x (gradFun h f x) (gradFun h f x)) (laplacian (LeviCivita h) h f x)
      (∀ x : W, A x = B x) ∧ (Integrable A μ ↔ Integrable B ν) ∧
        (∫ x, A x ∂μ) = ∫ x, B x ∂ν

/-- Regularity of the level suffices for the closed-domain comparison. -/
def nativeSublevelJetsContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), RegularLevel (E := E) ρ l →
    ∀ f : nativeStrictSublevel ρ l → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      nativeSublevelJetAgreement g ρ l f

omit [SigmaCompactSpace M] in
private lemma inclusion_jets (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (W : TopologicalSpace.Opens M) (F : M → ℝ) (x : W)
    (hx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ F (x : M)) :
    let f := fun z : W => F z
    let h := g.restrictOpen W
    normGradSqFun h f x = normGradSqFun g F (x : M) ∧
    metricScalarAt h x = metricScalarAt g (x : M) ∧
    ricciTensor h x (gradFun h f x) (gradFun h f x) =
      ricciTensor g (x : M) (gradFun g F (x : M)) (gradFun g F (x : M)) ∧
    laplacian (LeviCivita h) h f x = laplacian (LeviCivita g) g F (x : M) := by
  intro f h
  have hg := gradFun_restrictOpen g W F x (hx.mdifferentiableAt (by simp))
  refine ⟨?_, metricScalarAt_restrictOpen g W x, ?_,
    laplacian_restrictOpen_of_contMDiffAt g W (hx.of_le (by simp))⟩
  · rw [mfderiv_subtype_val_apply] at hg
    rw [normGradSqFun_def, normGradSqFun_def, SmoothRiemannianMetric.restrictOpen_inner]
    rw [show gradFun h f x = gradFun g F (x : M) from hg]
  · rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen]
    unfold f h
    rw [hg]

/-- The measure identity transports the entire scalar energy integrand at once. -/
theorem native_sublevel_jets (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelJetsContract g := by
  intro ρ l hr f hf
  unfold nativeSublevelJetAgreement
  intro W _σW h F μ ν
  have hv : ∀ x : W, F x = f x := by
    intro x
    simp only [F, nativeSublevelLift, dite_eq_left x.property]
  have hs (x : W) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ F (x : M) := by
    apply (contMDiffAt_subtype_iff (U := W) (x := x)).mp
    rw [funext hv]
    exact hf x
  refine ⟨fun x => ⟨hv x, hs x⟩, ?_, ?_⟩
  · intro x hx
    exact dite_eq_right hx
  intro p A B
  have he (x : W) : A x = B x := by
    obtain ⟨hn, hm, hr', hd⟩ := inclusion_jets g W F x (hs x)
    dsimp only [A, B, h]
    rw [← hn, ← hm, ← hr', ← hd, hv x, funext hv]
  have hmap : Measure.map (Subtype.val : W → M) ν = μ := (native_sublevel_volume g ρ l hr).2
  have hme : MeasurableEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'.measurableEmbedding
  have he' : A ∘ (Subtype.val : W → M) = B := funext he
  refine ⟨he, ?_, ?_⟩
  · rw [← hmap, hme.integrable_map_iff, he']
  rw [← hmap, hme.integral_map]
  exact integral_congr_ae (ae_of_all _ he)

end DifferentialGeometry.PDE.RicciFlow
end
