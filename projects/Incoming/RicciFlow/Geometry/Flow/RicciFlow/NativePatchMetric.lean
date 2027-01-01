/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePatchTransport
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension
import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-! # Realization of the physical metric on an inward product chart -/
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

variable {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {l : ℝ} {x : M}

/-- Use the usual vector-space model on the coordinate product. The
metric is exact near the compact set, including all smaller open volumes. -/
def nativePatchMetricMatch (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (P : NativeSublevelPatch ρ l x)
    (h : SmoothRiemannianMetric 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin P.n))
      (ℝ × EuclideanSpace ℝ (Fin P.n))) (U : Set M) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin P.n)
  letI : MeasurableSpace X := borel X
  let Φ : M → X := P.coord
  IsOpen U ∧ P.K ⊆ U ∧ U ⊆ P.coord.source ∧ IsOpen (Φ '' U) ∧
    (∀ y ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) y,
      g.inner y v w = h.inner (Φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, X) Φ y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, X) Φ y w)) ∧
    (∀ V : Set M, IsOpen V → V ⊆ U →
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict V =
        Measure.map (P.coord.symm : X → M)
          ((riemannianVolumeMeasure 𝓘(ℝ, X) X h).restrict (Φ '' V))) ∧
    ∀ y ∈ U, ∀ (f : M → ℝ) (F : X → ℝ), ContDiffAt ℝ ∞ F (Φ y) → f =ᶠ[𝓝 y] F ∘ Φ →
      f y = F (Φ y) ∧ normGradSqFun g f y = normGradSqFun h F (Φ y) ∧
      laplacian (LeviCivita g) g f y = laplacian (LeviCivita h) h F (Φ y)

/-- One physical slice gives one coordinate metric for all tests. -/
def nativePatchMetricContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (P : NativeSublevelPatch ρ l x) : Prop :=
  ∃ h U, nativePatchMetricMatch g P h U

section Space

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private lemma patch_volume (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, X) X)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, X) M X ∞)
    {V : Set M} (hv : IsOpen V) (hs : V ⊆ Φ.source)
    (hm : ∀ y ∈ V, ∀ v w : TangentSpace 𝓘(ℝ, E) y,
      g.inner y v w = h.inner (Φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, X) Φ y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, X) Φ y w)) :
    (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict V =
      Measure.map (Φ.symm : X → M)
        ((riemannianVolumeMeasure 𝓘(ℝ, X) X h).restrict (Φ '' V)) := by
  have ht : Φ '' V ⊆ Φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact Φ.map_source (hs hy)
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, X) M X 1 := {
    toFun := Φ
    invFun := Φ.symm
    source := V
    target := Φ '' V
    map_source' := fun y hy => mem_image_of_mem _ hy
    map_target' := by
      rintro _ ⟨y, hy, rfl⟩
      exact (Φ.left_inv (hs hy)).symm ▸ hy
    left_inv' := fun _ hy => Φ.left_inv (hs hy)
    right_inv' := fun _ hy => Φ.right_inv (ht hy)
    open_source := hv
    open_target := DifferentialGeometry.image_opens_isOpen Φ (U := ⟨V, hv⟩) hs
    contMDiffOn_toFun := (Φ.contMDiffOn.mono hs).of_le (by simp)
    contMDiffOn_invFun := (Φ.symm.contMDiffOn.mono ht).of_le (by simp) }
  exact riemannianVolumeMeasure_partialIsometry g h Ψ hm

omit [SigmaCompactSpace M] in
private lemma patch_jet (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, X) X)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, X) M X ∞)
    {y : M} (hy : y ∈ Φ.source)
    (hm : ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      g.inner z v w = h.inner (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, X) Φ z v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, X) Φ z w))
    (f : M → ℝ) (F : X → ℝ) (hF : ContDiffAt ℝ ∞ F (Φ y)) (he : f =ᶠ[𝓝 y] F ∘ Φ) :
    f y = F (Φ y) ∧ normGradSqFun g f y = normGradSqFun h F (Φ y) ∧
      laplacian (LeviCivita g) g f y = laplacian (LeviCivita h) h F (Φ y) := by
  have hφ := Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hy)
  have hd := hF.contMDiffAt.comp y hφ
  refine ⟨he.eq_of_nhds, ?_, ?_⟩
  · have hD := he.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ))
    have hs := ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ hy).mfderivToContinuousLinearEquiv
      (by simp)).surjective
    have hg : normGradSqFun g f y = normGradSqFun g (F ∘ Φ) y := by
      unfold normGradSqFun gradFun
      rw [hD]
      rfl
    exact hg.trans (normGradSqFun_comp_of_pullback_inner g h
      (hφ.mdifferentiableAt (by simp)) hm.self_of_nhds hs
      (hF.contMDiffAt.mdifferentiableAt (by simp)))
  · exact (laplacian_congr_of_eventuallyEq _ _ (hd.congr_of_eventuallyEq he) hd he).trans
      (laplacian_eq_of_partialDiffeomorph_inner g h Φ hy hm (hF.contMDiffAt.of_le (by simp)))

end Space

/-- Realize the actual metric on the coordinate space near the entire compact
buffer. The smaller open volume identities include the inward side. -/
theorem native_patch_metric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (P : NativeSublevelPatch ρ l x) : nativePatchMetricContract g P := by
  let X := ℝ × EuclideanSpace ℝ (Fin P.n)
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, X) M X ∞ := {
    toPartialEquiv := P.coord.toPartialEquiv
    open_source := P.coord.open_source
    open_target := P.coord.open_target
    contMDiffOn_toFun := by
      dsimp only [X]
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact P.coord.contMDiffOn
    contMDiffOn_invFun := by
      dsimp only [X]
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact P.coord.symm.contMDiffOn }
  let Y := EuclideanSpace ℝ (Fin (Module.finrank ℝ X))
  let e : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofFinrankEq (by simp [Y])
  obtain ⟨r⟩ := Geometry.nonempty_smoothRiemannianMetric (I := 𝓘(ℝ, Y)) (M := Y)
  let R := Diffeomorph.pullbackMetricCross r e.toDiffeomorph
  obtain ⟨h, U, hK, hs, hm, _⟩ :=
    DifferentialGeometry.PartialDiffeomorph.exists_metric_preserving_on_neighborhood_of_is_compact
      Φ g R P.compact_K P.inside
  refine ⟨h, U, U.isOpen, hK, hs, DifferentialGeometry.image_opens_isOpen Φ hs, hm, ?_, ?_⟩
  · intro V hv hvu
    exact patch_volume g h Φ hv (hvu.trans hs) (fun y hy => hm y (hvu hy))
  · intro y hy
    exact patch_jet g h Φ (hs hy) (eventually_of_mem (U.isOpen.mem_nhds hy) hm)

end DifferentialGeometry.PDE.RicciFlow
end
