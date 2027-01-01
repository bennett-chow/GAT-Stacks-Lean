/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalSignedMeasureExt
import DifferentialGeometry.Analysis.Elliptic.WeakLaplacian
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Finite signed representatives of the local distributional Laplacian

On a relatively compact observation domain, a Laplacian can have several finite
signed extensions to the ambient manifold. Their restrictions agree. Restricting
any extension therefore gives a signed measure determined by the function, the
open set and the Riemannian metric.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry

open Geometry.Operator Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A finite ambient signed measure represents the distributional Laplacian
of a locally integrable function on the indicated open set. -/
structure IsLaplacianMeasureOn (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (U : Set M) (σ : SignedMeasure M) : Prop where
  isOpen : IsOpen U
  locallyIntegrableOn : LocallyIntegrableOn f U (riemannianVolumeMeasure I M g)
  test : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ U →
    (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ

variable {g : SmoothRiemannianMetric I M} {f : M → ℝ} {U : Set M} {σ τ : SignedMeasure M}

/-- Two finite signed representatives of the same local Laplacian agree on its domain. -/
theorem IsLaplacianMeasureOn.restrict_eq (hσ : IsLaplacianMeasureOn g f U σ)
    (hτ : IsLaplacianMeasureOn g f U τ) : σ.restrict U = τ.restrict U :=
  signedMeasure_restrict_eq_of_integral_eq_smooth_supported (I := I) hσ.isOpen
    fun φ hφ hU => (hσ.test φ hφ hU).symm.trans (hτ.test φ hφ hU)

/-- Restriction to the domain preserves the local test identity. -/
theorem IsLaplacianMeasureOn.restrict (hσ : IsLaplacianMeasureOn g f U σ) :
    IsLaplacianMeasureOn g f U (σ.restrict U) := by
  refine ⟨hσ.isOpen, hσ.locallyIntegrableOn, fun φ hφ hU => ?_⟩
  rw [hσ.test φ hφ hU]
  symm
  apply VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hσ.isOpen.measurableSet
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx (hU h))

/-- The signed Laplacian on an open domain admitting a finite representative,
extended by zero outside that domain. -/
def laplacianMeasureOn (g : SmoothRiemannianMetric I M) (f : M → ℝ) (U : Set M)
    (h : ∃ σ, IsLaplacianMeasureOn g f U σ) : SignedMeasure M :=
  h.choose.restrict U

/-- A representative computes the canonical local Laplacian by restriction. -/
theorem IsLaplacianMeasureOn.laplacianMeasureOn_eq (hσ : IsLaplacianMeasureOn g f U σ)
    (h : ∃ τ, IsLaplacianMeasureOn g f U τ) :
    laplacianMeasureOn g f U h = σ.restrict U :=
  h.choose_spec.restrict_eq hσ

/-- The canonical local Laplacian satisfies the original smooth test identity. -/
theorem isLaplacianMeasureOn_laplacianMeasureOn (h : ∃ τ, IsLaplacianMeasureOn g f U τ) :
    IsLaplacianMeasureOn g f U (laplacianMeasureOn g f U h) :=
  h.choose_spec.restrict

end DifferentialGeometry
