/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateCompactPairing
import DifferentialGeometry.Geometry.Operator.Laplacian.Comparison

/-! # Lower contact tests for the literal forced heat operator

Ishii, *On the Equivalence of Two Notions of Weak Solutions*, Funkcialaj
Ekvacioj 38 (1995), Theorem 1, is formulated below in Ricci-flow volume.
The coordinate principal matrix has inverse-metric spatial block and zero
time row and column. Passing to a supersolution changes both signs.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every smooth lower test at an interior contact satisfies the forced
heat inequality. The value at contact can be matched by a constant shift. -/
def ViscosityHeatSupersolutionOn
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (V B : ℝ → M → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∀ x : M, ∀ φ : ℝ → M → ℝ,
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 2 (uncurry φ) (t,x) →
    IsLocalMin (fun z : ℝ × M => V z.1 z.2 - φ z.1 z.2) (t,x) →
    B t x ≤ deriv (fun s => φ s x) t - laplacian (LeviCivita (G t)) (G t) (φ t) x

/-- At a genuine spacetime contact the time derivatives agree and the
spatial Laplacians are ordered. The supersolution requires smoothness only
of its spatial slices and differentiability of each individual time line. -/
theorem viscosityHeatSupersolutionOn_of_pointwise
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {V B : ℝ → M → ℝ} {J : Set ℝ}
    (hs : ∀ t ∈ J, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (V t))
    (hd : ∀ t ∈ J, ∀ x : M, DifferentiableAt ℝ (fun s => V s x) t)
    (hP : ∀ t ∈ J, ∀ x : M,
      B t x ≤ deriv (fun s => V s x) t - laplacian (LeviCivita (G t)) (G t) (V t) x) :
    ViscosityHeatSupersolutionOn G V B J := by
  intro t ht x φ hφ hmin
  have hspace : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (φ t) x :=
    hφ.comp x ((contMDiff_const.prodMk contMDiff_id).contMDiffAt)
  have htime : ContDiffAt ℝ 2 (fun s => φ s x) t :=
    (hφ.comp t ((contMDiff_id.prodMk contMDiff_const).contMDiffAt)).contDiffAt
  have hsmin : IsLocalMin (fun y => V t y - φ t y) x :=
    hmin.comp_continuous (g := fun y : M => (t,y)) (b := x)
      (continuousAt_const.prodMk continuousAt_id)
  have htmin : IsLocalMin (fun s => V s x - φ s x) t :=
    hmin.comp_continuous (g := fun s : ℝ => (s,x)) (b := t)
      (continuousAt_id.prodMk continuousAt_const)
  have hder := htmin.hasDerivAt_eq_zero
    ((hd t ht x).hasDerivAt.sub (htime.differentiableAt (by norm_num)).hasDerivAt)
  have hcov : IsMetricCompatible (LeviCivita (G t)) (G t) :=
    leviCivitaConnectionOfMetric_isMetricCompatible _
  have hlap := laplacian_le_of_isLocalMin_sub (LeviCivita (G t)) (G t) hcov
    BoundarylessManifold.isInteriorPoint ((hs t ht).contMDiffAt.of_le (by simp)) hspace hsmin
  linarith only [hP t ht x,hder,hlap]

/-- Native moving-volume form of the local viscosity-to-distribution theorem.
The term with scalar curvature uses ∂t dvol = −R dvol. All tests have compact
support in the open band. The statement has no pole or kernel. -/
def IshiiHeatSupersolutionStatement [T2Space M] [SigmaCompactSpace M] : Prop :=
  ∀ (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (a b : ℝ), a < b → IsRicciFlowOn G (Icc a b) →
    ∀ V B : ℝ → M → ℝ, ContinuousOn (uncurry V) (Ioo a b ×ˢ univ) →
    ContinuousOn (uncurry B) (Ioo a b ×ˢ univ) → ViscosityHeatSupersolutionOn G V B (Ioo a b) →
    ∀ ψ : ℝ → M → ℝ, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ) (Ioo a b ×ˢ univ) →
    HasCompactSupport (uncurry ψ) → tsupport (uncurry ψ) ⊆ Ioo a b ×ˢ univ →
    (∀ t ∈ Ioo a b, ∀ x, 0 ≤ ψ t x) →
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)
    (∫ t in Icc a b, ∫ x, V t x *
      (deriv (fun s => ψ s x) t + laplacian (LeviCivita (G t)) (G t) (ψ t) x -
        metricScalarAt (G t) x * ψ t x) ∂μ t) +
      (∫ t in Icc a b, ∫ x, B t x * ψ t x ∂μ t) ≤ 0

end RicciFlow.VolumeDichotomy
