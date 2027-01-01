import IndexTheory.Connection.HodgeLaplacianConnectionBridge
import IndexTheory.Analysis.SmoothOneFormEigenbasis
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# The pointwise bridge between `Δ₁` and the connection Laplacian

On smooth one-forms, `Δ₁ α x = -(rawBundleConnLap g ((LeviCivita g).alternating 1) α x - Ric·α x)`,
the one-form version of `metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub`; this is
the heat generator in the form used by the joint radial heat-coefficient (parametrix) development.
-/

noncomputable section

namespace IndexTheory


section OneFormConnectionBridge
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- **Pointwise Bochner bridge for one-forms.** `Δ₁ α x = -(∇*∇-type connection Laplacian of the
alternating Levi-Civita connection − Ric)`, i.e. `Δ₁ α = -(L α)` with `L σ = rawLap σ − Ric σ`. -/
theorem metricHodgeLaplacianOneForm_apply_eq_neg_rawBundleConnLap_sub
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M) :
    metricHodgeLaplacianOneForm g o α x =
      -(rawBundleConnLap g ((LeviCivita g).alternating 1) (fun y => α y) x -
        oneFormRicciPotential g x (α x)) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hw := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) 1 => T x v)
    (metricHodgeLaplacianOneForm_weitzenbock g o α)
  change metricHodgeLaplacianOneForm g o α x v =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v) +
        smoothOneFormRicciPotential g α x v at hw
  have hr := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ => T v)
    (rawBundleConnLap_multilinear_eq_roughLap0SField g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x)
  have hc := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ => T v)
    (rawBundleConnLap_alternating_toContinuousMultilinearMap g (LeviCivita g) 1 α x)
  change rawBundleConnLap g ((LeviCivita g).alternating 1) (fun y => α y) x v =
    rawBundleConnLap g ((LeviCivita g).multilinear 1)
      (fun y => (α y).toContinuousMultilinearMap) x v at hc
  change rawBundleConnLap g ((LeviCivita g).multilinear 1)
      (fun y => (α y).toContinuousMultilinearMap) x v =
    roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v at hr
  change _ = -(rawBundleConnLap g ((LeviCivita g).alternating 1) (fun y => α y) x v -
    oneFormRicciPotential g x (α x) v)
  rw [hw, hc, hr]
  change -_ + oneFormRicciPotential g x (α x) v = _
  ring

/-- The pointwise heat operator `rawBundleConnLap − Ric` on a smooth one-form is `−Δ₁`. -/
theorem rawBundleConnLap_sub_ricci_eq_neg_metricHodgeLaplacianOneForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M) :
    rawBundleConnLap g ((LeviCivita g).alternating 1) (fun y => α y) x -
        oneFormRicciPotential g x (α x) =
      -(metricHodgeLaplacianOneForm g o α x) := by
  rw [metricHodgeLaplacianOneForm_apply_eq_neg_rawBundleConnLap_sub, neg_neg]

end OneFormConnectionBridge

end IndexTheory
