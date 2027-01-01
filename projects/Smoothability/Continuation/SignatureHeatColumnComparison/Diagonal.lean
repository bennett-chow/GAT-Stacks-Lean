import Continuation.SignatureHeatColumnComparison.Gaussian
import Continuation.SignatureHeatColumnComparison.QuadraticLimit
import Continuation.SignaturePointSource.Native
import Continuation.SignatureResolventSquareEvaluation.Bound

/-! A uniform diagonal column estimate in the genuine metric on alternating two-forms. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

private def residualScale (g : SmoothRiemannianMetric I M) (B : ℝ) : ℝ :=
  let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal) * (1 + 2 * |b| + b ^ 2)

private theorem column_error_of_source (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (B K : ℝ) (hK : 0 ≤ K) (c : M)
    (a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ) (η φ : M → ℝ)
    (u : ℕ → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (hcol : TwoFormPointSourceColumn g o B c η φ u a) (hη : η c = 1) (hφ : φ c = 0)
    (hw : ∀ j, η c • u j c = radialHeatCoefficientSection g c j a c)
    (hR : ∀ z (α : DifferentialForm I M 2), smoothFormToAlternatingL2 g 2 α =
      twoFormCurvatureShiftedResolvent g (twoFormCurvatureShiftedResolvent g z) →
      inner0S g c 2 (α c).toContinuousMultilinearMap (α c).toContinuousMultilinearMap ≤
        K * ‖z‖ ^ 2) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    let z := twoFormHeatKernel g o t ht c c a - ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
      ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g c j a c
    (twoFormMetricData g c).inner z z ≤ (Real.sqrt K * residualScale g B * t) ^ 2 := by
  obtain ⟨P, hP, hmass, hcor⟩ := hcol
  let w (j : ℕ) := radialHeatCoefficientSection g c j a c
  have hdiag (s : ℝ) : P s c = ((4 * Real.pi * s) ^ (-(4 : ℝ) / 2)) •
      ∑ j ∈ Finset.range (6 + 1), s ^ j • w j := by
    rw [hP s c, o.dimension_eq, Nat.cast_ofNat]
    exact cutoff_gaussian_at_center (F := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
      c (η c) φ u w hη hφ hw s
  have hc : ContinuousAt (fun s => P s c) t := by
    rw [show (fun s => P s c) = _ from funext hdiag]
    exact continuousAt_diagonal_gaussian_polynomial w ht
  have herr := twoFormHeatKernel_sub_model_sq_le g o c c a P (C := residualScale g B)
    ht ht1 hmass hc hK hR hcor
  dsimp only at herr ⊢
  rw [hdiag t] at herr
  exact herr.trans_eq (by rw [mul_assoc (Real.sqrt K), mul_pow (Real.sqrt K), Real.sq_sqrt hK])

/-- One constant controls the ordered squared error of every unit source column at
every center and every time strictly between zero and one. -/
theorem exists_uniform_diagonal_unit_column_bound (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    ∃ A ≥ 0, ∀ (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g p).inner a a ≤ 1 → ∀ (t : ℝ) (ht : 0 < t), t < 1 →
      let z := twoFormHeatKernel g o t ht p p a - ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
        ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p
      (twoFormMetricData g p).inner z z ≤ (A * t) ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨K, hK, hR⟩ := exists_uniform_shiftedResolventSq_fiber_bound g
  obtain ⟨B, _, hcenters⟩ := exists_uniform_center_twoForm_point_source_graph g o
  have hC : 0 ≤ residualScale g B := by unfold residualScale; positivity
  refine ⟨Real.sqrt K * residualScale g B, mul_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
  intro c a ha t ht ht1
  obtain ⟨p, r, _, χ, T, η, hn, hη, _, hgerm, hcol⟩ := hcenters c
  exact column_error_of_source g o B K hK c a _ _ _ (hcol a ha) hη (normalPhase_self hn)
    (fun j => (hgerm a j).self_of_nhds) (fun z α hz => hR z α hz c) ht ht1

end IndexTheory.Analysis
