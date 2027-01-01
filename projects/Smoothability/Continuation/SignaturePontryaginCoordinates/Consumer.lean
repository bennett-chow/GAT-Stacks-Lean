import Continuation.SignaturePontryaginCoordinates.All

/-! Original form, orientation, density and native-index consumers. -/

noncomputable section
open IndexTheory IndexTheory.CurvatureCoordinates4 IndexTheory.MetricCurvature4
open DifferentialGeometry DifferentialGeometry.Integral.Measure MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Frobenius

section Metric
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
  (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
  (b c : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
  (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
  (hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
  (hbp : b.orientation = o.orientation x)

example : pontryaginFormAt g x b =
    (‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
      ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) / (4 * Real.pi ^ 2) :=
  pontryaginFormAt_apply_basis_eq_weyl_norm g x b hb

example : pontryaginFormAt g x =
    ((‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
      ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) / (4 * Real.pi ^ 2)) •
      metricVolumeFormAt g o x := pontryaginFormAt_eq_weyl_norm_smul_volume g o x b hb hbp

example (hcp : c.orientation = o.orientation x) :
    Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x b) *
      matrix (coefficients g x b))) =
    Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x c) *
      matrix (coefficients g x c))) := hodgeTrace_frame_independent g o x b c hb hc hbp hcp

example (hcp : c.orientation = o.opposite.orientation x) :
    Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x b) *
      matrix (coefficients g x b))) =
    -Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x c) *
      matrix (coefficients g x c))) := hodgeTrace_frame_opposite g o x b c hb hc hbp hcp
end Metric

section Native
open Smoothability Smoothability.SpinSpinCCompatibility
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example : ∃ b : (x : M) → Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x),
    (∀ x i j, s.metric.inner x (b x i) (b x j) = if i = j then 1 else 0) ∧
    (∀ x, (b x).orientation = s.manifoldOrientation.orientation x) ∧
    Integrable (fun x => ‖selfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2 -
      ‖antiSelfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2)
      (riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric) ∧
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      -(1 / (96 * Real.pi ^ 2)) *
        ∫ x, (‖selfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2 -
          ‖antiSelfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2)
          ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric := by
  choose b hb hp using fun x =>
    exists_pos_metricOrthonormalBasis s.metric s.manifoldOrientation x (by norm_num)
  exact ⟨b, hb, hp, integrable_weyl_norm_difference s b hb hp,
    positiveSpinorH1Dirac_index_eq_integral_weyl_norm s b hb hp⟩
end Native
