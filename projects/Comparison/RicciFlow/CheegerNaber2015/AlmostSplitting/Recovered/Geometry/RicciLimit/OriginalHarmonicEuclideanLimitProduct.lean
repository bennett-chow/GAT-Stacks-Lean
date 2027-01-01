/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.OriginalGramSequenceBounds
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCoordinatePostcompose
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.EuclideanProductAssembly
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ProductFiber
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.OriginalHarmonicLimitProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The original harmonic coordinate family induces its full Euclidean zero-fiber product. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The original joint coordinate limit of a harmonic family with vanishing
fixed-radius Gram and Hessian errors is the full Euclidean factor. The actual
transverse factor is the simultaneous zero fiber of that original map. -/
theorem exists_original_harmonic_euclidean_limit_product
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu0 : ∀ i j, u i j (o i) = 0)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (V : Z → EuclideanSpace ℝ (Fin k)) (hV : LipschitzWith 1 V) (hp : V p = 0)
    (hlim :
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorffWithCoordinates M o p
        (fun i x => WithLp.toLp 2 (fun j => u i j x)) V) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      (∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) R)) ∧
      (∀ j x, x ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (u i j) x = 0) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) ∧
      (∀ j l, (∫ x in riemannianBallOf (g i) (o i) R,
        ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
          if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
        δ ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) R)) ∧
      ∀ j, (∫ x, normSq0S (g i) x 2 (hessTensorAt (g i) (u i j) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ δ ^ 2) →
    ProperSpace {z : Z // V z = 0} ∧
    ∃ F : Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × {z : Z // V z = 0}),
      F p = WithLp.toLp 2 (0, ⟨p, hp⟩) ∧ ∀ z, (F z).fst = V z := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hdata
  have hgram := original_gram_errors_give_local_gradient_and_vector_lipschitz_bounds
    M g hg o hn u (fun R hR δ hδ => (hdata R hR δ hδ).mono fun _ hi =>
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩)
  have hsplit (j : Fin k) :
      ∃ e : Z ≃ᵢ WithLp 2 (ℝ × {z : Z // V z j = 0}), ∀ z, (e z).fst = V z j := by
    have hproj : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin k) => v j) :=
      LipschitzWith.mk_one (fun x y => PiLp.dist_apply_le x y j)
    have hscalar : LipschitzWith 1 (fun z => V z j) := by
      simpa only [one_mul, Function.comp_apply] using! hproj.comp hV
    have hscalarLim : TendstoPointedGromovHausdorffWithCoordinates M o p
        (fun i => u i j) (fun z => V z j) := hlim.postcomp (fun v => v j) hproj
    obtain ⟨Y, dY, cY, _, e, _, he⟩ := exists_original_harmonic_limit_product
      M g hg o hn (fun i => u i j) (fun i => hu0 i j) p (fun z => V z j)
      hscalar hscalarLim (by
        intro R hR δ hδ
        filter_upwards [hdata R hR δ hδ, hgram.1 R hR δ hδ] with i hi hgrad
        exact ⟨hi.1 j, hi.2.1 j, hgrad j, hi.2.2.1,
          by simpa only [ite_true] using hi.2.2.2.1 j j, hi.2.2.2.2 j⟩)
    let : MetricSpace Y := dY
    let : ProperSpace Y := cY
    obtain ⟨e₀, he₀⟩ := e.exists_real_product_zero_fiber (fun z => V z j) he
    exact ⟨e₀, fun z => (he₀ z).1⟩
  obtain ⟨Y, dY, cY, _, e, _, he⟩ :=
    exists_euclidean_product_of_scalar_products k p V hV hp hsplit
  let : MetricSpace Y := dY
  let : ProperSpace Y := cY
  obtain ⟨F, hF⟩ := e.exists_product_fiber V 0 he
  refine ⟨ProperSpace.of_isClosed (isClosed_eq hV.continuous continuous_const), F, ?_,
    fun z => (hF z).1⟩
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact ((hF p).1).trans hp
  · apply Subtype.ext
    change ((F p).snd : Z) = p
    rw [(hF p).2]
    have hz : (e p).fst = 0 := (he p).trans hp
    rw [← hz]
    exact e.symm_apply_apply p
end DifferentialGeometry
