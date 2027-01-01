import Continuation.SignaturePointSource.NormalLimit
import Continuation.SignatureGaussianIteration.CompactBounds
import Continuation.SignatureAlternatingL2.TwoFormNorm
import Continuation.DiracGaussianCutoff.BundleSupport
import Continuation.DiracGaussianResidual.Polynomial

/-! The fixed-test point-source pairing in the original ordered two-form metric. -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry IndexTheory.Index Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation
open TauCeti.Manifold
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace
namespace IndexTheory.Analysis
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- The full cutoff column against any fixed smooth two-form recovers the original
ordered metric pairing at the center, for every finite order on the prescribed normal domain. -/
theorem tendsto_cutoffGaussian_twoForm_pairing (g : SmoothRiemannianMetric I M) (x : M)
    (U : Set (TangentSpace I x)) (η : M → ℝ)
    (b : ℕ → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (N : ℕ) (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (ζ : DifferentialForm I M 2)
    (h0 : η x • b 0 x = v)
    (hb : ∀ k ∈ Finset.range (N + 1), ContMDiff I (I.prod 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E4 [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y (η y • b k y))) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M x U → tsupport η ⊆ riemannianExp I M x '' U →
    Tendsto (fun t : ℝ => ∫ y, (twoFormMetricData g y).inner (ζ y)
      (η y • bundleGaussianPolynomial 4 (normalPhase (I := I) x U) b N t y)
        ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 ((twoFormMetricData g x).inner (ζ x) v)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hn hsupport
  let f := fun k y => (twoFormMetricData g y).inner (ζ y) (η y • b k y)
  have hf (k : ℕ) (hk : k ∈ Finset.range (N + 1)) : Continuous (f k) := by
    apply continuousOn_univ.mp
    have h := contMDiffOn_inner0S_bundle g (U := (univ : Set M))
      ζ.contMDiff.contMDiffOn.alternating_bundle_toMultilinear
      (hb k hk).contMDiffOn.alternating_bundle_toMultilinear
    exact h.continuousOn
  have hs (k : ℕ) : tsupport (f k) ⊆ riemannianExp I M x '' U := by
    apply Set.Subset.trans ?_ hsupport
    apply closure_minimal ?_ (isClosed_tsupport η)
    intro y hy
    apply subset_tsupport η
    intro hz
    apply hy
    simp only [f, hz, zero_smul, MetricFiberData.inner, map_zero]
  have hlim := tendsto_normalDomain_gaussian_polynomial g x U hn f N hf (fun k _ => hs k)
  have hf0 : f 0 x = (twoFormMetricData g x).inner (ζ x) v :=
    congrArg ((twoFormMetricData g x).inner (ζ x)) h0
  rw [hf0] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro t
  apply integral_congr_ae
  filter_upwards with y
  let l := (twoFormMetricData g y).flat (ζ y)
  change _ = l (η y • bundleGaussianPolynomial 4 (normalPhase (I := I) x U) b N t y)
  dsimp only [bundleGaussianPolynomial]
  symm
  rw [smul_comm (η y), map_smul]
  congr 1
  rw [Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_comm (η y), map_smul]
  rfl

end IndexTheory.Analysis
