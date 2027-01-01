import Continuation.SignaturePointSource.NormalDensity
import Continuation.DiracGaussianApproximation.ChartLimit
import Continuation.DiracNormalPhase.Phase
import Continuation.SpinCCompatibility.Donor.ConnectionEnergy4
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The metric Gaussian approximation on the entire prescribed tangent normal domain. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index DifferentialGeometry
open DifferentialGeometry.Integral.Measure TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : MeasurableSpace E4 := borel E4
private local instance : BorelSpace E4 := ⟨rfl⟩
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On any prescribed normal domain the original metric Gaussian tends to its
zeroth center coefficient in the original metric volume. -/
theorem tendsto_normalDomain_gaussian_polynomial {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (g : SmoothRiemannianMetric I M) (x : M)
    (U : Set (TangentSpace I x)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M x U → ∀ (b : ℕ → M → F) (N : ℕ),
    (∀ k ∈ Finset.range (N + 1), Continuous (b k)) →
    (∀ k ∈ Finset.range (N + 1), tsupport (b k) ⊆ riemannianExp I M x '' U) →
    Tendsto (fun t : ℝ => ∫ y, ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
        Real.exp (-normalPhase (I := I) x U y / (2 * t))) •
          ∑ k ∈ Finset.range (N + 1), t ^ k • b k y ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 (b 0 x)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  dsimp only
  intro hn b N hb hbs
  let q := defaultMetricTangentCoframe g x
  let L := (q.toContinuousLinearEquiv g).symm
  let d := L.toDiffeomorph.toPartialDiffeomorph.trans hn.toPartialDiffeomorph
  let e := d.toOpenPartialHomeomorph
  have hs (v : E4) : v ∈ e.source ↔ L v ∈ U := by
    change (v ∈ Set.univ ∧ L v ∈ hn.toPartialDiffeomorph.source) ↔ _
    simp only [mem_univ, true_and, hn.toPartialDiffeomorph_source]
  have ht : e.target = riemannianExp I M x '' U := by
    ext y
    change (y ∈ hn.toPartialDiffeomorph.target ∧ _ ∈ Set.univ) ↔ _
    simp only [mem_univ, and_true, hn.toPartialDiffeomorph_target]
  have hf (v : E4) : e v = riemannianExp I M x (L v) :=
    congrFun (hn.coe_toPartialDiffeomorph) (L v)
  have h0 : (0 : E4) ∈ e.source := (hs 0).mpr (L.map_zero.symm ▸ hn.zero_mem)
  have he0 : e 0 = x := by rw [hf, map_zero, riemannianExp_zero]
  obtain ⟨hJ, hp, hJ0, hm⟩ := metricCoframe_normal_density g x q e h0
    d.contMDiffOn d.symm.contMDiffOn hf
  have hphase : ContinuousOn (normalPhase (I := I) x U) e.target := by
    rw [ht]
    exact (contMDiffOn_normalPhase hn).continuousOn
  have hφ (v : E4) (hv : v ∈ e.source) :
      normalPhase (I := I) x U (e v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    rw [hf, normalPhase_riemannianExp hn ((hs v).mp hv),
      show ‖L v‖ = ‖v‖ from q.symm.norm_map v]
  have hlim := GaussianFourier.tendsto_integral_heatPolynomial_chart e
    (riemannianVolumeMeasure I M g) (normalizedParamDensity g e) (normalPhase (I := I) x U)
    h0 hJ (fun v hv => (hp v hv).le) hJ0 hm hphase hφ b N hb
    (fun _ _ => (isClosed_tsupport _).isCompact) (fun k hk => ht.symm ▸ hbs k hk)
  simpa only [he0] using hlim

end IndexTheory.Analysis
