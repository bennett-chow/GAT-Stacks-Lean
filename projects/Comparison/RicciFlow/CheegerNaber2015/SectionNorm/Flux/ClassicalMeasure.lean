import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianRNDensity

/-! Integration of the classical Laplacian against a compact test on closed
subsets of its smooth locus, using the distribution's positive correction. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous local representative for a corrected distributional Laplacian
is nonnegative at every point of a smooth patch. -/
private theorem corrected_laplacian_nonneg_on_patch
    (g : SmoothRiemannianMetric I M) {q b F : M → ℝ} (hb : Continuous b)
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {U : Set M} (hU : IsOpen U) (heq : EqOn F q U)
    {ν : Measure M} (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    {x : M} (hx : x ∈ U) : 0 ≤ ΔG g ⟨F, hF⟩ x + b x := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hw : IsLaplacianLEDistributionalOn g (fun y => -F y) b U := by
    refine ⟨hU, hF.continuous.neg.continuousOn.locallyIntegrableOn hU.measurableSet,
      hb.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
    intro φ hc hs hpos
    have hsource := hν φ hc
    have he : (fun y => q y * ΔG g φ y) = (fun y => F y * ΔG g φ y) := by
      funext y
      by_cases hy : y ∈ tsupport (φ : M → ℝ)
      · rw [heq (hs hy)]
      · have hzero : ΔG g φ y = 0 := by
          change ΔG g ⟨φ, φ.contMDiff⟩ y = 0
          rw [← laplacian_levi_eq g φ.contMDiff,
            laplacian_congr_of_eventuallyEq (LeviCivita g) g φ.contMDiff.contMDiffAt
              contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp hy), laplacian_const]
        simp only [hzero, mul_zero]
    rw [he] at hsource
    simp only [neg_mul, integral_neg]
    have hnonneg : 0 ≤ ∫ x, φ x ∂ν := integral_nonneg hpos
    linarith only [hsource, hnonneg]
  have hle := hw.laplacian_le hF.neg hb.continuousOn x hx
  rw [Δ_g_neg (g := g) hF] at hle
  linarith

/-- On a closed set inside the smooth locus, testing the classical Laplacian
gives exactly the corrected measure minus its volume correction. -/
theorem setIntegral_laplacian_on_closed_subset_smooth_locus
    (g : SmoothRiemannianMetric I M) {q b : M → ℝ} (hb : Continuous b)
    {S U : Set M} (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hq : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ q U) {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    {φ : M → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    (∫ x in S, φ x * laplacian (LeviCivita g) g q x ∂riemannianVolumeMeasure I M g) =
      (∫ x in S, φ x ∂ν) - ∫ x in S, b x * φ x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨F, hF, hFq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hS hU hSU hq
  let V := U ∩ interior {x | F x = q x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hSV : S ⊆ V := fun x hx => ⟨hSU hx, mem_interior_iff_mem_nhds.mpr (hFq x hx)⟩
  have heq : EqOn F q V := fun x hx => show x ∈ {y | F y = q y} from interior_subset hx.2
  let L := ΔG g ⟨F, hF⟩
  have hLc : Continuous L := (Δ_g_contMDiff g ⟨F, hF⟩).continuous
  have hident (x : M) (hx : x ∈ S) : L x = laplacian (LeviCivita g) g q x :=
    (laplacian_levi_eq g hF x).symm.trans (laplacian_congr_of_eventuallyEq (LeviCivita g) g
      hF.contMDiffAt (hq.contMDiffAt (hU.mem_nhds (hSU hx))) (hFq x hx))
  have hLT : Integrable (fun x => φ x * L x) μ :=
    (hc.mul hLc).integrable_of_hasCompactSupport hs.mul_right
  have hBT : Integrable (fun x => b x * φ x) μ :=
    (hb.mul hc).integrable_of_hasCompactSupport hs.mul_left
  have hm := Measure.restrict_congr_mono hSV
    (measure_restrict_eq_density_of_smooth_laplacian g hb hF hV heq hν)
  have htest := congrArg (fun τ : Measure M => ∫ x, φ x ∂τ) hm
  change (∫ x in S, φ x ∂ν) =
    ∫ x in S, φ x ∂μ.withDensity (fun y => ENNReal.ofReal (L y + b y)) at htest
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := μ)
    (f := fun y => ENNReal.ofReal (L y + b y))
    (ENNReal.measurable_ofReal.comp (hLc.add hb).measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ hS.measurableSet] at htest
  have hsum := setIntegral_congr_fun (μ := μ) hS.measurableSet
    (f := fun y => (ENNReal.ofReal (L y + b y)).toReal • φ y)
    (g := fun y => φ y * L y + b y * φ y) (by
      intro x hx
      dsimp only
      have hpos := corrected_laplacian_nonneg_on_patch g hb hF hV heq hν (hSV hx)
      rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]
      ring)
  rw [hsum, integral_add hLT.integrableOn hBT.integrableOn] at htest
  have he := setIntegral_congr_fun (μ := μ) hS.measurableSet
    (f := fun x => φ x * L x) (g := fun x => φ x * laplacian (LeviCivita g) g q x)
    (fun x hx => congrArg (φ x * ·) (hident x hx))
  linarith only [htest, he]

end DifferentialGeometry
