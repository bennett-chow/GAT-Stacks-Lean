/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.LocalPoissonTesting
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation

/-! Local Poisson testing and pairing convergence on actual restricted-volume
observations. Every observation retains its finite nonnegative density and
original measurable map; no singular-limit gradient is assumed. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A finite nonnegative multiple of restricted Riemannian volume preserves the
local Poisson compact-test identity on the actual observation subtype. -/
theorem volume_observation_poisson_test_identity
    (g : SmoothRiemannianMetric I M) {U s : Set M} (hU : IsOpen U)
    (hsmeas : MeasurableSet s) (σ : Measure s) (d : ℝ≥0)
    (hmap : σ.map Subtype.val = d • (riemannianVolumeMeasure I M g).restrict U)
    {u ψ : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) {c : ℝ}
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g u x = c) :
    Integrable (fun x : s => g.inner x (gradFun g u x) (gradFun g ψ x)) σ ∧
    (∫ x : s, g.inner x (gradFun g u x) (gradFun g ψ x) ∂σ) =
      -c * ∫ x : s, ψ x ∂σ := by
  let V := riemannianVolumeMeasure I M g
  let A (x : M) := g.inner x (gradFun g u x) (gradFun g ψ x)
  obtain ⟨hAi, hid⟩ := local_poisson_test_identity g hU hu hψ hc hs hΔ
  have hInt (f : M → ℝ) :
      (∫ x : s, f x
        ∂(σ : Measure (s))) =
      (d : ℝ) * ∫ x in U, f x ∂V := by
    have hh := (MeasurableEmbedding.subtype_coe hsmeas).integral_map
      (μ := (σ : Measure (s))) f
    rw [hmap, integral_smul_nnreal_measure] at hh
    simpa only [NNReal.smul_def, smul_eq_mul] using hh.symm
  have hA0 (x : M) (hx : x ∉ U) : A x = 0 := by
    have hnot : x ∉ tsupport ψ := fun h => hx (hs h)
    have hz : gradFun g ψ x = 0 := by
      by_contra hne
      exact hnot (support_gradFun_subset g ψ hne)
    simp only [A, hz, map_zero]
  have hψ0 (x : M) (hx : x ∉ U) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  refine ⟨?_, ?_⟩
  · change Integrable (A ∘ Subtype.val) (σ : Measure (s))
    apply ((MeasurableEmbedding.subtype_coe hsmeas).integrable_map_iff
      (g := A) (μ := (σ : Measure (s)))).mp
    rw [hmap]
    exact hAi.restrict.smul_measure (ENNReal.coe_ne_top (r := d))
  · change (∫ x : s, A x
      ∂(σ : Measure (s))) = _
    rw [hInt A, hInt ψ, setIntegral_eq_integral_of_forall_compl_eq_zero hA0,
      setIntegral_eq_integral_of_forall_compl_eq_zero hψ0]
    change (d : ℝ) * (∫ x, g.inner x (gradFun g u x) (gradFun g ψ x) ∂V) = _
    rw [hid]
    ring

end RicciFlow.Analysis.Elliptic

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Source gradient pairings with actual smooth compact recovered tests have
the limit prescribed by the local Poisson equation. The scalar L2 error uses
the same maps as weak convergence of the actual restricted-volume observations.
Identification with a singular-limit gradient pairing is a separate question. -/
theorem tendsto_volume_observation_poisson_test_pairing
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, SigmaCompactSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n))
    (U s : ∀ n, Set (M n)) (hU : ∀ n, IsOpen (U n))
    (hsmeas : ∀ n, @MeasurableSet (M n) (borel (M n)) (s n))
    (u ψ : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (U n))
    (hψ : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hs : ∀ n, tsupport (ψ n) ⊆ U n)
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ U n →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (s n)) (d : ℕ → ℝ≥0),
    (∀ n, (σ n : Measure (s n)).map Subtype.val =
      d n • (riemannianVolumeMeasure I (M n) (g n)).restrict (U n)) →
    ∀ (F : ∀ n, s n → Y) (_ : ∀ n, Measurable (F n))
      (ν : FiniteMeasure Y), Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    ∀ φ : Y →ᵇ ℝ,
    Tendsto (fun n => ∫ x : s n,
      (ψ n x - φ (F n x)) ^ 2 ∂(σ n : Measure _)) atTop (𝓝 0) →
    (∀ n, Integrable (fun x : s n =>
      (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x)) (σ n : Measure _)) ∧
    Tendsto (fun n => ∫ x : s n,
      (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x) ∂(σ n : Measure _))
      atTop (𝓝 (-cLim * ∫ y, φ y ∂(ν : Measure Y))) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ d hmap F hFm ν hweak φ herr
  have hid (n : ℕ) := volume_observation_poisson_test_identity (g n) (hU n)
    (hsmeas n) (σ n : Measure (s n)) (d n) (hmap n)
    (hu n) (hψ n) (hψc n) (hs n) (hΔ n)
  have hmem (n : ℕ) : MemLp
      (fun x : s n => ψ n x) 2 (σ n : Measure _) := by
    obtain ⟨B, hB⟩ := (hψ n).continuous.bounded_above_of_compact_support (hψc n)
    apply MemLp.of_bound
      (((hψ n).continuous.comp continuous_subtype_val).measurable.aestronglyMeasurable) B
    exact Eventually.of_forall fun x => hB x
  have hmean := (FiniteMeasure.tendsto_integral_mul_test_of_sq_error σ F hFm hweak
    φ 1 (fun n x => ψ n x) hmem herr).2
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one] at hmean
  refine ⟨fun n => (hid n).1, ?_⟩
  have heq (n : ℕ) :
      (∫ x : s n,
        (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x)
          ∂(σ n : Measure _)) =
      -c n * ∫ x : s n, ψ n x ∂(σ n : Measure _) :=
    (hid n).2
  convert hc.neg.mul hmean using 1
  funext n
  exact heq n

end RicciFlow.Analysis.Elliptic
