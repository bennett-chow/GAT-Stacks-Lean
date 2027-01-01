/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.AnnularQuadraticUpperSupports
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LipschitzUpperTestH1Energy

/-! Actual H1 energy of compact quadratic barriers for annular Poisson comparison. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual compact quadratic barriers have H1 lifts with a genuine signed
energy bound, retaining their value at the center and their inner datum. -/
theorem exists_annular_quadratic_h1_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o x : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (hx : (riemannianEDistOf g o x).toReal ∈ Ioo 1 2)
    {c s : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (hsr : s ≤ (riemannianEDistOf g o x).toReal - 1) :
    ∃ (q : M → ℝ) (L : ℝ≥0) (v : TensorH1Compl g 0 0), HasCompactSupport q ∧
      (∀ y z, edist (q y) (q z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g y z) ∧
      (∀ y, q y ∈ Icc 0 1) ∧
      (∀ y ∈ riemannianClosedBallOf g o 1, q y = 1) ∧
      q x = 1 - c * s ^ 2 ∧
      (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        (fun y => -q y) ∧
      ∀ T : SmoothCcTensorH1 g 0 0,
        tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆
          {y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2} →
        (∀ y, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection y) →
        ⟪tensorCovGradL2Compl g 0 0 v,
          tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ ≤
          c * (8 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 2) *
            ∫ y, TensorRSField.scalar0 T.toCcTensor.toSection y
              ∂riemannianVolumeMeasure I M g := by
  obtain ⟨q, L, hqc, hqL, hqr, hqi, hqx, hqs⟩ :=
    exists_compact_annular_quadratic_upper_supports g hg o x hRic hx hc hc1 hs hs1 hsr
  have hnegL : ∀ y z, edist (-q y) (-q z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g y z := by
    intro y z
    simpa only [edist_neg_neg] using hqL y z
  obtain ⟨v, hv⟩ := exists_tensorH1_of_compact_lipschitz g hnegL hqc.neg
  have hd : Continuous (fun y => (riemannianEDistOf g o y).toReal) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o y)).comp
      (continuous_riemannianEDist g o).continuousAt
  refine ⟨q, L, v, hqc, hqL, hqr, hqi, hqx, hv, ?_⟩
  intro T hTs hT0
  apply tensorH1_energy_le_of_lipschitz_upper_tests g hnegL hqc.neg v hv
    (isOpen_Ioo.preimage hd) ?_ T hTs hT0
  intro y hy ψ hψ hmax
  obtain ⟨ρ, hρ, hρy, hρle, hρlap⟩ := hqs y hy
  let b := fun z => -ρ z - (-q y - ψ y)
  have hb : ContMDiffAt I 𝓘(ℝ) ∞ b y := hρ.neg.sub contMDiffAt_const
  have hby : b y = ψ y := by dsimp only [b]; rw [hρy]; ring
  have hble : ∀ᶠ z in 𝓝 y, b z ≤ ψ z := by
    filter_upwards [hρle, hmax] with z hz hm
    change -q z - ψ z ≤ -q y - ψ y at hm
    dsimp only [b]
    linarith
  have hcomp := laplacian_le_of_smooth_touching g hb hψ hby hble
  have hsub := laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hρ.neg
    (contMDiffAt_const (c := -q y - ψ y))
  change laplacian (LeviCivita g) g b y = _ at hsub
  have hneg : laplacian (LeviCivita g) g (fun z => -ρ z) y =
      -laplacian (LeviCivita g) g ρ y := by
    simpa only [laplacian_const, zero_sub] using
      laplacian_sub_at_of_contMDiffAt (LeviCivita g) g
        (contMDiffAt_const (c := (0 : ℝ))) hρ
  rw [hsub, laplacian_const, sub_zero, hneg] at hcomp
  exact (neg_le_neg hρlap).trans hcomp
end DifferentialGeometry
