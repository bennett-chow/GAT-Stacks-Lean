/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScalarH10HarmonicOrder
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicH10Orthogonality
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactScalarTensor
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Analysis.Calculus.Cutoff.Riemannian
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import Mathlib.Tactic

/-! Compact constant barriers bound actual canonical harmonic replacements. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine constant upper bound for compact Lipschitz boundary data survives
harmonic replacement in the canonical H1_0 boundary class. A compact plateau
supplies the constant barrier without assuming finite total volume. -/
theorem scalarH10_ae_le_of_harmonic_compact_datum_bound
    (g : SmoothRiemannianMetric I M) {U K : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hcoercive : ∀ w ∈ scalarH10 g U,
      ‖w‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2)
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hfc : HasCompactSupport f) (hbound : ∀ x, f x ≤ A)
    (u₀ u : TensorH1Compl g 0 0)
    (hrep : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] f)
    (htrace : u - u₀ ∈ scalarH10 g U)
    (horth : ∀ v ∈ scalarH10 g U,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ U → tensorH1ScalarLpNoncompact g u x ≤ A := by
  obtain ⟨χ, hχ, hχc, hχone, _, hχb⟩ := Analysis.exists_mfd_bump (I := I)
    (hK.union hfc) isOpen_univ (subset_univ (K ∪ tsupport f))
  have hχeq (x : M) (hx : x ∈ K ∪ tsupport f) : χ x = 1 :=
    (hχone.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  let ψ : compactlySupportedSmoothFunctions I M :=
    ⟨⟨fun x => A * χ x, contMDiff_const.mul hχ⟩, hχc.mul_left⟩
  let v : TensorH1Compl g 0 0 :=
    smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g ψ⟩
  have hv : (tensorH1ScalarLpNoncompact g v : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] (ψ.val : M → ℝ) := by
    dsimp only [v]
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g ψ) 2)
  obtain ⟨B, _, hψlip⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (ψ.val.contMDiff.of_le (by simp)) ψ.property
  have hψconst (x : M) (hx : x ∈ U) : (ψ.val : M → ℝ) =ᶠ[𝓝 x] (fun _ => A) := by
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet (Or.inl (hUK hx)))] with z hz
    change A * χ z = A
    rw [show χ z = 1 from hz, mul_one]
  have hψlap (x : M) (hx : x ∈ U) : laplacian (LeviCivita g) g ψ.val x = 0 := by
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g ψ.val.contMDiff.contMDiffAt
      contMDiffAt_const (hψconst x hx), laplacian_const]
  have hvorth := tensorH1_energy_orthogonal_scalarH10_of_harmonic g v hU
    ψ.val.contMDiff.contMDiffOn hψlap (hv.filter_mono (ae_mono Measure.restrict_le_self))
  have horder (x : M) (_hx : x ∉ U) : f x ≤ ψ.val x := by
    by_cases hx : x ∈ tsupport f
    · change f x ≤ A * χ x
      rw [hχeq x (Or.inr hx), mul_one]
      exact hbound x
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact mul_nonneg hA (hχb (mem_range_self x)).1
  have hh := scalarH10_ae_le_of_ordered_harmonic_boundary_data g U hC hcoercive
    hf hψlip hfc ψ.property horder u₀ u v hrep hv htrace
    (fun T hT => horth _ (smooth_mem_scalarH10 g hT))
    (fun T hT _ => (hvorth _ (smooth_mem_scalarH10 g hT)).ge)
  filter_upwards [hh, hv] with x hx hxv
  intro hxU
  rw [hxv, (hψconst x hxU).eq_of_nhds] at hx
  exact hx

/-- An absolute bound for actual compact Lipschitz data survives canonical
harmonic replacement on a coercive precompact open domain. -/
theorem scalarH10_ae_abs_le_of_harmonic_compact_datum_bound
    (g : SmoothRiemannianMetric I M) {U K : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hcoercive : ∀ w ∈ scalarH10 g U,
      ‖w‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2)
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hfc : HasCompactSupport f) (hbound : ∀ x, |f x| ≤ A)
    (u₀ u : TensorH1Compl g 0 0)
    (hrep : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] f)
    (htrace : u - u₀ ∈ scalarH10 g U)
    (horth : ∀ v ∈ scalarH10 g U,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ U → |tensorH1ScalarLpNoncompact g u x| ≤ A := by
  have hupper := scalarH10_ae_le_of_harmonic_compact_datum_bound g hU hK hUK
    hC hA hcoercive hf hfc (fun x => (le_abs_self _).trans (hbound x))
    u₀ u hrep htrace horth
  have hnegLip : ∀ x y, edist (-f x) (-f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y :=
    fun x y => by simpa only [edist_neg_neg] using hf x y
  have hnegRep : (tensorH1ScalarLpNoncompact g (-u₀) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => -f x) := by
    rw [map_neg]
    filter_upwards [hrep, Lp.coeFn_neg (tensorH1ScalarLpNoncompact g u₀)] with x hx hxn
    rw [hxn]
    change -tensorH1ScalarLpNoncompact g u₀ x = -f x
    rw [hx]
  have hnegTrace : -u - -u₀ ∈ scalarH10 g U := by
    rw [show -u - -u₀ = -(u - u₀) by abel]
    exact (scalarH10 g U).neg_mem htrace
  have hnegOrth (v : TensorH1Compl g 0 0) (hv : v ∈ scalarH10 g U) :
      ⟪tensorCovGradL2Compl g 0 0 (-u), tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0 := by
    rw [map_neg, inner_neg_left, horth v hv, neg_zero]
  have hlower := scalarH10_ae_le_of_harmonic_compact_datum_bound g hU hK hUK
    hC hA hcoercive hnegLip hfc.neg (fun x => (neg_le_abs _).trans (hbound x))
    (-u₀) (-u) hnegRep hnegTrace hnegOrth
  have hneg : (tensorH1ScalarLpNoncompact g (-u) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] fun x => -tensorH1ScalarLpNoncompact g u x := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  filter_upwards [hupper, hlower, hneg] with x hx hy hn
  intro hxU
  have hd := hy hxU
  rw [hn] at hd
  exact abs_le.mpr ⟨by linarith, hx hxU⟩
end DifferentialGeometry
