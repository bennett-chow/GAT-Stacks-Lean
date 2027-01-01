import Continuation.DiracResidualL2.PointwiseBound
import Continuation.DiracResidualRegularity.Regularity
import Continuation.DiracResidualBounds.Locality
import Smoothability.LinearAlgebra.SpinorEnergyComparison

/-! Original integrated graph-forcing bounds from the actual first three operator energies. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {s : TangentSpinLift I M}

private local instance consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance graphSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [T2Space M] in
private theorem graph_forcing_energy_bound (y : M)
    (u v w : s.spinorCore.Fiber y) (A : ℝ) (hA : 0 ≤ A)
    (hu : (s.spinorHermitianFiber y u u).re ≤ A)
    (hv : (s.spinorHermitianFiber y v v).re ≤ A)
    (hw : (s.spinorHermitianFiber y w w).re ≤ A) :
    (s.spinorHermitianFiber y (u - (2 : ℝ) • v + w) (u - (2 : ℝ) • v + w)).re ≤ 64 * A := by
  have hnorm (z : s.spinorCore.Fiber y)
      (hz : (s.spinorHermitianFiber y z z).re ≤ A) : ‖z‖ ≤ Real.sqrt A := by
    apply Real.le_sqrt_of_sq_le
    exact (PositiveCliffordQuaternionic.norm_sq_le_spinorHermitian_self z).trans hz
  have h0 := hnorm u hu
  have h1 := hnorm v hv
  have h2 := hnorm w hw
  have hsum : ‖u - (2 : ℝ) • v + w‖ ≤ 4 * Real.sqrt A := by
    have htri := (norm_add_le (u - (2 : ℝ) • v) w).trans
      (add_le_add (norm_sub_le u ((2 : ℝ) • v)) le_rfl)
    have hsmul : ‖(2 : ℝ) • v‖ = 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsmul] at htri
    linarith
  have hsq : ‖u - (2 : ℝ) • v + w‖ ^ 2 ≤ 16 * A := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsum
    simpa only [mul_pow, Real.sq_sqrt hA, show (4 : ℝ) ^ 2 = 16 by norm_num] using h
  have he : (s.spinorHermitianFiber y (u - (2 : ℝ) • v + w)
      (u - (2 : ℝ) • v + w)).re ≤ 4 * ‖u - (2 : ℝ) • v + w‖ ^ 2 :=
    PositiveCliffordQuaternionic.spinorHermitian_self_le_four_norm_sq _
  linarith


private def graphForcingSection (R : ∀ y : M, s.spinorCore.Fiber y) : ∀ y, s.spinorCore.Fiber y :=
  let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
    s.spinCurvatureEndomorphism y (ψ y)
  fun y => R y - (2 : ℝ) • L R y + L (L R) y

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem graph_forcing_regular (R : ∀ y : M, s.spinorCore.Fiber y)
    (hR : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (R y))) :
    ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (graphForcingSection (s := s) R y)) := by
  let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
    s.spinCurvatureEndomorphism y (ψ y)
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (L R y)) := by
    rw [← contMDiffOn_univ]
    simpa only [Function.iterate_one] using!
      contMDiffOn_iterate_originalHeatOperator s isOpen_univ hR.contMDiffOn 1
  have h2 : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (L (L R) y)) := by
    rw [← contMDiffOn_univ]
    simpa only [Function.iterate_one] using!
      contMDiffOn_iterate_originalHeatOperator s isOpen_univ h1.contMDiffOn 1
  simpa only [graphForcingSection, neg_smul, sub_eq_add_neg] using!
    (hR.add_bundle ((contMDiff_const (c := (-2 : ℝ))).smul_totalSpace h1)).add_bundle h2
/-- The original smooth graph-forcing section has an `L2` bound controlled by pointwise
energies of the first three original heat-operator iterates. The section is tied pointwise
to `R - 2*L(R) + L(L(R))`, with the actual metric volume and original integrated norm. -/
theorem exists_smoothSpinorL2_graph_forcing_of_iterate_bound
    (R : ∀ y : M, s.spinorCore.Fiber y)
    (hR : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (R y)))
    (A : ℝ)
    (hb : ∀ y, ∀ j ≤ 2,
      let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
        s.spinCurvatureEndomorphism z (ψ z)
      (s.spinorHermitianFiber y (((L^[j]) R) y) (((L^[j]) R) y)).re ≤ A) :
    ∃ ψ : s.SmoothSpinorL2,
      (∀ y,
        let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
          s.spinCurvatureEndomorphism z (σ z)
        s.toSpinorSection ψ y = R y - (2 : ℝ) • L R y + L (L R) y) ∧
      ‖s.spinorL2Embedding ψ‖ ≤ Real.sqrt (64 * A * (s.metricVolume Set.univ).toReal) := by
  let ψ : s.SmoothSpinorL2 := ⟨graphForcingSection (s := s) R, graph_forcing_regular R hR⟩
  refine ⟨ψ, fun _ => rfl, ?_⟩
  apply s.norm_spinorL2Embedding_le_sqrt_of_pointwise ψ (64 * A)
  intro y
  have h0 := hb y 0 (by omega)
  have h1 := hb y 1 (by omega)
  have h2 := hb y 2 le_rfl
  simp only [Function.iterate_zero_apply] at h0
  simp only [Function.iterate_one] at h1
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h2
  have hA : 0 ≤ A :=
    (sq_nonneg ‖R y‖).trans
      ((PositiveCliffordQuaternionic.norm_sq_le_spinorHermitian_self (R y)).trans h0)
  exact graph_forcing_energy_bound (s := s) y _ _ _ A hA h0 h1 h2

end Smoothability.SpinSpinCCompatibility
