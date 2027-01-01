import Continuation.SpinCCompatibility.OriginalCutoffRegularity
import Smoothability.Topology.TangentSpinorL2Reconstruction
import Smoothability.Topology.TangentDiracChartBound
import Continuation.SpinCCompatibility.CutoffEnergyEstimate
import Continuation.SpinCCompatibility.EuclideanHaarCompatibility

/-! # Supported original Dirac output is controlled by actual chart energy -/

noncomputable section
open Bundle Filter MeasureTheory Set TauCeti
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance SupportedDiracEnergy_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance SupportedDiracEnergy_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance SupportedDiracEnergy_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance SupportedDiracEnergy_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance SupportedDiracEnergy_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance SupportedDiracEnergy_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance SupportedDiracEnergy_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance SupportedDiracEnergy_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance SupportedDiracEnergy_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance SupportedDiracEnergy_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance SupportedDiracEnergy_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance SupportedDiracEnergy_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance SupportedDiracEnergy_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance SupportedDiracEnergy_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance SupportedDiracEnergy_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- One fixed constant bounds every supported smooth native section by any smooth
Euclidean coordinate representative agreeing on the whole chart neighborhood. -/
theorem exists_supportedDirac_coordinate_energy_bound
    (a b : M) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (chartAt H a).source) (hb : K ⊆ s.smoothFrameLiftCover.cover b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ψ : s.SmoothSpinorH1) (f : EuStd → S),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ x, x ∉ K → s.spinorDirac (s.toH1SpinorSection ψ) x = 0) →
      (∀ z ∈ (extChartAt I a).target,
        f (toEuclidean z) =
          (s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm z)
            (s.toH1SpinorSection ψ ((extChartAt I a).symm z))) →
      ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac ψ)‖ ^ 2 ≤
        B * ∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2 := by
  borelize V
  let L := toEuclidean (E := V)
  let μ := Measure.map L (Module.finBasis ℝ V).addHaar
  let : μ.IsAddHaarMeasure := by
    dsimp only [μ]
    rw [(Module.finBasis ℝ V).map_addHaar L]
    infer_instance
  have hT : K ⊆ (trivializationAt V (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  have hKs : K ⊆ (extChartAt I a).source := by simpa only [extChartAt_source] using ha
  obtain ⟨C, hC, hrec⟩ := s.exists_compact_chart_spinorL2_reconstruction a b K hK hT hb L
  obtain ⟨D, hD, hdirac⟩ := s.exists_compact_chart_spinorDirac_bound a b K hK hT hb
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  obtain ⟨c, hc, hvol⟩ := exists_volume_eq_smul_toEuclidean_haar (E := V)
  let A := 2 * D ^ 2 * (1 + ‖L.toContinuousLinearMap‖ ^ 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C * A / c, div_nonneg (mul_nonneg hC hA) hc.le, ?_⟩
  intro ψ f hf hfc hzero hcoord
  let χ := extChartAt I a
  let q := fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
    (s.toH1SpinorSection ψ x)
  let d := s.smoothSpinorH1Dirac ψ
  let qd := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ (χ.symm (L.symm y))
    (s.spinorDirac (s.toH1SpinorSection ψ) (χ.symm (L.symm y)))
  let ef := fun y => ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2
  have hfv : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hfc
  have hfd : MemLp (fderiv ℝ f) 2 μ :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hfi : Integrable ef μ :=
    (hfv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      (hfd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hfn (y : EuStd) : 0 ≤ ef y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpoint : ∀ y ∈ L '' (χ '' K), ‖qd y‖ ^ 2 ≤ A * ef y := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxt : χ x ∈ χ.target := χ.map_source (hKs hx)
    have hvalue : f (L (χ x)) = q x := by
      have ht := hcoord (χ x) hxt
      change f (L (χ x)) = q (χ.symm (χ x)) at ht
      simpa only [χ.left_inv (hKs hx)] using ht
    have hge : (fun z => f (L z)) =ᶠ[𝓝 (χ x)] (q ∘ χ.symm) := by
      filter_upwards [(isOpen_extChartAt_target (I := I) a).mem_nhds hxt] with z hz
      exact hcoord z hz
    have hderiv : fderiv ℝ (q ∘ χ.symm) (χ x) =
        (fderiv ℝ f (L (χ x))).comp L.toContinuousLinearMap :=
      ((hf.differentiable (by simp) (L (χ x))).hasFDerivAt.comp (χ x)
        L.hasFDerivAt).congr_of_eventuallyEq hge.symm |>.fderiv
    have hd := hdirac (s.toH1SpinorSection ψ) x hx
      ((s.toH1SpinorSection ψ).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    change ‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x
      (s.spinorDirac (s.toH1SpinorSection ψ) x)‖ ≤ D * (‖q x‖ + _) at hd
    rw [hderiv, ← hvalue] at hd
    have hdn := (fderiv ℝ f (L (χ x))).opNorm_comp_le L.toContinuousLinearMap
    have hbnd := hd.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right hdn _) hD)
    dsimp only [qd]
    rw [L.symm_apply_apply, χ.left_inv (hKs hx)]
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD
      (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))).mpr hbnd
    dsimp only [A, ef]
    have hcross := sq_nonneg (‖f (L (χ x))‖ - ‖L.toContinuousLinearMap‖ * ‖fderiv ℝ f (L (χ x))‖)
    nlinarith [mul_nonneg (sq_nonneg D) hcross,
      mul_nonneg (sq_nonneg D) (sq_nonneg ‖fderiv ℝ f (L (χ x))‖),
      mul_nonneg (sq_nonneg D)
        (mul_nonneg (sq_nonneg ‖L.toContinuousLinearMap‖) (sq_nonneg ‖f (L (χ x))‖))]
  let ed := fun x => (s.spinorHermitianFiber x
    (s.toSpinorSection d x) (s.toSpinorSection d x)).re
  have hdi : Integrable ed s.metricVolume :=
    (s.integrable_spinorHermitianFiber _ _
      (s.toSpinorSection d).contMDiff (s.toSpinorSection d).contMDiff).re
  have hdn (x : M) : 0 ≤ ed x := by
    by_cases hz : s.toSpinorSection d x = 0
    · simp [ed, hz]
    · exact (s.spinorHermitianFiber_pos x _ hz).le
  have hsupport : Function.support (fun x => ENNReal.ofReal (ed x)) ⊆ K := by
    intro x hx
    by_contra hn
    have hz : s.toSpinorSection d x = 0 := hzero x hn
    exact hx (by simp [ed, hz])
  have hnative : ENNReal.ofReal (‖s.spinorL2Embedding d‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (ed x) ∂s.metricVolume := by
    rw [s.norm_spinorL2Embedding_sq]
    exact ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall hdn)
  have hrecK := hrec K hK.measurableSet subset_rfl (s.toSpinorSection d)
  change (∫⁻ x in K, ENNReal.ofReal (ed x) ∂s.metricVolume) ≤
    ENNReal.ofReal C * ∫⁻ y in L '' (χ '' K), ENNReal.ofReal (‖qd y‖ ^ 2) ∂μ at hrecK
  have him : MeasurableSet (L '' (χ '' K)) :=
    ((hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hKs)).image
      L.continuous).measurableSet
  have hlin : ENNReal.ofReal (‖s.spinorL2Embedding d‖ ^ 2) ≤
      ENNReal.ofReal (C * A * ∫ y, ef y ∂μ) := by
    calc
      _ = ∫⁻ x in K, ENNReal.ofReal (ed x) ∂s.metricVolume :=
        hnative.trans (setLIntegral_eq_of_support_subset hsupport).symm
      _ ≤ ENNReal.ofReal C * ∫⁻ y in L '' (χ '' K), ENNReal.ofReal (‖qd y‖ ^ 2) ∂μ := hrecK
      _ ≤ ENNReal.ofReal C * ∫⁻ y in L '' (χ '' K), ENNReal.ofReal (A * ef y) ∂μ := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' him
          (fun y hy => ENNReal.ofReal_le_ofReal (hpoint y hy)))
      _ ≤ ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (A * ef y) ∂μ := by
        exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul A)
          (Eventually.of_forall fun y => mul_nonneg hA (hfn y)), integral_const_mul,
          ← ENNReal.ofReal_mul hC]
        congr 1
        ring
  have hsq := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hC hA) (integral_nonneg hfn))).mp hlin
  change ‖s.spinorL2Embedding d‖ ^ 2 ≤ _
  rw [hvol, integral_smul_measure, ENNReal.toReal_ofReal hc.le]
  convert hsq using 1
  dsimp only [ef]
  simp only [smul_eq_mul]
  field_simp
  rfl

end Smoothability.SpinSpinCCompatibility
