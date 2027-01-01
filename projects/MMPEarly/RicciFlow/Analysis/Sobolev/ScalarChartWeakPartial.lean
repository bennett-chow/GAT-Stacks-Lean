/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarChartPartial
import RicciFlow.Analysis.Sobolev.ScalarH1Projection
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative
import Mathlib.Topology.Sequences

/-!
# Weak coordinate partials of the native scalar H¹ completion

The canonical local partial maps satisfy ordinary unweighted weak derivative
identities. Every convergent compact-core sequence has the same full L² limits.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma core_data (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (S : SmoothCcTensorH1 g 0 0) :
    let q := Chart.chartPushedRaw I α (TensorRSField.scalar0 S.toCcTensor.toSection)
    let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    MemLp q 2 (volume.restrict O) ∧
      (Q (smoothToTensorH1Compl g 0 0 S) : Eucl → ℝ) =ᵐ[volume.restrict O] q ∧
      ∀ i : Fin (Module.finrank ℝ E),
        MemLp (fun y => fderiv ℝ q y (EuclideanSpace.single i 1)) 2 (volume.restrict O) := by
  obtain ⟨_, _, _, _, _, _, hq, hb, _⟩ :=
    exists_scalarChartPartial_bounds g α O hO hOc hOs
  exact ⟨(hq S).1, (hq S).2.2.1, fun i => (hb i S).1⟩

private lemma raw_error_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → Lp ℝ 2 μ} {f : ℕ → X → ℝ} {U : Lp ℝ 2 μ}
    (hF : Tendsto F atTop (𝓝 U)) (hf : ∀ n, (F n : X → ℝ) =ᵐ[μ] f n) :
    Tendsto (fun n => eLpNorm (fun x => f n x - U x) 2 μ) atTop (𝓝 0) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F U).mp hF
  apply h.congr'
  exact Eventually.of_forall (fun n => eLpNorm_congr_ae ((hf n).sub EventuallyEq.rfl))

/-- Every native core sequence converging in H¹ has the actual scalar and partial L² limits,
including the full-sequence raw representative error norms. -/
theorem scalarChart_tendsto_of_core_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (S : ℕ → SmoothCcTensorH1 g 0 0) (a : TensorH1Compl g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a)) :
    let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    Tendsto (fun n => Q (smoothToTensorH1Compl g 0 0 (S n))) atTop (𝓝 (Q a)) ∧
    Tendsto (fun n => eLpNorm (fun y =>
      Chart.chartPushedRaw I α (TensorRSField.scalar0 (S n).toCcTensor.toSection) y -
        (Q a : Eucl → ℝ) y) 2 (volume.restrict O)) atTop (𝓝 0) ∧
    ∀ i : Fin (Module.finrank ℝ E),
      Tendsto (fun n => scalarChartPartialCore g α hO hOc hOs i (S n)) atTop
        (𝓝 (scalarChartPartial g α hO hOc hOs i a)) ∧
      Tendsto (fun n => eLpNorm (fun y =>
        fderiv ℝ (Chart.chartPushedRaw I α
          (TensorRSField.scalar0 (S n).toCcTensor.toSection)) y (EuclideanSpace.single i 1) -
          (scalarChartPartial g α hO hOc hOs i a : Eucl → ℝ) y) 2
          (volume.restrict O)) atTop (𝓝 0) := by
  dsimp only
  let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  have hQ : Tendsto (fun n => Q (smoothToTensorH1Compl g 0 0 (S n))) atTop (𝓝 (Q a)) :=
    (Q.continuous.tendsto a).comp hS
  refine ⟨hQ, raw_error_tendsto hQ (fun n => (core_data g α hO hOc hOs (S n)).2.1),
    fun i => ?_⟩
  have hD : Tendsto (fun n => scalarChartPartialCore g α hO hOc hOs i (S n)) atTop
      (𝓝 (scalarChartPartial g α hO hOc hOs i a)) := by
    simpa only [Function.comp_def, scalarChartPartial_apply_core] using
      ((scalarChartPartial g α hO hOc hOs i).continuous.tendsto a).comp hS
  exact ⟨hD, raw_error_tendsto hD (fun n => scalarChartPartialCore_coeFn g α hO hOc hOs i (S n))⟩

private lemma exists_core_sequence (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) := by
  have hd := UniformSpace.Completion.denseRange_coe
    (α := SmoothCcTensorH1 g 0 0) a
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hd
  choose S hS using hu
  refine ⟨S, hlim.congr' (Eventually.of_forall (fun n => ?_))⟩
  exact (hS n).symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma core_weak (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O)
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (S : SmoothCcTensorH1 g 0 0) (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun y => fderiv ℝ (Chart.chartPushedRaw I α
        (TensorRSField.scalar0 S.toCcTensor.toSection)) y (EuclideanSpace.single i 1))
      (Chart.chartPushedRaw I α (TensorRSField.scalar0 S.toCcTensor.toSection)) O := by
  apply Euclidean.hasWeakPartialDeriv_of_contDiffOn hO _ i
  have hc := (scalarOnE_contDiffOn α
    (TensorRSField.scalar0_smooth S.toCcTensor.toSection)).comp
    (toEuclidean (E := E)).symm.contDiff.contDiffOn
    (show MapsTo (toEuclidean (E := E)).symm
      (Chart.chartTargetEuclid (I := I) α) (extChartAt I α).target from by
        rintro y ⟨z, hz, rfl⟩
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz)
  refine (hc.of_le (by simp)).congr ?_ |>.mono hOs
  intro y hy
  exact Chart.chartPushedRaw_apply_of_mem α _ hy

/-- The actual completion partial is the ordinary unweighted weak coordinate derivative. -/
theorem scalarChartPartial_hasWeakPartialDeriv
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv i (scalarChartPartial g α hO hOc hOs i a : Eucl → ℝ)
      (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a) : Eucl → ℝ) O := by
  obtain ⟨S, hS⟩ := exists_core_sequence g a
  have hlim := scalarChart_tendsto_of_core_tendsto g α hO hOc hOs S a hS
  apply DeGiorgi.HasWeakPartialDeriv.of_eLpNormApprox_p (p := 2) hO (by norm_num)
      (by simpa using Lp.memLp (chartRestrictionLp g α hO.measurableSet hOc hOs 2
        (scalarH1ToL2 g a)))
      (by simpa using Lp.memLp (scalarChartPartial g α hO hOc hOs i a))
      (fun n => core_weak g α hO (subset_closure.trans hOs) (S n) i)
      (fun n => ?_) (by simpa using hlim.2.1) (fun n => ?_)
      (by simpa using (hlim.2.2 i).2)
  · have hm := (core_data g α hO hOc hOs (S n)).1.sub
      (Lp.memLp (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a)))
    norm_num only [ENNReal.ofReal_ofNat] at ⊢
    exact MemLp.ae_eq (Eventually.of_forall (fun _ => rfl)) hm
  · have hm := ((core_data g α hO hOc hOs (S n)).2.2 i).sub
      (Lp.memLp (scalarChartPartial g α hO hOc hOs i a))
    norm_num only [ENNReal.ofReal_ofNat] at ⊢
    exact MemLp.ae_eq (Eventually.of_forall (fun _ => rfl)) hm

/-- Any other local L² tuple satisfying the same weak identities equals the canonical partials. -/
theorem scalarChartPartial_eq_of_hasWeakPartialDeriv
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) (i : Fin (Module.finrank ℝ E))
    (γ : Lp ℝ 2 (volume.restrict O))
    (hγ : DeGiorgi.HasWeakPartialDeriv i (γ : Eucl → ℝ)
      (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a) : Eucl → ℝ) O) :
    γ = scalarChartPartial g α hO hOc hOs i a := by
  apply Lp.ext
  exact hγ.ae_eq hO (scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs a i)
    ((Lp.memLp γ).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))

/-- A Cauchy sequence in the native seminormed core has a completion limit and the same
full scalar/coordinate-partial L² limits, with the actual raw error norms. -/
theorem exists_scalarChart_limits_of_cauchySeq
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (S : ℕ → SmoothCcTensorH1 g 0 0) (hS : CauchySeq S) :
    ∃ a : TensorH1Compl g 0 0,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) ∧
    let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    Tendsto (fun n => Q (smoothToTensorH1Compl g 0 0 (S n))) atTop (𝓝 (Q a)) ∧
    Tendsto (fun n => eLpNorm (fun y =>
      Chart.chartPushedRaw I α (TensorRSField.scalar0 (S n).toCcTensor.toSection) y -
        (Q a : Eucl → ℝ) y) 2 (volume.restrict O)) atTop (𝓝 0) ∧
    ∀ i : Fin (Module.finrank ℝ E),
      Tendsto (fun n => scalarChartPartialCore g α hO hOc hOs i (S n)) atTop
        (𝓝 (scalarChartPartial g α hO hOc hOs i a)) ∧
      Tendsto (fun n => eLpNorm (fun y =>
        fderiv ℝ (Chart.chartPushedRaw I α
          (TensorRSField.scalar0 (S n).toCcTensor.toSection)) y (EuclideanSpace.single i 1) -
          (scalarChartPartial g α hO hOc hOs i a : Eucl → ℝ) y) 2
          (volume.restrict O)) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    ((smoothToTensorH1Compl g 0 0).uniformContinuous.comp_cauchySeq hS)
  exact ⟨a, ha, scalarChart_tendsto_of_core_tendsto g α hO hOc hOs S a ha⟩

/-- Every native H¹ completion element has genuine compact-core approximants with the
canonical scalar and coordinate-partial whole-sequence limits. -/
theorem exists_scalarChart_core_approximation
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) :
    ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) ∧
    let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    Tendsto (fun n => Q (smoothToTensorH1Compl g 0 0 (S n))) atTop (𝓝 (Q a)) ∧
    Tendsto (fun n => eLpNorm (fun y =>
      Chart.chartPushedRaw I α (TensorRSField.scalar0 (S n).toCcTensor.toSection) y -
        (Q a : Eucl → ℝ) y) 2 (volume.restrict O)) atTop (𝓝 0) ∧
    ∀ i : Fin (Module.finrank ℝ E),
      Tendsto (fun n => scalarChartPartialCore g α hO hOc hOs i (S n)) atTop
        (𝓝 (scalarChartPartial g α hO hOc hOs i a)) ∧
      Tendsto (fun n => eLpNorm (fun y =>
        fderiv ℝ (Chart.chartPushedRaw I α
          (TensorRSField.scalar0 (S n).toCcTensor.toSection)) y (EuclideanSpace.single i 1) -
          (scalarChartPartial g α hO hOc hOs i a : Eucl → ℝ) y) 2
          (volume.restrict O)) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := exists_core_sequence g a
  exact ⟨S, hS, scalarChart_tendsto_of_core_tendsto g α hO hOc hOs S a hS⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
