/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CriticalTestLimit

/-! Critical-energy cutoffs identify and eliminate the original measure's zero-set charge. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Analysis
  Integral.Measure Integral.DivergenceTheorem

/-- Smooth energy cutoffs recover exactly the original measure on the zero set,
with compact continuous tests and no finite-total-mass hypothesis. -/
theorem tendsto_integral_energy_cutoff_zero_set
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {e φ : X → ℝ} (he : Continuous e) (he0 : ∀ x, 0 ≤ e x)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i) (hεzero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, φ x * CutoffProfile.value (e x / ε i) ∂μ) atTop
      (𝓝 (∫ x in {x | e x = 0}, φ x ∂μ)) := by
  have hZ : MeasurableSet {x | e x = 0} := (isClosed_eq he continuous_const).measurableSet
  rw [← integral_indicator hZ]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |φ x|)
  · exact Eventually.of_forall fun i =>
      (hφ.mul (CutoffProfile.contDiff.continuous.comp (he.div_const (ε i)))).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (CutoffProfile.mem_Icc (e x / ε i)).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (CutoffProfile.mem_Icc _).2
  · exact (hφ.integrable_of_hasCompactSupport hφc).abs
  · apply Eventually.of_forall
    intro x
    by_cases hz : e x = 0
    · simp only [indicator_of_mem (show x ∈ {x | e x = 0} from hz), hz, zero_div,
        CutoffProfile.one_of_le_one (show (0 : ℝ) ≤ 1 by norm_num), mul_one]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem (show x ∉ {x | e x = 0} from hz)]
      have hp : 0 < e x := lt_of_le_of_ne (he0 x) (Ne.symm hz)
      apply tendsto_const_nhds.congr'
      filter_upwards [hεzero.eventually (gt_mem_nhds (half_pos hp))] with i hi
      rw [CutoffProfile.zero_of_two_le ((le_div_iff₀ (hε i)).mpr (by linarith)), mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original correction measure charges no zero-energy set when the actual
weighted Laplacian and gradient energies are locally integrable. -/
theorem measure_zero_set_eq_zero_of_sqrt_laplacian_identity
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ x, 0 ≤ e x)
    {ν : Measure M} [ν.Regular] (κ : ℝ)
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (e x) * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        (∫ x, φ x ∂ν) - κ * ∫ x, Real.sqrt (e x) * φ x ∂riemannianVolumeMeasure I M g)
    (hL : ∀ K : Set M, IsCompact K → IntegrableOn
      (fun x => |laplacian (LeviCivita g) g e x| / Real.sqrt (e x)) K
        (riemannianVolumeMeasure I M g))
    (hE : ∀ K : Set M, IsCompact K → IntegrableOn
      (fun x => normGradSqFun g e x / Real.sqrt (e x) ^ 3) K
        (riemannianVolumeMeasure I M g)) : ν {x | e x = 0} = 0 := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let Z := {x | e x = 0}
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hεzero : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have htest (φ : C^∞⟮I, M; ℝ⟯) (hφc : HasCompactSupport (φ : M → ℝ)) :
      (∫ x in Z, φ x ∂ν) = 0 := by
    let F (i : ℕ) : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun y => φ y * CutoffProfile.value (e y / ε i),
        φ.contMDiff.mul (CutoffProfile.contDiff.contMDiff.comp (he.div_const (ε i)))⟩
    have hFc (i : ℕ) : HasCompactSupport (F i : M → ℝ) := hφc.mul_right
    have hleft := tendsto_integral_sqrt_mul_laplacian_energy_cutoff_zero g he he0
      φ.contMDiff hφc (hL _ hφc) (hE _ hφc) hε hεzero
    have hright := tendsto_integral_energy_cutoff_zero_set (μ := ν) he.continuous he0
      φ.contMDiff.continuous hφc hε hεzero
    have hcorr := tendsto_integral_energy_cutoff_zero_set (μ := μ) he.continuous he0
      (he.continuous.sqrt.mul φ.contMDiff.continuous) hφc.mul_left hε hεzero
    have hcorr0 : (∫ x in Z, Real.sqrt (e x) * φ x ∂μ) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      simp only [show e x = 0 from hx, Real.sqrt_zero, zero_mul]
    simp only [Pi.mul_apply] at hcorr
    rw [hcorr0] at hcorr
    have hsum := hleft.add (hcorr.const_mul κ)
    have hsum' : Tendsto (fun i => ∫ x, F i x ∂ν) atTop (𝓝 0) := by
      have hz := hsum
      simp only [mul_zero, add_zero] at hz
      apply hz.congr'
      filter_upwards [] with i
      have hh := hν (F i) (hFc i)
      change (∫ x, Real.sqrt (e x) * ΔG g (F i) x ∂μ) =
        (∫ x, F i x ∂ν) - κ * ∫ x, Real.sqrt (e x) * F i x ∂μ at hh
      have hΔ (x : M) : laplacian (LeviCivita g) g
          (fun y => φ y * CutoffProfile.value (e y / ε i)) x = ΔG g (F i) x :=
        laplacian_levi_eq g (F i).contMDiff x
      simp only [hΔ]
      have hm : (fun x => Real.sqrt (e x) * φ x * CutoffProfile.value (e x / ε i)) =
          (fun x => Real.sqrt (e x) * F i x) := by funext x; exact mul_assoc _ _ _
      rw [hm]
      linarith only [hh]
    exact tendsto_nhds_unique hright hsum'
  have hm : ν.restrict Z = 0 := by
    apply measure_eq_of_integral_eq_smooth_compact (I := I)
    intro φ hφ
    simpa only [integral_zero_measure] using htest φ hφ
  have hh := congrArg (fun σ : Measure M => σ univ) hm
  simpa [Measure.restrict_apply_univ, Z] using hh

end DifferentialGeometry
