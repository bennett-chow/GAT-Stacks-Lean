/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.LipschitzCollarCost
import CheegerColdingNaber.Geometry.Manifold.LipschitzCutoffCorrection
import CheegerColdingNaber.Geometry.Comparison.RicciBoundaryLayer
import CheegerColdingNaber.Analysis.Elliptic.RicciCutoffGap

/-! Actual compact boundary repair on Ricci-bounded balls, including collapsed balls.
Application: Cheeger1999, Corollary10.17, the boundary modification on pp491–492.
This proves the Lipschitz boundary step on smooth manifolds; the preceding transplantation
of limit-space Lipschitz competitors remains a separate obligation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Analysis Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Construct an actual compact Lipschitz correction, equal to the desired change
on the inner ball, with an explicit energy bound. Only the outer collar requires uniform closeness.
Its two errors are linear in
the transition width and quadratic in the uniform mismatch divided by width. -/
theorem exists_ricci_unit_ball_lipschitz_collar_repair
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f h : M → ℝ}
    {Kf : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (Kf : ℝ≥0∞) * riemannianEDistOf g x y)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o 1))
    {ε δ w L : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hw : 0 < w) (hw1 : w < 1)
    (hL : 0 ≤ L) (hhL : ∀ x ∈ riemannianBallOf g o 1, normGradSqFun g h x ≤ L)
    (hclose : ∀ x ∈ riemannianBallOf g o 1 \ riemannianBallOf g o (1 - w),
      |f x - h x| ≤ δ) :
    ∃ φ : M → ℝ, (∃ C : ℝ≥0, ∀ x y,
      edist (φ x) (φ y) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      HasCompactSupport φ ∧
      tsupport φ ⊆ riemannianBallOf g o 1 ∧
      EqOn (h + φ) f (riemannianBallOf g o (1 - w)) ∧
      IntegrableOn (normGradSqFun g (h + φ)) (riemannianBallOf g o 1)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o 1, normGradSqFun g (h + φ) x
        ∂riemannianVolumeMeasure I M g) ≤
      (1 + ε) * ((∫ x in riemannianBallOf g o 1, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g) +
        L * ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) *
          Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) * w *
            (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1)) +
      (1 + ε⁻¹) * (δ ^ 2 * (ricciCutoffGapBound (Module.finrank ℝ E) / w ^ 2)) *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o 1
  let K := riemannianBallOf g o (1 - w)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsOpen K := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hvol := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1)
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hvol.2
  have hEf := integrableOn_normGradSq_lipschitz_of_measure_ne_top g hf hvol.2
  have hEh : IntegrableOn (normGradSqFun g h) U μ := by
    apply (integrable_const L).mono_nonneg
      ((contMDiffOn_inner_gradFun g hU hh hh).continuousOn.aestronglyMeasurable hU.measurableSet)
      (Filter.Eventually.of_forall (normGradSqFun_nonneg g h))
    filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
    exact hhL x hx
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχone, hχg, _⟩ :=
    exists_smooth_ricci_cutoff_between_radii g hg hn o (a := 1 - w) (b := 1)
      (by linarith) (by linarith) (by norm_num) hRic
  have hχU : tsupport χ ⊆ U := by
    intro x hx
    exact (hχs hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 1)).mpr (by linarith))
  have hχK : EqOn χ (fun _ => 1) K := by
    intro x hx
    apply hχone
    exact (show riemannianEDistOf g o x < ENNReal.ofReal (1 - w) from hx).le
  obtain ⟨hφ, hφc, hφU, hφK, _⟩ :=
    cutoff_correction_lipschitz g hU hf hh hχ hχc hχU hχK
  have hcost := lipschitz_cutoff_mix_energy_le_collar_cost g hU hK hvol.2
    hf hh hχ (fun x _ => hχ01 x) hχK hEf hEh hε hδ hL hhL
    (C := ricciCutoffGapBound (Module.finrank ℝ E) / w ^ 2)
    (fun x _ => by simpa only [sub_sub_cancel] using hχg x) hclose
  have hlayer := riemannian_unit_boundary_layer_volume_le g hg o
    (a := 1 - w) (by linarith) (by linarith)
    (fun x hx => hRic x ((riemannianBallOf_mono g o (by norm_num : (1 : ℝ) ≤ 2)) hx))
  simp only [sub_sub_cancel] at hlayer
  refine ⟨fun x => χ x * (f x - h x), hφ, hφc, hφU, hφK, hcost.1, ?_⟩
  apply hcost.2.trans
  refine add_le_add ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1 + ε)
    refine add_le_add le_rfl ?_
    exact (mul_le_mul_of_nonneg_left hlayer hL).trans_eq (by ring)
  · apply mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset hvol.2)
    have hC := (ricci_cutoff_gap_bound_pos (n := Module.finrank ℝ E) (by omega)).le
    positivity
end DifferentialGeometry
