/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.Bamler.Spacetime.OpenParabolic

/-! # Original backward laws along bounded-curvature short native clock segments

The kernel comparison is at the SAME prescribed earlier slice. It is obtained
from native Proposition 9.16(a), not from an asserted P-star containment.
-/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow RicciFlow.Geometry
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.Closing

private theorem smaller_backward_tube_subset_open {I : Set ℝ} {X : Type*}
    [TopologicalSpace X] (S : RicciFlowSpacetime I X) (x : X) {r T : ℝ}
    (hr : 0 < r) (small : T < r ^ 2) :
    S.parabolicNbhd x (r/2) T 0 ⊆ S.openParabolicNbhd x r (r^2) (r^2) := by
  intro z hz
  obtain ⟨y,hy,t,ht,path⟩ := S.mem_parabolicNbhd.mp hz
  have member : z ∈ S.parabolicNbhd x r (r^2) (r^2) := by
    refine S.mem_parabolicNbhd.mpr ⟨y,S.sliceBall_mono x (by linarith) hy,t,?_,path⟩
    constructor <;> linarith [ht.1,ht.2,sq_nonneg r]
  refine ⟨member,?_⟩
  change S.time z ∈ Ioo (S.time x - r^2) (S.time x + r^2)
  rw [path.time_eq]
  constructor <;> linarith [ht.1,ht.2,sq_pos_of_pos hr]

/-- One constant is chosen before the flow and centers. A genuine open,
bounded-curvature native tube controls the original two backward laws at ANY
common earlier base. Both endpoints are the actual survival-worldline points. -/
theorem exists_common_past_kernel_bound_of_open_unscathed_tube (H : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (ord : I.OrdConnected) (nontriv : I.Nontrivial)
        (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart),
        (∀ t ∈ I, ∃ s ∈ I, s < t) → F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
        let S := F.regularPartSpacetime ord nontriv compat
        ∀ (x y : F.regularPart) {r : ℝ}, 0 < r →
        ∀ (order : y.val.time ≤ x.val.time),
        S.SurvivesTo x y.val.time y →
        ((x.val.time : ℝ) - y.val.time < r^2) →
        S.IsOpenUnscathed x r (r^2) (r^2) →
        S.RmBoundedOn (S.openParabolicNbhd x r (r^2) (r^2)) (r^2)⁻¹ →
        ∀ (a : I) (hay : a ≤ y.val.time),
          wassersteinOnePrimal
            (F.kernelProbability a x.val.time (hay.trans order) x.val.point)
            (F.kernelProbability a y.val.time hay y.val.point) ≤
              ENNReal.ofReal (C * Real.sqrt ((x.val.time : ℝ) - y.val.time)) := by
  obtain ⟨C,positive,bound⟩ :=
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isUnscathed H 4
  refine ⟨C,positive,?_⟩
  intro I F ord nontriv compat past conc intrinsic S x y r hr order path small safe curv a hay
  have safeSmall := safe.isUnscathed (half_lt_self hr) small (sq_pos_of_pos hr)
  have reciprocal : (r^2)⁻¹ ≤ ((r/2)^2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (sq_pos_of_pos (half_pos hr)) (show (r/2)^2 ≤ r^2 by nlinarith [sq_nonneg r])
  have curvSmall : S.RmBoundedOn
      (S.parabolicNbhd x (r/2) ((x.val.time : ℝ) - y.val.time) 0) ((r/2)^2)⁻¹ := by
    intro φ hφ p hp
    exact (curv φ hφ p (smaller_backward_tube_subset_open S x hr small hp)).trans reciprocal
  have endpoint := bound F ord nontriv compat past conc intrinsic x y.val.time order
    (half_pos hr) safeSmall curvSmall
    (show (x.val.time : ℝ) - y.val.time ≤ 4 * (r/2)^2 by nlinarith)
    y.val.point (by rw [path.survivalPoint_eq])
  have self : F.kernelProbability y.val.time y.val.time le_rfl y.val.point =
      (Measure.dirac y.val.point).toProbabilityMeasure := by
    apply Subtype.ext
    change F.kernel y.val.time y.val.time le_rfl y.val.point = Measure.dirac y.val.point
    rw [F.kernel_refl,ProbabilityTheory.Kernel.id_apply]
  have contraction := F.wassersteinOnePrimal_kernel_mono_of_terminal_times
    a y.val.time x.val.time y.val.time hay order le_rfl x.val.point y.val.point
  rw [self] at contraction
  refine contraction.trans ?_
  rw [wassersteinOnePrimal_comm]
  exact endpoint

/-- A finite enlargement at the SAME earlier base retains every transported
footpoint. The reference probability may be the prescribed terminal-pole row. -/
theorem common_base_window_transport_lt {I : Set ℝ} (F : MetricFlow.{u} I)
    (a t u : I) (hat : a ≤ t) (hau : a ≤ u)
    (reference : ProbabilityMeasure (F.Slice a)) (x : F.Slice t) (y : F.Slice u)
    {A : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (inside : wassersteinOnePrimal reference (F.kernelProbability a t hat x) < A)
    (cost : wassersteinOnePrimal (F.kernelProbability a t hat x)
      (F.kernelProbability a u hau y) ≤ ENNReal.ofReal B) :
    wassersteinOnePrimal reference (F.kernelProbability a u hau y) <
      ENNReal.ofReal ((A : ℝ) + B) := by
  calc
    _ ≤ wassersteinOnePrimal reference (F.kernelProbability a t hat x) +
        wassersteinOnePrimal (F.kernelProbability a t hat x) (F.kernelProbability a u hau y) :=
      wassersteinOnePrimal_triangle _ _ _
    _ < (A : ℝ≥0∞) + ENNReal.ofReal B :=
      ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top cost) inside cost
    _ = _ := by rw [ENNReal.ofReal_add A.coe_nonneg hB, ENNReal.ofReal_coe_nnreal]

end RicciFlow.VolumeDichotomy.Closing
