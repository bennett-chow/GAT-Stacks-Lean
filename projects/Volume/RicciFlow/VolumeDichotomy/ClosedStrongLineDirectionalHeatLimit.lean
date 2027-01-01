/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineHeatDirectionalCommutator
import RicciFlow.VolumeDichotomy.ClosedStrongLineHessianEnergy

/-! # Directional heat comparison on every fixed strict-past interval

Bamler III, proof of the spatial kernel identity in
`Thm_limit_from_strong_splitting`. On each sufficiently late original row,
the strong heat coordinate is smooth on a band surrounding both times.
The distance to the two band endpoints gives a uniform denominator in the
Hessian estimate. The same selected coordinates work for all heat tests.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure
open RicciFlow.Geometry RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On every fixed strict-past interval, evolving the initial directional
derivative agrees in the limit with differentiating the evolved test.
The comparison uses the very same pole measures as the strong splitting
maps. A uniform initial gradient energy of the tests suffices. -/
theorem closedStrongLine_directional_heat_difference_tendsto
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {s d : ℝ} (hsd : s ≤ d) (hd : d < h)
    (u v : ℕ → ℝ → N → ℝ) (C : ℝ) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    let ν (n : ℕ) (t : ℝ) := conjugateKernelMeasure (g n) (K n) h (p n) t
    let heat (n : ℕ) (w : ℝ → N → ℝ) :=
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ) ∧
        ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun q => w q x) (sliceLaplacian (g n) t (w t) x) t
    let P (n : ℕ) (t : ℝ) (x : N) := (g n t).inner x
      (gradientFun (g n t) (y n 0 t) x) (gradientFun (g n t) (u n t) x)
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    (∀ᶠ n in atTop, heat n (u n) ∧ heat n (v n) ∧
      (∀ x, v n s x = P n s x) ∧ (∫ x, normGradSqFun (g n s) (u n s) x ∂ν n s) ≤ C) →
    Tendsto (fun n => ∫ x, |v n d x - P n d x| ∂ν n d) atTop (𝓝 0) := by
  intro K ν heat P hy htest
  let D := closedStrongLineAdmissibleDefect δ
  have hD := closedStrongLineAdmissibleDefect_tendsto hlim
  have hinv : Tendsto (fun n => (D n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hD, Eventually.of_forall (closedStrongLineAdmissibleDefect_pos δ)⟩)
  let m := min 1 ((h - d) / 2)
  have hm : 0 < m := lt_min zero_lt_one (half_pos (sub_pos.mpr hd))
  have bound : Tendsto (fun n => 2 * Real.sqrt (D n / m) * Real.sqrt (C / 2)) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp (hD.div_const m)
    simpa [Function.comp_def] using (hsqrt.const_mul 2).mul_const (Real.sqrt (C / 2))
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => abs_nonneg _) _ bound
  filter_upwards [hy, htest, hD.eventually (Iio_mem_nhds zero_lt_one),
    hD.eventually (Iio_mem_nhds (half_pos (sub_pos.mpr hd))),
    hinv.eventually (eventually_gt_atTop (h - s + 1))] with n hn ht hn1 hright hleft
  have hpos : 0 < D n := closedStrongLineAdmissibleDefect_pos δ n
  let l := splittingStart h (D n) 1
  let b := splittingEnd h (D n) 1
  have hl : m ≤ s - l := by
    dsimp only [l, splittingStart, one_pow, mul_one]
    change h - s + 1 < (D n)⁻¹ at hleft
    dsimp only [m]
    linarith only [hleft, min_le_left (1 : ℝ) ((h - d) / 2)]
  have hb : m ≤ b - d := by
    dsimp only [b, splittingEnd, one_pow, mul_one]
    change D n < (h - d) / 2 at hright
    dsimp only [m]
    linarith only [hright, min_le_right (1 : ℝ) ((h - d) / 2)]
  have hls : l < s := sub_pos.mp (hm.trans_le hl)
  have hdb : d < b := sub_pos.mp (hm.trans_le hb)
  have hin : Icc s d ⊆ Icc l b := Icc_subset_Icc hls.le hdb.le
  let J := closedPoleSlab n h hh
  let a := -((n : ℝ) + 1)
  have ha : a < h := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J := { base.metric := g n }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn ha (hg n)
  have hk := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
    (hg n).locallySmooth a (left_mem_Icc.mpr ha.le) h (right_mem_Icc.mpr ha.le) ha.le
  have smooth := (hg n).locallySmooth a (left_mem_Icc.mpr ha.le) h (right_mem_Icc.mpr ha.le) ha.le
  have whole := closedStrongLineAdmissibleDefect_window hh δ n
  have hlb : l ≤ b := hls.le.trans (hsd.trans hdb.le)
  have al := (whole (left_mem_Icc.mpr hlb)).1
  have bh := (whole (right_mem_Icc.mpr hlb)).2
  have hflow : Ioo l b ⊆ J.regular := Ioo_subset_Ioo al bh
  have he := hn.hessian_energy_le (S := S) hS hk smooth al le_rfl hflow whole
    ⟨hpos, hn1⟩ zero_lt_one hls hsd hdb 0
  have hess : (∫ t in s..d, ∫ x, normSq0S (g n t) x 2
      (hessTensorAt (g n t) (y n 0 t) x) ∂ν n t) ≤ D n / m := by
    have h₁ := div_le_div_of_nonneg_left hpos.le hm hl
    have h₂ := div_le_div_of_nonneg_left hpos.le hm hb
    apply he.trans
    change (D n * 1 ^ 2 / (s - l) + D n * 1 ^ 2 / (b - d)) / 2 ≤ D n / m
    simp only [one_pow, mul_one]
    linarith only [h₁, h₂]
  have hheat : heat n (y n 0) :=
    ⟨(hn.smooth 0).mono (prod_mono hin subset_rfl), fun t tt x =>
      (hn.heat 0 t (hin (Ioo_subset_Icc_self tt)) x).hasDerivAt
        (Icc_mem_nhds (hls.trans tt.1) (tt.2.trans hdb))⟩
  have hcompare := closedLine_heat_directional_commutator_le S hS hk smooth (al.trans hls.le)
    hsd hd le_rfl ((Ioo_subset_Ioo hls.le hdb.le).trans hflow) (hin.trans whole)
    (p n) (y n 0) (u n) (v n) hheat ht.1 ht.2.1 ht.2.2.1
  exact hcompare.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hess) (by norm_num))
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht.2.2.2 (by norm_num)))
    (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

end RicciFlow.VolumeDichotomy
