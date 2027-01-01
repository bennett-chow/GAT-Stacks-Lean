/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ConnectionJetComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.Interpolation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Fixed-background estimates from integrable intrinsic angular speeds

At each finite order, start the comparison at a level far enough out that its
remaining integrated speed is small. Before the first time the metric leaves
the fixed-reference neighbourhood, Qin's comparison controls the intrinsic
speed in the starting metric. Integration excludes that first exit. Compactness
allows us to transfer the resulting bound to any single prescribed reference.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.SphericalEnd
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompleteSpace E] [I.Boundaryless]
  [CompactSpace M]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Fiber" => TangentSpace I
local notation "Field" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

private theorem stays_below_of_interval_improvement {F : ℝ → ℝ} {a z : ℝ}
    (hc : ContinuousOn F (Ici a)) (ha : F a < z)
    (hi : ∀ t ≥ a, (∀ s ∈ Icc a t, F s ≤ z) → F t < z) :
    ∀ t ≥ a, F t < z := by
  intro b hab
  by_contra! hb
  let S := Icc a b ∩ F ⁻¹' {z}
  have hC := hc.mono (Icc_subset_Ici_self : Icc a b ⊆ Ici a)
  have hclosed : IsClosed S := hC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨c, hc', he⟩ := intermediate_value_Icc hab hC (show z ∈ Icc (F a) (F b) from ⟨ha.le, hb⟩)
  have hK : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨t, hleast⟩ := hK.exists_isLeast (show S.Nonempty from ⟨c, hc', he⟩)
  have ht : t ∈ Icc a b ∧ F t = z := hleast.1
  apply (hi t ht.1.1 _).ne ht.2
  intro s hs
  by_contra! hsg
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hs.1
    (hc.mono Icc_subset_Ici_self) (show z ∈ Icc (F a) (F s) from ⟨ha.le, hsg.le⟩)
  have hut := hleast.2 (show u ∈ S from ⟨⟨hu.1, hu.2.trans (hs.2.trans ht.1.2)⟩, hue⟩)
  have hst : s = t := le_antisymm hs.2 (hut.trans hu.2)
  exact hsg.ne' (hst ▸ ht.2)

/-- For order `p` an integral bound for the sum of the intrinsic velocity
norms through `p` produces a uniform order-`p` estimate in any fixed metric.
The speed, its covariant derivatives, and the metric family are genuine tensors. -/
theorem fixed_metric_jet_bound_of_integrable_intrinsic_speeds (g : ℝ → Metric)
    (h : ℝ → Field 2) (R : Metric) (p : ℕ) {c : ℝ}
    (hderiv : ∀ t > c, ∀ x v w,
      HasDerivAt (fun s => (g s).inner x v w) (h t x (vec2 v w)) t)
    (hsmooth : ∀ t > c, ∀ (Y Z : ContMDiffSection I E ∞ Fiber), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun w : ℝ × M => (g w.1).inner w.2 (Y w.2) (Z w.2)) (t, x))
    {e : ℝ → ℝ} (he : IntegrableOn e (Ioi c)) (he0 : ∀ s > c, 0 ≤ e s)
    (hjets : ∀ s > c, ∀ x : M,
      (∑ j ∈ Finset.range (p+1), tensor02CovDerivNormWith j (h s) (g s) (g s) x) ≤ e s) :
    ∃ B : ℝ, ∀ᶠ s in atTop, ∀ x : M, metricCovDerivNorm p (g s) R x ≤ B := by
  classical
  obtain ⟨D, hD, H⟩ := exists_tensor_speed_comparison_of_small_metric_jets (I := I) (M := M) p
  let n := (Module.finrank ℝ E : ℝ)
  let L := ∑ q ∈ Finset.range (p+1), √(n ^ (q+2))
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsize (q : ℕ) (hq : q ≤ p) : √(n ^ (q+2)) ≤ L :=
    Finset.single_le_sum (fun i _ => Real.sqrt_nonneg (n ^ (i+2))) (Finset.mem_range.mpr (by omega))
  have htail : Tendsto (fun a : ℝ => (L * D) * (∫ t in Ioi a, e t)) atTop (𝓝 0) := by
    have hz : Tendsto (fun a : ℝ => ∫ t in Ioi a, e t) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero (b := fun a : ℝ => a) (μ := (volume : Measure ℝ)) tendsto_id
    simpa only [mul_zero] using (tendsto_const_nhds (x := L * D)).mul hz
  obtain ⟨a, hca, hsmall⟩ := ((eventually_gt_atTop c).and
    (htail.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4))).exists
  let F := fun t : ℝ => metricDerivNormSupOn univ p (g t) (g a) (g a)
  have hcF : ContinuousOn F (Ici a) :=
    (continuousOn_metricJetSup_of_smooth_pairs g (g a) (J := Ioi c) hsmooth p).mono
      (fun _ ht => hca.trans_le ht)
  have hstay : ∀ t ≥ a, F t < 1/4 := by
    apply stays_below_of_interval_improvement hcF
    · dsimp only [F]
      rw [metricDerivNormSupOn_self]
      norm_num
    intro b hab hclose
    apply lt_of_le_of_lt _ hsmall
    have hIa : IntegrableOn e (Ioi a) := he.mono_set (Ioi_subset_Ioi hca.le)
    have ha0 : 0 ≤ᵐ[volume.restrict (Ioi a)] e := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using he0 s (hca.trans hs)
    have htail0 : 0 ≤ ∫ t in Ioi a, e t := integral_nonneg_of_ae ha0
    have hlocal : IntegrableOn e (Icc a b) := he.mono_set (fun _ ht => hca.trans_le ht.1)
    apply metricDerivNormSupOn_le_of_forall _ _ _ _ _ _ (by positivity)
    intro q hq x _
    have hpoint (t : ℝ) (ht : t ∈ Icc a b) (y : M) (j : ℕ) (hj : j ≤ p) :
        metricDerivNorm j (g t) (g a) (g a) y ≤ 1/4 :=
      (derivNorm_le_sup isCompact_univ hj _ _ _ (mem_univ y)).trans (hclose t ht)
    have hI := metricDerivNorm_le_speed_integral g h (g a) q hab (hlocal.const_mul D) x
      (fun t ht v => metricCovDeriv_hasDerivAt_of_metricSpeed g h (g a) (Ioi c) isOpen_Ioi
        hderiv hsmooth q (hca.trans_le ht.1) x v)
      (fun t ht => (H (g a) (g t) (hpoint t ht) (h t) q hq x).trans
        (mul_le_mul_of_nonneg_left (hjets t (hca.trans_le ht.1) x) hD))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab] at hI
    have hle := setIntegral_mono_set hIa ha0
      (.of_forall (fun _ ht => ht.1) : Ioc a b ≤ᵐ[volume] Ioi a)
    apply hI.trans
    calc
      _ ≤ L * (D * ∫ t in Ioi a, e t) :=
        mul_le_mul (hsize q hq) (mul_le_mul_of_nonneg_left hle hD)
          (mul_nonneg hD (integral_nonneg_of_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              using he0 s (hca.trans hs.1))))
          hL
      _ = _ := by ring
  obtain ⟨K, hK, HK⟩ := exists_metric_deriv_norm_reference_bound isCompact_univ (g a) R p
  obtain ⟨B, HB⟩ := metricCovDerivNorm_bddOn isCompact_univ p (g a) R
  refine ⟨B + K * ((p+1 : ℕ) * (1/4 : ℝ)), (eventually_ge_atTop a).mono fun s hs x => ?_⟩
  apply (covNorm_le_add p (g s) (g a) R x).trans
  apply add_le_add (HB x (mem_univ _))
  apply (HK (g s) (g a) p le_rfl x (mem_univ _)).trans
  apply mul_le_mul_of_nonneg_left _ hK
  calc
    _ ≤ ∑ _j ∈ Finset.range (p+1), (1/4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (derivNorm_le_sup isCompact_univ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        _ _ _ (mem_univ x)).trans (hstay s hs).le
    _ = _ := by simp

/-- In a fixed angular marking, the interpolated intrinsic speed bounds give
all the metric jets needed by the compactness theorem, for any preselected
smooth reference. The tail and bound may depend on the derivative order. -/
theorem fixed_metric_jet_bounds_of_speed_rates (g : ℝ → Metric) (h : ℝ → Field 2)
    (R : Metric) {α : ℝ} (hα : 0 < α)
    (hderiv : ∀ᶠ t in atTop, ∀ x v w,
      HasDerivAt (fun s => (g s).inner x v w) (h t x (vec2 v w)) t)
    (hsmooth : ∀ᶠ t in atTop, ∀ (Y Z : ContMDiffSection I E ∞ Fiber), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun w : ℝ × M => (g w.1).inner w.2 (Y w.2) (Z w.2)) (t, x))
    (h₀ : ∃ C > 0, ∀ᶠ s in atTop, ∀ x,
      s * tensor02CovDerivNormWith 0 (h s) (g s) (g s) x ≤ C * s ^ (-α))
    (hj : ∀ j : ℕ, 0 < j → ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ x,
      s * tensor02CovDerivNormWith j (h s) (g s) (g s) x ≤ B) :
    ∀ p : ℕ, ∃ B : ℝ, ∀ᶠ s in atTop, ∀ x : M, metricCovDerivNorm p (g s) R x ≤ B := by
  classical
  choose δ hδ C hC H using two_tensor_derivatives_integrable_rate g h hα h₀ hj
  intro p
  let F := Finset.range (p+1)
  let e (s : ℝ) := ∑ j ∈ F, C j * s ^ (-1 - δ j)
  obtain ⟨c, hc⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and
    (hderiv.and (hsmooth.and ((eventually_all_finset F).2 (fun j _ => H j)))))
  have hc' := zero_lt_one.trans_le (hc c le_rfl).1
  apply fixed_metric_jet_bound_of_integrable_intrinsic_speeds g h R p
    (fun t ht => (hc t ht.le).2.1) (fun t ht => (hc t ht.le).2.2.1) (e := e)
  · exact integrable_finsetSum F fun i _ =>
      (integrableOn_Ioi_rpow_of_lt (by linarith only [hδ i]) hc').const_mul (C i)
  · intro s hs
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hC i).le (Real.rpow_nonneg (hc'.le.trans hs.le) _)
  · intro s hs x
    exact Finset.sum_le_sum fun i hi => (hc s hs.le).2.2.2 i hi x

end BryantBlueprint.SphericalEnd
