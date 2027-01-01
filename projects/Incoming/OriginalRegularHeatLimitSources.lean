/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRegularHeatLimit
import OriginalContinuousHeatTraceSources

/-! # Terminal evaluation without a prior terminal row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One fixed proper source time. Neither a terminal density nor
a prior pointwise limit of the scalar heat enters the hypotheses. -/
def nativeRegularHeatLimitContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (s T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W),
    s < T → nativeVarianceGeometry S s T →
    (∀ᶠ r in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (S.family.metric r)) →
    nativeTerminalMetricLimit S T W h →
    ∀ (u : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯), nativeInteriorHeat S s T u →
      ∀ B : ℝ, 0 ≤ B → (∀ r ∈ Ioo s T, ∀ y, |u r y| ≤ B) →
      ∀ x : W, ∃ l : ℝ, Tendsto (fun r => u r x.val) (𝓝[<] T) (𝓝 l)

open DifferentialGeometry.Integral.DivergenceTheorem
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
variable {D : RealTimeInterval} {s T : ℝ}

private lemma regular_gradient (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hst : s < T) (hg : nativeVarianceGeometry S s T)
    (u : ℝ → Sc) (hu : nativeInteriorHeat S s T u) (B : ℝ) (hb : 0 ≤ B)
    (hB : ∀ r ∈ Ioo s T, ∀ y, |u r y| ≤ B) :
    ∀ᶠ r in 𝓝[<] T, ∀ y, normGradSqFun (S.family.metric r) (u r) y ≤ B ^ 2 / (T - s) := by
  let v : ℝ → Sc := fun _ => ContMDiffMap.const (B ^ 2)
  have hv : nativeInteriorHeat S s T v := by
    refine ⟨contMDiffOn_const, ?_⟩
    intro t _ x
    unfold v
    rw [Δ_g_const]
    exact hasDerivAt_const _ _
  have hj (r) (hr : r ∈ Ioo s T) (y) : u r y ^ 2 ≤ v r y := by
    change u r y ^ 2 ≤ B ^ 2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB r hr y) 2
  have h := native_log_variance S hS s T hg u v hu hv hj B hb hB
  filter_upwards [Ioo_mem_nhdsLT (show (s + T) / 2 < T by linarith)] with r hr
  intro y
  have hh := h r ⟨by linarith [hr.1], hr.2⟩ y
  change _ ≤ B ^ 2 - _ at hh
  apply (le_div_iff₀ (sub_pos.mpr hst)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith [hr.1] : T - s ≤ 2 * (r - s))
    (show 0 ≤ normGradSqFun (S.family.metric r) (u r) y from
      metric_inner_self_nonneg _ _ _)).trans (hh.trans (sub_le_self _ (sq_nonneg _)))

private lemma regular_barrier (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hg : nativeVarianceGeometry S s T)
    (u : ℝ → Sc) (hu : nativeInteriorHeat S s T u) (B : ℝ) (hb : 0 ≤ B)
    (hB : ∀ r ∈ Ioo s T, ∀ y, |u r y| ≤ B)
    {w t ε C : ℝ} (hs : s < w) (hw : w < t) (ht : t < T) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (x : M) (χ : Sc) (hχ : ∀ y, χ y ∈ Icc 0 1) (hx : χ x = 1)
    (hΔ : ∀ r ∈ Ioc w t, ∀ y, -C ≤ ΔG (S.family.metric r) χ y)
    (ho : ∀ y ∈ tsupport χ, |u w y - u w x| ≤ ε)
    (σ : ℝ) (hσ : |σ| ≤ 1) :
    σ * (u t x - u w x) ≤ ε + 2 * B * (C * (t - w)) := by
  obtain ⟨c, htc, hct⟩ := exists_between ht
  obtain ⟨K, hk, hr⟩ := (hg.2 w c hs (hw.trans htc) hct).2.2.2
  have hl := (hg.2 w t hs hw ht).2.1
  have hi : Icc w t ⊆ Ioo s T := fun _ h => ⟨hs.trans_le h.1, h.2.trans_lt ht⟩
  have hi' := Ioc_subset_Icc_self.trans hi
  let V (r : ℝ) : Sc := σ • u r + (2 * B) • χ +
    ContMDiffMap.const (-(σ * u w x + ε + 2 * B * (1 + C * (r - w))))
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s T ×ˢ univ) := by
    refine ((contMDiffOn_const.mul hu.1).add
      (contMDiffOn_const.mul (χ.contMDiff.comp contMDiff_snd).contMDiffOn)).add ?_
    exact (contMDiffOn_const.add (contMDiffOn_const.mul (contMDiffOn_const.add
      (contMDiffOn_const.mul (contMDiffOn_fst.sub contMDiffOn_const))))).neg
  have ha (r : ℝ) (h : r ∈ Icc w t) (y : M) : |σ * u r y| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (hB r (hi h) y)
  have hx' := abs_le.mp (ha w (left_mem_Icc.mpr hw.le) x)
  have hn : 0 ≤ 2 * B := by positivity
  have hv : V t x ≤ 0 := by
    refine native_bounded_comparison S hS w t K (2 * B) (Ioo s T) hw
      (hg.1 (hi (left_mem_Icc.mpr hw.le))) hk isOpen_Ioo hg.1 hi' hl
      (fun r h => hr r ⟨h.1, h.2.trans_lt htc⟩) V
      (hd.continuousOn.mono (prod_mono_left hi)) hd ?_ ?_ ?_ x
    · intro y
      change σ * u w y + 2 * B * χ y + -(σ * u w x + ε + 2 * B * (1 + C * (w - w))) ≤ 0
      by_cases h : y ∈ tsupport χ
      · have he' : σ * (u w y - u w x) ≤ ε := by
          apply (le_abs_self _).trans
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (ho y h)
        linarith only [he', mul_le_of_le_one_right hn (hχ y).2]
      rw [image_eq_zero_of_notMem_tsupport h]
      linarith only [hx'.1, (abs_le.mp (ha w (left_mem_Icc.mpr hw.le) y)).2, he]
    · intro r h y
      change σ * u r y + 2 * B * χ y + -(σ * u w x + ε + 2 * B * (1 + C * (r - w))) ≤ 2 * B
      have he' := mul_nonneg hn (mul_nonneg hc (sub_nonneg.mpr h.1.le))
      linarith only [hx'.1, (abs_le.mp (ha r (Ioc_subset_Icc_self h) y)).2, he,
        mul_le_of_le_one_right hn (hχ y).2, he']
    intro r h y
    have hd' := (((hu.2 r (hi' h) y).const_mul σ).add_const (2 * B * χ y)).add
      ((((((hasDerivAt_id' r).sub_const w).const_mul C).const_add 1).const_mul
        (2 * B)).const_add (σ * u w x + ε)).neg
    have hv' : deriv (fun a => V a y) r =
        σ * ΔG (S.family.metric r) (u r) y + -(2 * B * (C * 1)) := hd'.deriv
    rw [hv']
    unfold V
    rw [Δ_g_add, Δ_g_const, Δ_g_add, laplace_scale, laplace_scale]
    linarith only [mul_le_mul_of_nonneg_left (hΔ r h y) hn]
  change σ * u t x + 2 * B * χ x + -(σ * u w x + ε + 2 * B * (1 + C * (t - w))) ≤ 0 at hv
  rw [hx] at hv
  linarith only [hv]

/-- Choose the bump after the tolerance and before the two late clocks.
The source time and the regular point stay fixed. -/
theorem native_regular_heat_limit (S : SolutionOn (I := II) (M := M) D) :
    nativeRegularHeatLimitContract S := by
  intro hS s T W h hst hg hk hm u hu B hb hB x
  have hgrad := regular_gradient S hS hst hg u hu B hb hB
  have hsp := native_regular_heat_modulus S T W h hm u (B ^ 2 / (T - s))
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hst.le)) hgrad x
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε he
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨O, ho, hx, hO, hos⟩ := hsp (ε / 4) he'
  obtain ⟨f, hf, hfc, hfs, hrange, hfx⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := II)
      isCompact_singleton ho (singleton_subset_iff.mpr hx)
  let χ : Sc := ⟨f, hf⟩
  have h1 : χ x = 1 :=
    ((eventually_nhdsSet_iff_forall.mp hfx) x.val (mem_singleton _)).self_of_nhds
  obtain ⟨C, a, hc, ha, hΔ⟩ :=
    native_kahler_bumps S T W h hk hm χ hfc (hfs.trans hO)
  have hlim : Tendsto (fun r => 2 * B * (C * (T - r))) (𝓝[<] T) (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => r) (𝓝[<] T) (𝓝 T) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_self, mul_zero] using (((hi.const_sub T).const_mul C).const_mul (2 * B))
  obtain ⟨w, hwo, ⟨hsw, hwt⟩, haw, hwε⟩ :=
    (hos.and ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hst)).and
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and
        (hlim.eventually (gt_mem_nhds he'))))).exists
  have hnear (t : ℝ) (ht : t ∈ Ioo w T) : dist (u t x) (u w x) < ε / 2 := by
    have hbar := regular_barrier S hS hg u hu B hb hB hsw ht.1 ht.2 he'.le hc x.val χ hrange h1
      (fun r h' => hΔ r ⟨haw.1.trans h'.1, h'.2.trans_lt ht.2⟩)
      (fun y hy => hwo y (hfs hy))
    have hcost := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub ht.2.le (le_refl w)) hc)
      (show 0 ≤ 2 * B by positivity)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hbar 1 (by norm_num), hbar (-1) (by norm_num), hcost, hwε]
  refine ⟨Metric.ball (u w x) (ε / 2), ?_, ?_⟩
  · exact mem_map.mpr (mem_of_superset (Ioo_mem_nhdsLT hwt) fun t ht => hnear t ht)
  intro y hy z hz
  have hd := dist_triangle_right y z (u w x)
  linarith only [hd, Metric.mem_ball.mp hy, Metric.mem_ball.mp hz]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_heat_limit))

end DifferentialGeometry.PDE.RicciFlow
end
