/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheat

/-! # Terminal scalar values without a prescribed density -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

/-- The proper spatial estimate and terminal values, for the same source
and physical evolution. There are no terminal evaluation data on input. -/
def nativeDiscPointCaloric {Y : Type*} [TopologicalSpace Y] (d : ℝ → Y → Y → ℝ)
    (T : ℝ) (P : ℝ → ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ f : Y →ᵇ ℝ,
    (∀ t ∈ Ioo s T, ∀ x y,
      |P s t f y - P s t f x| ≤ Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) * d t x y) ∧
    ∃ H : Y → ℝ, Continuous H ∧ TendstoUniformly (fun t x => P s t f x) H (𝓝[<] T)

/-- Compactness gives the coarse interior bounds on each proper
restart interval. Fixed bumps then test the terminal Cauchy property. -/
def nativeDiscMarkingPointcaloricContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ),
    Ioo 0 T ⊆ D.regular → IsSolutionOn S → nativeBumpGeometry S T univ →
    let d := fun t x y => (riemannianEDistOf (S.family.metric t) x y).toReal
    nativeDiscPointLength d (fun x y => (riemannianEDistOf h x y).toReal) T →
    ∀ P, nativeDiscPointHeat S T P → nativeDiscPointCaloric d T P

open DifferentialGeometry.Integral.DivergenceTheorem
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private edge_ball from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatEdge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval} {s T : ℝ}

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private lemma compact_spatial [PreconnectedSpace M] (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hg : Ioo s T ⊆ D.regular)
    (hsl : ∀ w ∈ Ioo s T, ∀ t ∈ Ioo w T, nativeForcingSlab S w t T)
    (u : ℝ → Sc) (hu : nativeInteriorHeat S s T u) (B : ℝ)
    (hB : ∀ r ∈ Ioo s T, ∀ y, |u r y| ≤ B)
    (t : ℝ) (ht : t ∈ Ioo s T) (x y : M) :
    |u t y - u t x| ≤ Real.sqrt (B ^ 2 / (2 * (t - s))) *
      (riemannianEDistOf (S.family.metric t) x y).toReal := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let g := S.family.metric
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
  have hq : ContinuousOn (fun p : ℝ × M => normGradSqFun (g p.1) (u p.1) p.2)
      (Ioo s T ×ˢ (univ : Set M)) :=
    (gradSq_joint g isOpen_Ioo (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) hg α i j) (fun r y => u r y) hu.1).continuousOn
  let A := B ^ 2 / (2 * (t - s))
  have hm (z : M) : normGradSqFun (g t) (u t) z ≤ A := by
    apply (le_div_iff₀' (mul_pos two_pos (sub_pos.mpr ht.1))).mpr
    refine (native_interior_variance S hS s T hg u v hu hv hj t ht ?_ z).trans
      (sub_le_self _ (sq_nonneg _))
    intro a ha
    obtain ⟨hl, K, hk, hr⟩ := (hsl a ⟨ha.1, ha.2.trans ht.2⟩ t ⟨ha.2, ht.2⟩).2 a ⟨le_rfl, ha.2⟩
    have hi : Icc a t ⊆ Ioo s T := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt ht.2⟩
    have hc : ContinuousOn (fun p : ℝ × M =>
        2 * (p.1 - a) * normGradSqFun (g p.1) (u p.1) p.2 + u p.1 p.2 ^ 2)
        (Ioo s T ×ˢ (univ : Set M)) :=
      ((continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const)).mul hq).add
        (hu.1.continuousOn.pow 2)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (hc.mono (prod_mono_left hi))
    refine ⟨K, C, hk, hl, fun r h w => ⟨hr r h w, ?_⟩⟩
    exact (le_abs_self _).trans (hC (r, w) ⟨⟨h.1.le, h.2⟩, mem_univ _⟩)
  let d := (riemannianEDistOf (g t) x y).toReal
  have ha : 0 ≤ A := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sub_nonneg.mpr ht.1.le))
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have he := edge_ball (g t) ((u t).contMDiff.of_le (by decide)) x y hd
    (lt_add_one d) (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (g t) x y)).symm.le ha
    (fun z _ => hm z)
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hd)
  rwa [mul_pow, Real.sq_sqrt ha, mul_comm]

private lemma compact_barrier (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hg : Ioo s T ⊆ D.regular)
    (hsl : ∀ w ∈ Ioo s T, ∀ t ∈ Ioo w T, nativeForcingSlab S w t T)
    (u : ℝ → Sc) (hu : nativeInteriorHeat S s T u) (B : ℝ) (hb : 0 ≤ B)
    (hB : ∀ r ∈ Ioo s T, ∀ y, |u r y| ≤ B)
    {w t ε C : ℝ} (hs : s < w) (hw : w < t) (ht : t < T) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (x : M) (χ : Sc) (hχ : ∀ y, χ y ∈ Icc 0 1) (hx : χ x = 1)
    (hΔ : ∀ r ∈ Ioc w t, ∀ y, -C ≤ ΔG (S.family.metric r) χ y)
    (ho : ∀ y ∈ tsupport χ, |u w y - u w x| ≤ ε)
    (σ : ℝ) (hσ : |σ| ≤ 1) :
    σ * (u t x - u w x) ≤ ε + 2 * B * (C * (t - w)) := by
  obtain ⟨hl, K, hk, hr⟩ := (hsl w ⟨hs, hw.trans ht⟩ t ⟨hw, ht⟩).2 w ⟨le_rfl, hw⟩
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
      (hg (hi (left_mem_Icc.mpr hw.le))) hk isOpen_Ioo hg hi' hl
      hr V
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

private lemma compact_limit (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hg : Ioo s T ⊆ D.regular) (hst : s < T)
    (hsl : ∀ w ∈ Ioo s T, ∀ t ∈ Ioo w T, nativeForcingSlab S w t T)
    (u : ℝ → Sc) (hu : nativeInteriorHeat S s T u) (B : ℝ) (hb : 0 ≤ B)
    (hB : ∀ r ∈ Ioo s T, ∀ y, |u r y| ≤ B) (hbump : nativeBumpGeometry S T univ)
    (hsp : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ r in 𝓝[<] T, ∀ y ∈ O, |u r y - u r x| ≤ ε)
    (x : M) : ∃ l : ℝ, Tendsto (fun r => u r x) (𝓝[<] T) (𝓝 l) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε he
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨O, ho, hx, hos⟩ := hsp x (ε / 4) he'
  obtain ⟨f, hf, hfc, hfs, hrange, hfx⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := II)
      isCompact_singleton ho (singleton_subset_iff.mpr hx)
  let χ : Sc := ⟨f, hf⟩
  have h1 : χ x = 1 :=
    ((eventually_nhdsSet_iff_forall.mp hfx) x (mem_singleton _)).self_of_nhds
  obtain ⟨C, a, hc, ha, hΔ⟩ :=
    hbump χ hfc (subset_univ _)
  have hlim : Tendsto (fun r => 2 * B * (C * (T - r))) (𝓝[<] T) (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => r) (𝓝[<] T) (𝓝 T) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_self, mul_zero] using (((hi.const_sub T).const_mul C).const_mul (2 * B))
  obtain ⟨w, hwo, ⟨hsw, hwt⟩, haw, hwε⟩ :=
    (hos.and ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hst)).and
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and
        (hlim.eventually (gt_mem_nhds he'))))).exists
  have hnear (t : ℝ) (ht : t ∈ Ioo w T) : dist (u t x) (u w x) < ε / 2 := by
    have hbar := compact_barrier S hS hg hsl u hu B hb hB hsw ht.1 ht.2 he'.le hc x χ hrange h1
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

omit [FiniteDimensional ℂ E] in
private lemma compact_equicontinuous [PreconnectedSpace M]
    (h : SmoothRiemannianMetric II M) (hst : s < T) (B : ℝ) (u : ℝ → Sc)
    (d : ℝ → M → M → ℝ)
    (he : nativeDiscPointLength d (fun x y => (riemannianEDistOf h x y).toReal) T)
    (hs : ∀ t ∈ Ioo s T, ∀ x y,
      |u t y - u t x| ≤ Real.sqrt (B ^ 2 / (2 * (t - s))) * d t x y)
    (x : M) (ε : ℝ) (hε : 0 < ε) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ r in 𝓝[<] T, ∀ y ∈ O, |u r y - u r x| ≤ ε := by
  let : PseudoMetricSpace M := h.toPseudoMetricSpace
  obtain ⟨L, _, hL⟩ := he
  let φ (p : ℝ × M) := Real.sqrt (B ^ 2 / (2 * (p.1 - s))) *
    (dist x p.2 + L * (T - p.1))
  have hne : 2 * ((T, x).1 - s) ≠ 0 := (mul_pos two_pos (sub_pos.mpr hst)).ne'
  have hc : ContinuousAt φ (T, x) := by unfold φ; fun_prop (disch := exact hne)
  have hh : φ (T, x) < ε := by simpa [φ] using hε
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp (hc (gt_mem_nhds hh))
  refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV, ?_⟩
  filter_upwards [hL, Ioo_mem_nhdsLT hst, mem_nhdsWithin_of_mem_nhds hU] with t hl ht htu
  intro y hy
  have hd : d t x y - dist x y ≤ L * (T - t) := (abs_le.mp (hl x y)).2
  have ht' : φ (t, y) < ε := hsub ⟨htu, interior_subset hy⟩
  exact (hs t ht x y).trans ((mul_le_mul_of_nonneg_left
    (show d t x y ≤ dist x y + L * (T - t) by linarith) (Real.sqrt_nonneg _)).trans ht'.le)

private lemma uniform_from_values {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (v : ℝ → Y → ℝ) (H : Y → ℝ)
    (hc : ∀ x, Tendsto (fun t => v t x) (𝓝[<] T) (𝓝 (H x)))
    (hsp : ∀ x : Y, ∀ ε : ℝ, 0 < ε → ∃ O : Set Y, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ r in 𝓝[<] T, ∀ y ∈ O, |v r y - v r x| ≤ ε) :
    TendstoUniformly v H (𝓝[<] T) := by
  apply tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε he x
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨O, ho, hx, hv⟩ := hsp x (ε / 3) hp
  refine ⟨O, ho.mem_nhds hx, ?_⟩
  filter_upwards [hv, Metric.tendsto_nhds.mp (hc x) _ hp] with t ht htx
  intro y hy
  have hl : |H y - H x| ≤ ε / 3 :=
    le_of_tendsto ((hc y).sub (hc x)).abs (hv.mono fun _ h => h y hy)
  rw [Real.dist_eq] at htx ⊢
  rw [abs_lt] at htx ⊢
  constructor <;> linarith only [htx, abs_le.mp hl, abs_le.mp (ht y hy)]

/-- First compare the gradient on each proper time interval. Use a
fixed neighborhood for all late clocks before choosing either time in
the Cauchy test. The compact carrier gives uniformity over the poles. -/
theorem native_disc_marking_pointcaloric : nativeDiscMarkingPointcaloricContract := by
  intro F _ _ _ Y _ _ _ _ _ _ D S h T hr hS hbump d hl P hp s hs f
  obtain ⟨u, hu, he⟩ := (hp.1 s hs f).1.2.1
  change ∀ t ∈ Ioo s T, ∀ y, P s t f y = u t y at he
  have hB (t) (ht : t ∈ Ioo s T) (y) : |u t y| ≤ ‖f‖ := by
    rw [← he t ht y]
    exact hp.2.1 s hs f t ⟨ht.1.le, ht.2⟩ y
  have hi : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.1.le
  have hg := hi.trans hr
  have hsl := (native_disc_marking_pointheat S T hr hS).2.1
  have hw := fun w (hw : w ∈ Ioo s T) => hsl w (hi hw)
  have hsp := compact_spatial S hS hg hw u hu ‖f‖ hB
  constructor
  · intro t ht x y
    rw [he t ht y, he t ht x]
    exact hsp t ht x y
  have hm := compact_equicontinuous h hs.2 ‖f‖ u d hl hsp
  choose H hH using compact_limit S hS hg hs.2 hw u hu ‖f‖ (norm_nonneg _) hB hbump hm
  have he' : (fun t x => P s t f x) =ᶠ[𝓝[<] T] (fun t x => u t x) := by
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    exact funext (he t ht)
  have hc := uniform_from_values (fun t x => u t x) H hH hm
  refine ⟨H, hc.continuous (Eventually.of_forall fun t => (u t).contMDiff.continuous).frequently,
    Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hc ε hε, he'] with t ht heq
  intro x
  rw [show P s t f x = u t x from congrFun heq x]
  exact ht x

end DifferentialGeometry.PDE.RicciFlow
end
