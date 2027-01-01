/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardHeatMass
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactTrials

/-! # Local trace control by a centered square and one spatial bump -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local strong initial trace against each compact bump in the physical volume. -/
def nativeInitialSquare {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (s : ℝ) (f : M → ℝ) (u : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport χ → (∀ x, χ x ∈ Icc 0 1) →
    Tendsto (fun t => ∫ x, χ x * (u t x - f x) ^ 2
      ∂riemannianVolumeMeasure I M (S.family.metric t)) (𝓝[>] s) (𝓝 0)

/-- The slope of the barrier is determined by the bump and the heat range.
No value of the heat path on the lateral boundary enters. -/
def nativeHeatSquareBarrierContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s b T : ℝ, s < b → b < T → Ico s T ⊆ D.regular →
    ∀ (f : M → ℝ) (u : ℝ → C^∞⟮I, M; ℝ⟯), Continuous f →
    nativeInteriorHeat S s T u → nativeInitialSquare S s f u →
    ∀ (χ : C^∞⟮I, M; ℝ⟯) (z η R A : ℝ), HasCompactSupport χ →
    (∀ x, χ x ∈ Icc 0 1) → 0 ≤ η → 0 ≤ R → 0 ≤ A →
    (∀ x ∈ tsupport (χ : M → ℝ), (f x - z) ^ 2 ≤ η) →
    (∀ t ∈ Ioc s b, ∀ x, (u t x - z) ^ 2 ≤ R) →
    (∀ t ∈ Ioc s b, ∀ x, -A ≤ ΔG (S.family.metric t) χ x) →
    ∀ t ∈ Ioc s b, ∀ x,
      (u t x - z) ^ 2 ≤ 2 * η + R * (1 - χ x) + R * A * (t - s)

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private laplace_off from RicciFlow.Geometry.Flow.RicciFlow.NativeFirstExpansion
open private profile_le profile_nonpos from
  RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison
open private scalar_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation
open private cutRate heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private trace_cost from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatCutCost
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

private lemma compact_rate_nonpos (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s t T K : ℝ} (ht : t ∈ Ioo s T) (hr : t ∈ D.regular)
    (V : ℝ → Sc) (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s T ×ˢ (univ : Set M)))
    (hp : ∀ x, 0 ≤ V t x) (hc : HasCompactSupport (V t))
    (hd : ∀ x, deriv (fun r => V r x) t ≤ ΔG (S.family.metric t) (V t) x)
    (ψ : Sc) (hs : HasCompactSupport ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (he : ∀ x ∈ tsupport (V t), ψ x = 1)
    (hk : ∀ x ∈ tsupport (V t), -K ≤ metricScalarAt (S.family.metric t) x) :
    let g := S.family.metric t
    (∫ x, cutRate g V ψ K t x ∂riemannianVolumeMeasure I M g) ≤ 0 := by
  intro g
  let μ := riemannianVolumeMeasure I M g
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun r => V r p.2) p.1) (Ioo s T ×ˢ (univ : Set M)) := by
    intro p h
    exact (timeDeriv_smoothAt ((hv p h).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds h)) (by simp)).contMDiffWithinAt
  have hsc : Continuous (metricScalarAt g) :=
    slice_cont hS.smoothMetric.metricScalar_continuousOn hr
  have hi : Integrable (cutRate g V ψ K t) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (ψ.contMDiff.continuous.mul ((slice_cont hθ.continuousOn ht).sub
        ((continuous_const.add hsc).mul (V t).contMDiff.continuous))) hs.mul_right
  have hg := hasCompactSupport_grad_g g (V t) hc
  have hz : (∫ x, ΔG g (V t) x ∂μ) = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport g (gradG g (V t)) hg
  have hl : Integrable (ΔG g (V t)) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (Δ_g_contMDiff g (V t)).continuous (hasCompactSupport_divergence_g g hg)
  refine (integral_mono hi hl ?_).trans_eq hz
  intro x
  unfold cutRate
  by_cases hx : x ∈ tsupport (V t)
  · rw [he x hx, one_mul]
    exact (sub_le_self _ (mul_nonneg (neg_le_iff_add_nonneg'.mp (hk x hx)) (hp x))).trans (hd x)
  have hdx := hd x
  rw [laplace_off _ _ hx] at hdx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, sub_zero, laplace_off _ _ hx]
  exact mul_nonpos_of_nonneg_of_nonpos (hψ x) hdx

private lemma compact_vanish (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s b T : ℝ} (hsb : s < b) (hb : b < T) (hr : Ico s T ⊆ D.regular)
    (V : ℝ → Sc) (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s T ×ˢ (univ : Set M)))
    (hp : ∀ r ∈ Ioc s b, ∀ x, 0 ≤ V r x)
    (hd : ∀ r ∈ Ioc s b, ∀ x, deriv (fun t => V t x) r ≤ ΔG (S.family.metric r) (V r) x)
    {L : Set M} (hc : IsCompact L) (hL : ∀ r ∈ Ioc s b, tsupport (V r) ⊆ L)
    (hz : ∀ ψ : Sc, HasCompactSupport ψ → (∀ x, ψ x ∈ Icc 0 1) →
      Tendsto (fun r => ∫ x, ψ x * V r x ∂riemannianVolumeMeasure I M (S.family.metric r))
        (𝓝[>] s) (𝓝 0)) : ∀ x, V b x = 0 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hsc : ContinuousOn (fun p : ℝ × M => metricScalarAt (S.family.metric p.1) p.2)
      (Icc s b ×ˢ L) :=
    hS.smoothMetric.metricScalar_continuousOn.mono
      fun _ h => ⟨hr ⟨h.1.1, h.1.2.trans_lt hb⟩, mem_univ _⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hsc
  obtain ⟨ψ, hψ, hs, _, hpos, hnear⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      hc isOpen_univ (subset_univ _)
  let φ : Sc := ⟨ψ, hψ⟩
  have he (x : M) (hx : x ∈ L) : φ x = 1 :=
    (eventually_nhdsSet_iff_forall.mp hnear x hx).self_of_nhds
  have hi : Ioc s b ⊆ Ioo s T := fun _ h => ⟨h.1, h.2.trans_lt hb⟩
  have hsupport (r : ℝ) (h : r ∈ Ioc s b) : HasCompactSupport (V r) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hL r h)
  have h := trace_cost S hS hsb (abs_nonneg K) (le_refl (0 : ℝ)) isOpen_Ioo
    (Ioo_subset_Ico_self.trans hr) hi V hv φ hs (hz φ hs hpos) (by
      intro r h
      refine compact_rate_nonpos S hS (hi h) (hr (Ioo_subset_Ico_self (hi h))) V hv
        (hp r h) (hsupport r h) (hd r h) φ hs (fun x => (hpos x).1)
        (fun x hx => he x (hL r h hx)) ?_
      intro x hx
      have h₁ : |metricScalarAt (S.family.metric r) x| ≤ K :=
        hK (r,x) ⟨⟨h.1.le, h.2⟩, hL r h hx⟩
      exact (neg_le_neg (le_abs_self K)).trans (abs_le.mp h₁).1)
  have hb' : b ∈ Ioc s b := ⟨hsb, le_rfl⟩
  have he' (x : M) : φ x * V b x = V b x := by
    by_cases hx : x ∈ tsupport (V b)
    · rw [he _ (hL b hb' hx), one_mul]
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  simp only [he', mul_zero] at h
  let g := S.family.metric b
  let μ := riemannianVolumeMeasure I M g
  have hm : (∫ x, V b x ∂μ) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h (Real.exp_pos _)) (integral_nonneg (hp b hb'))
  have hint := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (V b).contMDiff.continuous (hsupport b hb')
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (hp b hb')) hint).mp hm
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact congrFun (Measure.eq_of_ae_eq hae (V b).contMDiff.continuous continuous_const)

private lemma localized_comparison (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s b T : ℝ} (hsb : s < b) (hb : b < T) (hr : Ico s T ⊆ D.regular)
    {u : ℝ → Sc} {f : M → ℝ} (hf : Continuous f) (hz : nativeInitialSquare S s f u)
    (V : ℝ → Sc) (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s T ×ˢ (univ : Set M)))
    (hd : ∀ r ∈ Ioc s b, ∀ x, deriv (fun t => V t x) r ≤ ΔG (S.family.metric r) (V r) x)
    {L : Set M} (hc : IsCompact L)
    (hL : ∀ r ∈ Ioc s b, ∀ x ∉ L, V r x ≤ 0)
    (he : ∀ r ∈ Ioc s b, ∀ x ∈ L, V r x ≤ 2 * (u r x - f x) ^ 2) :
    ∀ x, V b x ≤ 0 := by
  obtain ⟨hρ, _, h₀, _, hp, hpp, _⟩ := rho_spec
  let W : ℝ → Sc := fun r => ⟨fun x => rho (V r x), hρ.contMDiff.comp (V r).contMDiff⟩
  have hw (r : ℝ) (h : r ∈ Ioc s b) (x : M) :
      deriv (fun t => W t x) r ≤ ΔG (S.family.metric r) (W r) x := by
    have hi : r ∈ Ioo s T := ⟨h.1, h.2.trans_lt hb⟩
    have hh := ((hρ.differentiable (by simp) (V r x)).hasDerivAt.comp r
      (heat_slice_dt isOpen_Ioo hv hi x)).deriv
    refine le_trans hh.le ?_
    refine le_trans ?_ (Δ_g_comp_smooth (S.family.metric r) (V r) rho hρ x).symm.le
    exact (mul_le_mul_of_nonneg_left (hd r h x) (hp _).1).trans
      (le_add_of_nonneg_right (mul_nonneg (hpp _) (metric_inner_self_nonneg _ x _)))
  have hs (r : ℝ) (h : r ∈ Ioc s b) : tsupport (W r) ⊆ L := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    by_contra h'
    exact hx (h₀ _ (hL r h x h'))
  have hpos (r : ℝ) (x : M) : 0 ≤ W r x := (profile_le _).1
  suffices ∀ x, W b x = 0 from fun x => profile_nonpos (this x)
  refine compact_vanish S hS hsb hb hr W (hρ.contMDiff.comp_contMDiffOn hv)
    (fun r _ => hpos r) hw hc hs ?_
  intro ψ hψ hχ
  have hlim := (hz ψ hψ hχ).const_mul 2
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun r => integral_nonneg fun x =>
      mul_nonneg (hχ x).1 (hpos r x)) ?_
  filter_upwards [Ioo_mem_nhdsGT hsb] with r h
  let g := S.family.metric r
  let μ := riemannianVolumeMeasure I M g
  have hi : Integrable (fun x => ψ x * W r x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (ψ.contMDiff.continuous.mul (W r).contMDiff.continuous) hψ.mul_right
  have hj : Integrable (fun x => ψ x * (u r x - f x) ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (ψ.contMDiff.continuous.mul (((u r).contMDiff.continuous.sub hf).pow 2)) hψ.mul_right
  rw [← integral_const_mul]
  refine integral_mono hi (hj.const_mul 2) ?_
  intro x
  change ψ x * W r x ≤ 2 * (ψ x * (u r x - f x) ^ 2)
  rw [mul_left_comm]
  have h' : r ∈ Ioc s b := ⟨h.1, h.2.le⟩
  refine mul_le_mul_of_nonneg_left ((profile_le (V r x)).2.trans (max_le (by positivity) ?_))
    (hχ x).1
  by_cases hx : x ∈ L
  · exact he r h' x hx
  exact (hL r h' x hx).trans (by positivity)

private def squareExcess (u : ℝ → Sc) (χ : Sc) (s z η R A r : ℝ) : Sc :=
  let w := u r + ContMDiffMap.const (-z)
  w * w + R • χ + ContMDiffMap.const (-(2 * η + R + R * A * (r - s)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma excess_value (u : ℝ → Sc) (χ : Sc) (s z η R A r : ℝ) (x : M) :
    squareExcess u χ s z η R A r x =
      (u r x - z) ^ 2 - (2 * η + R * (1 - χ x) + R * A * (r - s)) := by
  change (u r x + -z) * (u r x + -z) + R * χ x + -(2 * η + R + R * A * (r - s)) = _
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma excess_sign (g : SmoothRiemannianMetric I M) (u : ℝ → Sc)
    (χ : Sc) (s z η R A r : ℝ) (x : M)
    (hu : HasDerivAt (fun t => u t x) (ΔG g (u r) x) r) (hR : 0 ≤ R)
    (hχ : -A ≤ ΔG g χ x) :
    let V := squareExcess u χ s z η R A
    deriv (fun t => V t x) r ≤ ΔG g (V r) x := by
  intro V
  let w : Sc := u r + ContMDiffMap.const (-z)
  have h := hu.add_const (-z)
  have htime := (((hasDerivAt_id' r).sub_const s).const_mul (R * A)).const_add (2 * η + R)
  have he : deriv (fun t => V t x) r =
      ΔG g (u r) x * w x + w x * ΔG g (u r) x + -(R * A * 1) :=
    (((h.mul h).add_const (R * χ x)).add htime.neg).deriv
  have hw : ΔG g w x = ΔG g (u r) x := by
    unfold w
    rw [Δ_g_add, Δ_g_const, add_zero]
  rw [he]
  change _ ≤ ΔG g (w * w + R • χ + ContMDiffMap.const (-(2 * η + R + R * A * (r - s)))) x
  rw [Δ_g_add, Δ_g_add, laplace_scale, Δ_g_const, scalar_square, hw]
  linarith only [mul_le_mul_of_nonneg_left hχ hR,
    metric_inner_self_nonneg g x (gradFun g w x)]

/-- Apply compact comparison to the excess of the square over the linear barrier. -/
theorem native_heat_square_barrier (S : SolutionOn (I := I) (M := M) D) :
    nativeHeatSquareBarrierContract S := by
  intro hS s b T _ hb hr f u hf hu hz χ z η R A hc hχ hη hR hA hfχ hub hΔ t ht x
  let V := squareExcess u χ s z η R A
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s T ×ˢ (univ : Set M)) := by
    have hw := hu.1.add (contMDiffOn_const (c := -z))
    exact ((hw.mul hw).add (contMDiffOn_const.mul
      (χ.contMDiff.comp contMDiff_snd).contMDiffOn)).add
        (contMDiff_const.add (contMDiff_const.mul
          (contMDiff_fst.sub contMDiff_const))).neg.contMDiffOn
  have hi : Ioc s t ⊆ Ioc s b := Ioc_subset_Ioc_right ht.2
  rw [← sub_nonpos, ← excess_value]
  refine localized_comparison S hS ht.1 (ht.2.trans_lt hb) hr hf hz V hv ?_
    (L := tsupport (χ : M → ℝ)) hc ?_ ?_ x
  · intro r h y
    exact excess_sign _ u χ s z η R A r y (hu.2 r ⟨h.1, (hi h).2.trans_lt hb⟩ y)
      hR (hΔ r (hi h) y)
  · intro r h y hy
    unfold V
    rw [excess_value, image_eq_zero_of_notMem_tsupport hy, sub_zero, mul_one]
    linarith only [hub r (hi h) y, hη, mul_nonneg (mul_nonneg hR hA) (sub_nonneg.mpr h.1.le)]
  intro r h y hy
  unfold V
  rw [excess_value]
  have hsq : (u r y - z) ^ 2 ≤ 2 * (u r y - f y) ^ 2 + 2 * (f y - z) ^ 2 := by
    nlinarith only [sq_nonneg (u r y - 2 * f y + z)]
  linarith only [hsq, hfχ y hy, mul_nonneg hR (sub_nonneg.mpr (hχ y).2),
    mul_nonneg (mul_nonneg hR hA) (sub_nonneg.mpr h.1.le)]

end DifferentialGeometry.PDE.RicciFlow
end
