/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeFullBarrierGreen
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Classical
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative

/-! # Native mass-dual time trace of a full smooth scalar family -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] in
private lemma compact_time_value_bound {J : Set ℝ} {f : ℝ × M → ℝ}
    (hf : ContinuousOn f (J ×ˢ (univ : Set M))) {K : Set M} (hK : IsCompact K)
    {a b : ℝ} (hab : Icc a b ⊆ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : Icc a b) x, x ∈ K → |f (t, x)| ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hf.mono (prod_mono hab (subset_univ K)))
  refine ⟨max A 0, le_max_right _ _, fun t x hx => ?_⟩
  exact (show |f (t, x)| ≤ A from by
    simpa only [Real.norm_eq_abs] using hA (t, x) ⟨t.property, hx⟩).trans (le_max_left _ _)

private lemma finite_open_volume (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U] :
    IsFiniteMeasure (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasure ((riemannianVolumeMeasure I M g).restrict U) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  have hm := map_riemannianVolumeMeasure_restrictOpen g U
  let : IsFiniteMeasure (Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))) := hm.symm ▸ inferInstance
  exact Measure.isFiniteMeasure_of_map continuous_subtype_val.measurable.aemeasurable

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] in
private lemma barrier_bounded_continuous {J : Set ℝ} (hJ : IsOpen J)
    {f : ℝ × M → ℝ} (hf : ContinuousOn f (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {a b : ℝ} (hab : Icc a b ⊆ J)
    (A : ℝ) (ha : ∀ (t : Icc a b) x, x ∈ K → |f (t, x)| ≤ A) :
    ∃ B : Icc a b → BoundedContinuousFunction U ℝ,
      Continuous B ∧ ∀ t x, B t x = f (t, (x : M)) := by
  have hs (t : Icc a b) : Continuous (fun x : U => f (t, (x : M))) := by
    exact hf.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun x => ⟨hab t.property, mem_univ _⟩)
  let B : Icc a b → BoundedContinuousFunction U ℝ := fun t =>
    BoundedContinuousFunction.mkOfBound ⟨_, hs t⟩ (2 * A) (fun x y => by
      change |f (t, (x : M)) - f (t, (y : M))| ≤ 2 * A
      exact (abs_sub _ _).trans (by linarith [ha t x (hUK x.property), ha t y (hUK y.property)]))
  refine ⟨B, ?_, fun _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ r in 𝓝 (t : ℝ), ∀ x ∈ K, |f (r, x) - f (t, x)| < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hn := (hJ.prod isOpen_univ).mem_nhds (show ((t : ℝ), x) ∈ J ×ˢ univ from
      ⟨hab t.property, trivial⟩)
    have hd : ContinuousAt (fun p : ℝ × M => |f p - f (t, p.2)|) ((t : ℝ), x) := by
      have hslice : Continuous (fun y : M => f (t, y)) :=
        hf.comp_continuous (continuous_const.prodMk continuous_id)
          (fun y => ⟨hab t.property, mem_univ y⟩)
      exact (((hf _ ⟨hab t.property, trivial⟩).continuousAt hn).sub
        (hslice.comp continuous_snd).continuousAt).abs
    exact hd.eventually (gt_mem_nhds (by simpa using half_pos hε))
  have het := continuous_subtype_val.continuousAt.tendsto.eventually he
  filter_upwards [het] with r hr
  exact ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε / 2)).mpr
    (fun x => by change |f (r, (x : M)) - f (t, (x : M))| ≤ ε / 2
                 exact (hr x (hUK x.property)).le)).trans_lt
      (half_lt_self hε)


private lemma dual_family (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContinuousOn f (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U]
    {T : ℝ} (hTJ : Icc 0 T ⊆ J) :
    ∃ F : Icc 0 T → TensorH1Compl (g.restrictOpen U) 0 0 →L[ℝ] ℝ,
      Continuous F ∧ ∀ (t : Icc 0 T) v,
        Integrable (fun x : U => f (t, (x : M)) * scalarH1ToL2 (g.restrictOpen U) v x)
          (riemannianVolumeMeasure I U (g.restrictOpen U)) ∧
        F t v = ∫ x : U, f (t, (x : M)) * scalarH1ToL2 (g.restrictOpen U) v x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  let q := g.restrictOpen U
  let μ := riemannianVolumeMeasure I U q
  let : IsFiniteMeasure μ := finite_open_volume g hK U hUK
  obtain ⟨A, _, ha⟩ := compact_time_value_bound hf hK hTJ
  obtain ⟨B, hB, hBe⟩ := barrier_bounded_continuous hJ hf hK U hUK hTJ A ha
  let L : Icc 0 T → Lp ℝ 2 μ := fun t => BoundedContinuousFunction.toLp 2 μ ℝ (B t)
  have hL : Continuous L := (BoundedContinuousFunction.toLp 2 μ ℝ).continuous.comp hB
  have he (t : Icc 0 T) : L t =ᵐ[μ] (fun x : U => f (t, (x : M))) := by
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (B t)] with x hx
    exact hx.trans (hBe t x)
  let F := fun t => ((innerSL ℝ) (L t)).comp (scalarH1ToL2 q)
  refine ⟨F, ((innerSL ℝ).continuous.comp hL).clm_comp continuous_const, ?_⟩
  intro t v
  have hLm : MemLp (L t) 2 μ := Lp.memLp _
  have hfmem : MemLp (fun x : U => f (t, (x : M))) 2 μ := (memLp_congr_ae (he t)).mp hLm
  refine ⟨hfmem.integrable_mul (Lp.memLp (scalarH1ToL2 q v)), ?_⟩
  change ⟪L t, scalarH1ToL2 q v⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he t] with x hx
  rw [Real.inner_apply, hx]

omit [I.Boundaryless] in
private lemma scalar_core_derivative (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {f d : ℝ × M → ℝ}
    (hf : ContinuousOn f (J ×ˢ (univ : Set M)))
    (hd : ContinuousOn d (J ×ˢ (univ : Set M)))
    (hder : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => f (s, x)) (d (t, x)) t)
    (S : SmoothCcTensorH1 g 0 0) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => ∫ x, f (s, x) * TensorRSField.scalar0 S.toCcTensor.toSection x
      ∂riemannianVolumeMeasure I M g)
      (∫ x, d (t, x) * TensorRSField.scalar0 S.toCcTensor.toSection x
        ∂riemannianVolumeMeasure I M g) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hs := (TensorRSField.scalar0_smooth S.toCcTensor.toSection).continuous.comp
    (continuous_snd : Continuous (Prod.snd : ℝ × M → M))
  apply DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support hJ
    (SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor) _
    (hf.mul hs.continuousOn) (hd.mul hs.continuousOn) _ ht
  · intro s x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · intro s hs x
    exact (hder s hs x).mul_const _

private lemma core_scalar_pairing (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (S : SmoothCcTensorH1 g 0 0) :
    (∫ x, f x * scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) x
      ∂riemannianVolumeMeasure I M g) =
    ∫ x, f x * TensorRSField.scalar0 S.toCcTensor.toSection x
      ∂riemannianVolumeMeasure I M g := by
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  apply integral_congr_ae
  filter_upwards [(SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp] with x hx
  rw [hx]

theorem exists_precompact_full_scalar_time_trace
    (g : SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {T : ℝ} (hT : 0 < T) (hTJ : Icc 0 T ⊆ J) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := g.restrictOpen U
    ∃ r : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
      (∀ t ∈ Icc 0 T, ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x : U => φ (t, (x : M)) * scalarH1ToL2 q v x)
          (riemannianVolumeMeasure I U q) ∧
        r.toFun t v = ∫ x : U, φ (t, (x : M)) * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U q) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x : U => deriv (fun s => φ (s, (x : M))) t * scalarH1ToL2 q v x)
          (riemannianVolumeMeasure I U q) ∧
        r.deriv t v = ∫ x : U, deriv (fun s => φ (s, (x : M))) t * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U q) ∧
      ∀ v : TensorH1Compl q 0 0,
        r.initial v = ∫ x : U, φ (0, (x : M)) * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U q := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let q := g.restrictOpen U
  let V := TensorH1Compl q 0 0
  let θ : ℝ × M → ℝ := fun p => deriv (fun s => φ (s, p.2)) p.1
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ θ (J ×ˢ (univ : Set M)) := by
    intro p hp
    exact (timeDeriv_smoothAt
      ((hφ p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))
      (by simp)).contMDiffWithinAt
  have hder (t : ℝ) (ht : t ∈ J) (x : M) :
      HasDerivAt (fun s => φ (s, x)) (θ (t, x)) t := by
    have hh := ((hφ (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp) |>.hasDerivAt
  obtain ⟨F, hF, hFe⟩ := dual_family g hJ hφ.continuousOn hK U hUK hTJ
  obtain ⟨G, hG, hGe⟩ := dual_family g hJ hθ.continuousOn hK U hUK hTJ
  let w : ℝ → V →L[ℝ] ℝ := fun t => if ht : t ∈ Icc 0 T then F ⟨t, ht⟩ else 0
  let d : ℝ → V →L[ℝ] ℝ := fun t => if ht : t ∈ Icc 0 T then G ⟨t, ht⟩ else 0
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) : w t = F ⟨t, ht⟩ := dite_eq_left ht
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : d t = G ⟨t, ht⟩ := dite_eq_left ht
  have hdc : ContinuousOn d (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hG.congr (fun t => (hd t t.property).symm)
  let ev : SmoothCcTensorH1 q 0 0 → (V →L[ℝ] ℝ) →L[ℝ] ℝ := fun S =>
    ContinuousLinearMap.apply ℝ ℝ (smoothToTensorH1Compl q 0 0 S)
  have hev : Function.Injective (fun z : V →L[ℝ] ℝ => fun S => ev S z) := by
    intro z y hzy
    ext v
    exact congrFun ((denseRange_smoothToTensorH1Compl q 0 0).equalizer z.continuous y.continuous
      (funext (fun S => congrFun hzy S))) v
  have hφU : ContinuousOn (fun p : ℝ × U => φ (p.1, (p.2 : M)))
      (J ×ˢ (univ : Set U)) := hφ.continuousOn.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hθU : ContinuousOn (fun p : ℝ × U => θ (p.1, (p.2 : M)))
      (J ×ˢ (univ : Set U)) := hθ.continuousOn.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, mem_univ _⟩)
  have heval (S : SmoothCcTensorH1 q 0 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => ev S (w s)) (ev S (d t)) (Icc 0 T) t := by
    have hp := scalar_core_derivative q hJ hφU hθU
      (fun s hs x => hder s hs x) S (hTJ ht)
    have hf (s : ℝ) (hs : s ∈ Icc 0 T) :
        ev S (w s) = ∫ x : U, φ (s, (x : M)) * TensorRSField.scalar0 S.toCcTensor.toSection x
          ∂riemannianVolumeMeasure I U q := by
      change w s (smoothToTensorH1Compl q 0 0 S) = _
      rw [hw s hs, (hFe ⟨s, hs⟩ _).2, core_scalar_pairing]
    have hdt : ev S (d t) = ∫ x : U,
        θ (t, (x : M)) * TensorRSField.scalar0 S.toCcTensor.toSection x
          ∂riemannianVolumeMeasure I U q := by
      change d t (smoothToTensorH1Compl q 0 0 S) = _
      rw [hd t ht, (hGe ⟨t, ht⟩ _).2, core_scalar_pairing]
    rw [hdt]
    exact hp.hasDerivWithinAt.congr hf (hf t ht)
  obtain ⟨r, hr0, hr, hrd⟩ := exists_timeH1_of_hasDerivWithinAt_separating ev hev hT w d hdc heval
  refine ⟨r, ?_, ?_, ?_⟩
  · intro t ht v
    refine ⟨(hFe ⟨t, ht⟩ v).1, ?_⟩
    rw [hr ht, hw t ht]
    exact (hFe ⟨t, ht⟩ v).2
  · filter_upwards [hrd, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htt
    intro v
    refine ⟨(hGe ⟨t, htt⟩ v).1, ?_⟩
    rw [ht, hd t htt]
    exact (hGe ⟨t, htt⟩ v).2
  · intro v
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    change (timeH1.trace0 _ T r) v = _
    rw [hr0, hw 0 h0]
    exact (hFe ⟨0, h0⟩ v).2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
