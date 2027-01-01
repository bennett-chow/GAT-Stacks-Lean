/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFisherSlabs

/-! # Quantitative weighted Fisher action in physical time -/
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

/-- Physical clock and row measure version of the integrated Fisher
inequality. Both logarithmic bounds use the actual normalized density. -/
def nativeFisherWindow {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (ρ : ℝ → C^∞⟮I, M; ℝ⟯)
    (ν : ℝ → Measure M) (s c B K : ℝ) : Prop :=
  let g := S.family.metric
  let V := fun t => (riemannianVolumeMeasure I M (g t)).real univ
  let L := fun t x => Real.log (ρ t x)
  let H := fun t => ∫ x, L t x ∂ν t
  let F := fun t => normGradSqFun (g t) (L t)
  let A := fun t => ∫ x, F t x ∂ν t
  (∀ t ∈ Icc s c, Integrable (L t) (ν t) ∧ -Real.log (V t) ≤ H t ∧ H t ≤ Real.log K) ∧
  (∀ᵐ t ∂volume.restrict (Ioc s c), Integrable (F t) (ν t)) ∧
  IntegrableOn A (Ioc s c) ∧
  (∫ t in Ioc s c, A t) ≤ 2 * (H c - H s + B * (c - s)) ∧
  (∫ t in Ioc s c, A t) ≤ 2 * (Real.log K + Real.log (V s) + B * (c - s))

/-- The physical measure is built from the prescribed density class.
The bound holds for each proper window of one smooth representative. -/
def nativeFisherActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (a T B K₀ m : ℝ) (ρ : ℝ → C^∞⟮I, M; ℝ⟯),
    let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
    nativeFisherFamily S a T B K₀ m ρ →
    ∀ k : ∀ t, Lp ℝ 2 (μ t), (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
      ∀ s c : ℝ, a < s → s < c → c < T →
        nativeFisherWindow S ρ (fun t => nativeRowMeasure (μ t) (k t))
          s c B (K₀ / (T - c) ^ m)

section
variable {U : Type*} [MeasurableSpace U]

private lemma fisher_reweight (μ : Measure U) (k : Lp ℝ 2 μ) {ρ : U → ℝ}
    (he : ρ =ᵐ[μ] k) (hp : ∀ x, 0 < ρ x) (f : U → ℝ) :
    (Integrable f (nativeRowMeasure μ k) ↔ Integrable (fun x => ρ x * f x) μ) ∧
    (∫ x, f x ∂nativeRowMeasure μ k) = ∫ x, ρ x * f x ∂μ := by
  have hm := (Lp.aestronglyMeasurable k).aemeasurable.ennreal_ofReal
  have ht : ∀ᵐ x ∂μ, ENNReal.ofReal (k x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hx : (fun x => (ENNReal.ofReal (k x)).toReal • f x) =ᵐ[μ]
      (fun x => ρ x * f x) := by
    filter_upwards [he] with x h
    rw [← h, ENNReal.toReal_ofReal (hp x).le, smul_eq_mul]
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' hm ht).trans (integrable_congr hx),
    (integral_withDensity_eq_integral_toReal_smul₀ hm ht f).trans (integral_congr_ae hx)⟩

private lemma fisher_entropy_bounds (μ : Measure U) [IsFiniteMeasure μ] {ρ : U → ℝ}
    {K : ℝ} (hp : ∀ x, 0 < ρ x) (hk : ∀ x, ρ x ≤ K)
    (hm : (∫ x, ρ x ∂μ) = 1) (hi : Integrable ρ μ)
    (hh : Integrable (fun x => ρ x * Real.log (ρ x)) μ) :
    -Real.log (μ.real univ) ≤ (∫ x, ρ x * Real.log (ρ x) ∂μ) ∧
    (∫ x, ρ x * Real.log (ρ x) ∂μ) ≤ Real.log K := by
  have hμ : NeZero μ := ⟨by intro h; rw [h, integral_zero_measure] at hm; exact zero_ne_one hm⟩
  let V := μ.real univ
  have hv : 0 < V := measureReal_univ_pos
  constructor
  · have he (x : U) : ρ x - V⁻¹ ≤ ρ x * Real.log (ρ x) + ρ x * Real.log V := by
      have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
        (mul_pos (hp x) hv)) (hp x).le
      rw [Real.log_mul (hp x).ne' hv.ne', mul_add, mul_sub, mul_one,
        mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (hp x).ne', mul_one] at h
      exact h
    have hz := integral_mono (hi.sub (integrable_const V⁻¹)) (hh.add (hi.mul_const _)) he
    rw [integral_sub' hi (integrable_const _), integral_const, smul_eq_mul,
      integral_add' hh (hi.mul_const _), integral_mul_const, hm, one_mul, mul_inv_cancel₀ hv.ne']
      at hz
    change -Real.log V ≤ _
    linarith
  · have h := integral_mono hh (hi.mul_const (Real.log K))
      (fun x => mul_le_mul_of_nonneg_left (Real.log_le_log (hp x) (hk x)) (hp x).le)
    rwa [integral_mul_const, hm, one_mul] at h

end

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma fisher_log_grad (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < ρ x) :
    (fun x => ρ x * normGradSqFun g (fun y => Real.log (ρ y)) x) =
      rowFisherDensity g ρ := by
  funext x
  have hlog := Real.hasDerivAt_log (hp x).ne'
  have he : gradFun g (fun y => Real.log (ρ y)) x = (ρ x)⁻¹ • gradFun g ρ x := by
    rw [gradFun_comp g hlog.differentiableAt (ρ.contMDiff.mdifferentiable (by simp) x),
      hlog.deriv]
  rw [normGradSqFun, he]
  simp only [map_smul, smul_apply, smul_eq_mul, rowFisherDensity]
  rw [← mul_assoc, mul_inv_cancel₀ (hp x).ne', one_mul]

private lemma fisher_reflect {s c : ℝ} (h : s < c)
    (A : ℝ → ℝ) (P : ℝ → Prop)
    (hp : ∀ᵐ r ∂timeMeasure (c - s), P (c - r))
    (hi : Integrable (fun r => A (c - r)) (timeMeasure (c - s))) :
    (∀ᵐ t ∂volume.restrict (Ioc s c), P t) ∧ IntegrableOn A (Ioc s c) ∧
    (∫ t in Ioc s c, A t) = ∫ r, A (c - r) ∂timeMeasure (c - s) := by
  have hd := sub_nonneg.mpr h.le
  have hj : IntervalIntegrable (fun r => A (c - r)) volume 0 (c - s) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd).mpr hi
  refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mp ?_, ?_⟩
  · have hr := (ae_restrict_iff' measurableSet_Icc).mp hp
    have ht := (volume.measurePreserving_sub_left c).quasiMeasurePreserving.ae hr
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [ht] with t ht
    intro htc
    simpa only [sub_sub_cancel] using
      ht ⟨sub_nonneg.mpr htc.2, sub_le_sub_left htc.1.le c⟩
  · simpa only [sub_zero, sub_sub_cancel] using (hj.comp_sub_left c).symm
  · rw [timeMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd,
      intervalIntegral.integral_comp_sub_left, sub_zero, sub_sub_cancel,
      intervalIntegral.integral_of_le h.le]

/-- Change from volume to the prescribed row before reflecting the
time integral. The logarithm is taken on its unique smooth lift. -/
theorem native_fisher_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeFisherActionContract S := by
  intro a T B K₀ m ρ μ hf k he s c hs hsc hc
  let ν := fun t => nativeRowMeasure (μ t) (k t)
  let K := K₀ / (T - c) ^ m
  unfold nativeFisherWindow
  intro g V L H F A
  obtain ⟨hslab, hest⟩ := hf.2.2 s c hs hsc hc
  obtain ⟨hr, hp, hi, hb⟩ := hest
  have hsub : Icc s c ⊆ Ioo a T := fun _ ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hc⟩
  have ht' (r : ℝ) (h : r ∈ Icc 0 (c - s)) : c - r ∈ Icc s c :=
    ⟨le_sub_comm.mpr h.2, sub_le_self _ h.1⟩
  have hpos (t : ℝ) (ht : t ∈ Icc s c) (x : M) : 0 < ρ t x :=
    ((hf.2.1 t (hsub ht)).2 x).1.1
  have hh (t : ℝ) (ht : t ∈ Icc s c) : H t = ∫ x, ρ t x * Real.log (ρ t x) ∂μ t :=
    (fisher_reweight (μ t) (k t) (he t (hsub ht)) (hpos t ht) (L t)).2
  have hent (t : ℝ) (ht : t ∈ Icc s c) :
      Integrable (L t) (ν t) ∧ -Real.log (V t) ≤ H t ∧ H t ≤ Real.log K := by
    have ht0 : c - t ∈ Icc 0 (c - s) :=
      ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 c⟩
    have h1 := hslab.2.2.1 (c - t) ht0
    have h2 := hr (c - t) ht0
    simp only [sub_sub_cancel] at h1 h2
    let : IsFiniteMeasure (μ t) := h1.1
    rw [hh t ht]
    exact ⟨(fisher_reweight (μ t) (k t) (he t (hsub ht)) (hpos t ht) (L t)).1.mpr h2.2.1,
      fisher_entropy_bounds (μ t) (hpos t ht) (fun x => (h1.2.2 x).1) h1.2.1 h2.1 h2.2.1⟩
  let W := fun t => rowFisherDensity (g t) (ρ t)
  have hW (t : ℝ) (ht : t ∈ Icc s c) :
      (Integrable (F t) (ν t) ↔ Integrable (W t) (μ t)) ∧
      A t = ∫ x, W t x ∂μ t := by
    have hw := fisher_reweight (μ t) (k t) (he t (hsub ht)) (hpos t ht) (F t)
    have hl : (fun x => ρ t x * F t x) = W t := fisher_log_grad (g t) (ρ t) (hpos t ht)
    rw [hl] at hw
    exact hw
  have hmem : ∀ᵐ r ∂timeMeasure (c - s), c - r ∈ Icc s c :=
    (ae_restrict_mem measurableSet_Icc).mono ht'
  have heq : (fun r => A (c - r)) =ᵐ[timeMeasure (c - s)]
      (fun r => ∫ x, W (c - r) x ∂μ (c - r)) :=
    hmem.mono fun _ hr' => (hW _ hr').2
  obtain ⟨hp', hi', he'⟩ := fisher_reflect hsc A (fun t => Integrable (F t) (ν t))
    ((hmem.and hp).mono fun _ h => (hW _ h.1).1.mpr h.2)
    ((integrable_congr heq).mpr hi)
  have h₁ : (∫ t in Ioc s c, A t) ≤ 2 * (H c - H s + B * (c - s)) := by
    rw [he', integral_congr_ae heq, hh c ⟨hsc.le, le_rfl⟩, hh s ⟨le_rfl, hsc.le⟩]
    simpa only [sub_zero, sub_sub_cancel] using hb
  refine ⟨hent, hp', hi', h₁, h₁.trans ?_⟩
  change _ ≤ 2 * (Real.log K + Real.log (V s) + B * (c - s))
  linarith only [(hent c ⟨hsc.le, le_rfl⟩).2.2, (hent s ⟨le_rfl, hsc.le⟩).2.1]

end DifferentialGeometry.PDE.RicciFlow
end
