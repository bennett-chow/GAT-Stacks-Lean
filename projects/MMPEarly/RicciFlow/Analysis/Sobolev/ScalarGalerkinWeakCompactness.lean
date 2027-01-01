/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGalerkinUniformEnergy
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Weak compactness of actual finite scalar Galerkin evolutions

The same subsequence passes the moving physical mass and energy test pairings.
The bound is produced before all finite trial spaces; no limiting PDE is assumed.
-/

noncomputable section
open Filter Set MeasureTheory Function
open scoped Topology NNReal ENNReal InnerProductSpace RealInnerProductSpace

/-- Extract a weak subsequence inside the closed span of the given sequence. -/
private theorem hilbert_weak_subsequence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (s : ℕ → V) (R : ℝ≥0) (hs : ∀ n, ‖s n‖ ≤ (R : ℝ)) :
    ∃ (a : V) (φ : ℕ → ℕ), StrictMono φ ∧ ‖a‖ ≤ (R : ℝ) ∧
      ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (s (φ n))) atTop (𝓝 (l a)) := by
  let K := (Submodule.span ℝ (Set.range s)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (K : Set V) := by
    simpa only [K, Submodule.topologicalClosure_coe] using
      (Set.countable_range s).isSeparable.span (R := ℝ) |>.closure
  let : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  let t : ℕ → K := fun n => ⟨s n,
    (Submodule.span ℝ (Set.range s)).le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self n))⟩
  let z : ℕ → WeakDual ℝ K := fun n =>
    (InnerProductSpace.toDual ℝ K (t n)).toWeakDual
  have hz : ∀ n, z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ K) (R : ℝ) := by
    intro n
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    change ‖InnerProductSpace.toDual ℝ K (t n)‖ ≤ (R : ℝ)
    rw [(InnerProductSpace.toDual ℝ K).norm_map]
    exact hs n
  obtain ⟨w, hw, φ, hφ, hwlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ K (0 : StrongDual ℝ K) (R : ℝ)) hz
  let b : K := (InnerProductSpace.toDual ℝ K).symm w.toStrongDual
  let a : V := b
  refine ⟨a, φ, hφ, ?_, ?_⟩
  · have hw' : ‖w.toStrongDual‖ ≤ (R : ℝ) := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hw
    simpa only [a, b, Submodule.norm_coe, (InnerProductSpace.toDual ℝ K).symm.norm_map]
      using hw'
  · intro l
    let q : StrongDual ℝ K := l.comp K.subtypeL
    let v : K := (InnerProductSpace.toDual ℝ K).symm q
    have heq (n : ℕ) : z n v = l (s n) := by
      calc
        z n v = ⟪t n, v⟫_ℝ := rfl
        _ = ⟪v, t n⟫_ℝ := real_inner_comm _ _
        _ = q (t n) := InnerProductSpace.toDual_symm_apply
        _ = l (s n) := rfl
    have hval : w v = l a := by
      calc
        w v = ⟪b, v⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪v, b⟫_ℝ := real_inner_comm _ _
        _ = q b := InnerProductSpace.toDual_symm_apply
        _ = l a := rfl
    simpa only [Function.comp_def, heq, hval] using
      ((WeakDual.eval_continuous v).tendsto w).comp hwlim

private lemma hilbert_weak_liminf
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (s : ℕ → V) {B : ℝ} (hB : 0 ≤ B) (hs : ∀ n, ‖s n‖ ^ 2 ≤ B) :
    ∃ (a : V) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun n => ℓ (s (σ n))) atTop (𝓝 (ℓ a))) ∧
      ‖a‖ ^ 2 ≤ Filter.liminf (fun n => ‖s n‖ ^ 2) atTop ∧
      Filter.liminf (fun n => ‖s n‖ ^ 2) atTop ≤ B := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun n => sq_nonneg ‖s n‖))
  have hhi : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hs)
  obtain ⟨ψ, hψ, hψlim⟩ := (MapClusterPt.liminf hhi.isCoboundedUnder_ge hlo).tendsto_subseq
  let R : ℝ≥0 := ⟨Real.sqrt B, Real.sqrt_nonneg _⟩
  have hnorm (n : ℕ) : ‖s (ψ n)‖ ≤ (R : ℝ) := by
    have := hs (ψ n)
    have := Real.sq_sqrt hB
    have := Real.sqrt_nonneg B
    change ‖s (ψ n)‖ ≤ Real.sqrt B
    nlinarith [norm_nonneg (s (ψ n))]
  obtain ⟨a, θ, hθ, _, hweak⟩ := hilbert_weak_subsequence (fun n => s (ψ n)) R hnorm
  let σ := ψ ∘ θ
  have hsq : Tendsto (fun n => ‖s (σ n)‖ ^ 2) atTop
      (𝓝 (Filter.liminf (fun n => ‖s n‖ ^ 2) atTop)) := hψlim.comp hθ.tendsto_atTop
  have hainner : Tendsto (fun n => ⟪a, s (σ n)⟫_ℝ) atTop (𝓝 (‖a‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, σ, Function.comp_def] using
      hweak (innerSL ℝ a)
  have hlower : ‖a‖ ^ 2 ≤ Filter.liminf (fun n => ‖s n‖ ^ 2) atTop := by
    have hp (n : ℕ) : 2*⟪a, s (σ n)⟫_ℝ ≤ ‖a‖ ^ 2 + ‖s (σ n)‖ ^ 2 := by
      have hh := sq_nonneg ‖a - s (σ n)‖
      rw [norm_sub_sq_real] at hh
      linarith
    have hh := le_of_tendsto_of_tendsto' (hainner.const_mul 2)
      (tendsto_const_nhds.add hsq) hp
    linarith
  exact ⟨a, σ, hψ.comp hθ, hweak, hlower,
    le_of_tendsto hψlim (Eventually.of_forall (fun n => hs (ψ n)))⟩

private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma integral_norm_mul {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f h : Lp V 2 μ) :
    (∫ x, ‖f x‖ * ‖h x‖ ∂μ) ≤ ‖f‖ * ‖h‖ := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => f x) (ENNReal.ofReal 2) μ by simpa using Lp.memLp f)
    (show MemLp (fun x => h x) (ENNReal.ofReal 2) μ by simpa using Lp.memLp h)
  have hroot (r : ℝ) (hr : 0 ≤ r) : (r ^ 2) ^ ((2 : ℝ)⁻¹) = r := by
    rw [show (2 : ℝ)⁻¹ = (1/2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  simpa only [Real.rpow_two, one_div, lp_square,
    hroot _ (norm_nonneg _)] using hh

private lemma pair_aestronglyMeasurable
    {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace K] [TopologicalSpace.PseudoMetrizableSpace K]
    (B : K → V →L[ℝ] V →L[ℝ] ℝ)
    (hc : Continuous (fun z : K × (V × V) => B z.1 z.2.1 z.2.2))
    (p : ℝ → K) (hp : Continuous p) (μ : Measure ℝ)
    (f h : ℝ → V) (hf : AEStronglyMeasurable f μ) (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun r => B (p r) (f r) (h r)) μ := by
  have hpair : AEStronglyMeasurable (fun r => (p r, (f r, h r))) μ :=
    hp.aestronglyMeasurable.prodMk (hf.prodMk hh)
  exact hc.comp_aestronglyMeasurable hpair

section IntegralPair
variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {μ : Measure α}
variable (B : α → V →L[ℝ] V →L[ℝ] ℝ)
  (hm : ∀ f h : α → V, AEStronglyMeasurable f μ → AEStronglyMeasurable h μ →
    AEStronglyMeasurable (fun x => B x (f x) (h x)) μ)
  {C : ℝ} (hb : ∀ x v w, |B x v w| ≤ C * ‖v‖ * ‖w‖)

include hm hb in
private lemma integral_pair_integrable (f h : Lp V 2 μ) :
    Integrable (fun x => B x (f x) (h x)) μ := by
  apply (((Lp.memLp f).norm.integrable_mul (Lp.memLp h).norm).const_mul C).mono'
    (hm f h (Lp.memLp f).aestronglyMeasurable (Lp.memLp h).aestronglyMeasurable)
  exact ae_of_all _ (fun x => by
    simpa only [Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using hb x (f x) (h x))

private def integrated_bilin_test (hC : 0 ≤ C) (h : Lp V 2 μ) : Lp V 2 μ →L[ℝ] ℝ := by
  let ℓ : Lp V 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, B x (f x) (h x) ∂μ
      map_add' := by
        intro f k
        rw [← integral_add (integral_pair_integrable B hm hb f h)
          (integral_pair_integrable B hm hb k h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f k] with x hx
        rw [hx, Pi.add_apply, map_add, add_apply]
      map_smul' := by
        intro r f
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r f] with x hx
        simp only [hx, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul] }
  apply ℓ.mkContinuous (C * ‖h‖)
  intro f
  change ‖∫ x, B x (f x) (h x) ∂μ‖ ≤ _
  calc
    _ ≤ ∫ x, ‖B x (f x) (h x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * (‖f x‖ * ‖h x‖) ∂μ :=
      integral_mono (integral_pair_integrable B hm hb f h).norm
        (((Lp.memLp f).norm.integrable_mul (Lp.memLp h).norm).const_mul C)
        (fun x => by simpa only [Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using hb x (f x) (h x))
    _ = C * (∫ x, ‖f x‖ * ‖h x‖ ∂μ) := integral_const_mul _ _
    _ ≤ C * (‖f‖ * ‖h‖) := mul_le_mul_of_nonneg_left (integral_norm_mul f h) hC
    _ = (C * ‖h‖) * ‖f‖ := by ring

end IntegralPair

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness

universe uW
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Actual scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected scalar measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

/- A transparent private proposition keeps the dependent family of finite trial instances
   scoped while Lean elaborates the complete public conclusion. -/
private abbrev galerkinWeakCompactnessConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (_hκ : 0 ≤ κ)
    (_hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let H₁ := TensorH1Compl g₀ 0 0
  let Z := Lp H₁ 2 ν
  let s : Icc lo hi := ⟨lo, le_rfl, hlt.le⟩
  let pTime := projIcc lo hi hlt.le
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧
    ∀ (W : ℕ → Type uW) [∀ n, NormedAddCommGroup (W n)]
      [∀ n, InnerProductSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
      (φ : ∀ n, Fin (Module.finrank ℝ (W n)) → M → ℝ)
      (hφ : ∀ n i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ n i))
      (hφc : ∀ n i, HasCompactSupport (φ n i))
      (hJ : ∀ n, Injective (scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)))
      (f₀ : Lp ℝ 2 μ₀) (F : Lp (Lp ℝ 2 μ₀) 2 ν),
      let J := fun n => scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)
      let u₀ := fun n => scalarFiniteL2SourceCoefficient g₀ g hb
        (φ n) (hφ n) (hφc n) (hJ n) s f₀
      let U := fun n => scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb
        (φ n) (hφ n) (hφc n) (hJ n) F s (u₀ n)
      let X := fun n r => J n (U n r)
      let data := ‖f₀‖ ^ 2 + ‖F‖ ^ 2
      ∃ hX : ∀ n, MemLp (X n) 2 ν,
        let Y : ℕ → Z := fun n => (hX n).toLp (X n)
        ∃ (V : Z) (σ : ℕ → ℕ), StrictMono σ ∧
          (∀ ℓ : Z →L[ℝ] ℝ,
            Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ V))) ∧
          ‖V‖ ^ 2 ≤ Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ∧
          Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ≤ A * data ∧
          (∀ B : Z,
            Integrable (fun r => m (pTime r) (V r) (B r)) ν ∧
            Integrable (fun r => e (pTime r) (V r) (B r)) ν ∧
            (∀ n,
              Integrable (fun r => m (pTime r) (X n r) (B r)) ν ∧
              Integrable (fun r => e (pTime r) (X n r) (B r)) ν) ∧
            Tendsto (fun n => ∫ r, m (pTime r) (X (σ n) r) (B r) ∂ν)
              atTop (𝓝 (∫ r, m (pTime r) (V r) (B r) ∂ν)) ∧
            Tendsto (fun n => ∫ r, e (pTime r) (X (σ n) r) (B r) ∂ν)
              atTop (𝓝 (∫ r, e (pTime r) (V r) (B r) ∂ν)))

/-- Actual finite Galerkin trajectories have a common weak Bochner L²(H¹) subsequence,
with the original norm liminf and both moving physical test pairing limits. -/
theorem scalarGalerkinWeakCompactness
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
    galerkinWeakCompactnessConclusion g₀ hg hlt hKD hb hpde κ hκ hR := by
  unfold galerkinWeakCompactnessConclusion
  intro μ₀ ν H₁ Z s pTime m e
  have hc := scalarMetricFamilyForms_continuous g₀ hg hKD hb
  let L := Real.sqrt (C ^ Module.finrank ℝ E) * C
  have hC : 0 ≤ C := zero_le_one.trans (hb lo s.property).1
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hC
  have hm := pair_aestronglyMeasurable m hc.1 pTime continuous_projIcc ν
  have he := pair_aestronglyMeasurable e hc.2 pTime continuous_projIcc ν
  have hmb : ∀ r v w, |m (pTime r) v w| ≤ L * ‖v‖ * ‖w‖ :=
    fun r v w => (scalarMetricFamilyForms_bound g₀ g hb (pTime r) v w).1
  have heb : ∀ r v w, |e (pTime r) v w| ≤ L * ‖v‖ * ‖w‖ :=
    fun r v w => (scalarMetricFamilyForms_bound g₀ g hb (pTime r) v w).2
  obtain ⟨A, hA, hbound⟩ := scalarGalerkinUniformEnergy g₀ hg hlt hKD hb hpde κ hκ hR
  refine ⟨A, hA, ?_⟩
  intro W instN instI instF φ hφ hφc hJ f₀ F J u₀ U X data
  have hn (n : ℕ) := @hbound (W n) (instN n) (instI n) (instF n)
    (φ n) (hφ n) (hφc n) (hJ n) f₀ F
  have hX : ∀ n, MemLp (X n) 2 ν := fun n => (hn n).2.2.2.1
  refine ⟨hX, ?_⟩
  intro Y
  have hdata : 0 ≤ data := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hY (n : ℕ) : ‖Y n‖ ^ 2 ≤ A * data := by
    rw [← lp_square]
    have heq : (∫ r, ‖Y n r‖ ^ 2 ∂ν) = ∫ r, ‖X n r‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [(hX n).coeFn_toLp] with r hr
      rw [hr]
    rw [heq]
    exact (hn n).2.2.2.2.2.1
  obtain ⟨V, σ, hσ, hw, hlo, hhi⟩ := hilbert_weak_liminf Y
    (mul_nonneg (zero_le_one.trans hA) hdata) hY
  refine ⟨V, σ, hσ, hw, hlo, hhi, ?_⟩
  intro B
  have hmi (n : ℕ) := integral_pair_integrable (fun r => m (pTime r)) hm hmb (Y n) B
  have hei (n : ℕ) := integral_pair_integrable (fun r => e (pTime r)) he heb (Y n) B
  have hmae (n : ℕ) : (fun r => m (pTime r) (Y n r) (B r)) =ᵐ[ν]
      (fun r => m (pTime r) (X n r) (B r)) := by
    filter_upwards [(hX n).coeFn_toLp] with r hr
    rw [hr]
  have heae (n : ℕ) : (fun r => e (pTime r) (Y n r) (B r)) =ᵐ[ν]
      (fun r => e (pTime r) (X n r) (B r)) := by
    filter_upwards [(hX n).coeFn_toLp] with r hr
    rw [hr]
  have hmInt (n : ℕ) := integral_congr_ae (hmae n)
  have heInt (n : ℕ) := integral_congr_ae (heae n)
  refine ⟨integral_pair_integrable (fun r => m (pTime r)) hm hmb V B,
    integral_pair_integrable (fun r => e (pTime r)) he heb V B,
    fun n => ⟨(hmi n).congr (hmae n), (hei n).congr (heae n)⟩, ?_, ?_⟩
  · have ht := hw (integrated_bilin_test (fun r => m (pTime r)) hm hmb hL B)
    change Tendsto (fun n => ∫ r, m (pTime r) (Y (σ n) r) (B r) ∂ν) atTop
      (𝓝 (∫ r, m (pTime r) (V r) (B r) ∂ν)) at ht
    simpa only [hmInt] using ht
  · have ht := hw (integrated_bilin_test (fun r => e (pTime r)) he heb hL B)
    change Tendsto (fun n => ∫ r, e (pTime r) (Y (σ n) r) (B r) ∂ν) atTop
      (𝓝 (∫ r, e (pTime r) (V r) (B r) ∂ν)) at ht
    simpa only [heInt] using ht
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
