/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual

/-!
# Physical time Sobolev tests for the scalar weak evolution

One produced weak trajectory supports all compact spatial cutoffs and genuine
native time-H¹ tests. The scalar physical pairing has an actual time-H¹ producer.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma shift_preserving (lo hi : ℝ) :
    MeasurePreserving (fun s : ℝ => lo+s) (timeMeasure (hi - lo))
      (volume.restrict (Icc lo hi)) := by
  have h := (measurePreserving_add_right volume lo).restrict_image_emb
    (Homeomorph.addRight lo).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (hi - lo))
  simpa only [timeMeasure,image_add_const_Icc,zero_add,sub_add_cancel,add_comm lo] using h


private lemma time_scalar_ac {T : ℝ} (hT : 0 ≤ T) (z : timeH1 ℝ T) :
    AbsolutelyContinuousOnInterval z.toFun 0 T := by
  have hi : IntervalIntegrable (fun r => z.deriv r) volume 0 T := by
    rw [intervalIntegrable_iff',uIcc_of_le hT]
    exact (Lp.memLp z.deriv).integrable (by norm_num)
  change AbsolutelyContinuousOnInterval (fun t => z.initial + ∫ r in (0 : ℝ)..t,z.deriv r) 0 T
  exact (LipschitzWith.const z.initial).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp))

private lemma scalar_pair_regular {T : ℝ} (hT : 0 ≤ T) (z : timeH1 ℝ T)
    (P R : ℝ → ℝ) (he : ∀ t ∈ Icc (0 : ℝ) T, z.toFun t = P t)
    (hd : z.deriv =ᵐ[timeMeasure T] R) :
    MemLp P 2 (timeMeasure T) ∧ MemLp R 2 (timeMeasure T) ∧
    AbsolutelyContinuousOnInterval P 0 T ∧
    (∀ a ∈ Icc (0 : ℝ) T,∀ b ∈ Icc (0 : ℝ) T,P b-P a = ∫ s in a..b,R s) := by
  have he' : z.toFun =ᵐ[timeMeasure T] P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact he t ht
  refine ⟨(memLp_congr_ae he').mp (memLp_of_continuousOn z.continuousOn_toFun),
    (memLp_congr_ae hd).mp (Lp.memLp z.deriv),?_,?_⟩
  · apply (time_scalar_ac hT z).congr
    intro t ht
    exact he t (by simpa only [uIcc_of_le hT] using ht)
  · intro a ha b hb
    rw [← he a ha,← he b hb,z.toFun_sub_toFun ha hb]
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) le_rfl) hd

private lemma time_bilinear_integrable {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {lo hi : ℝ} (hlt : lo ≤ hi) (B : Icc lo hi → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hc : ∀ y z, Continuous (fun t => B t y z)) {N : ℝ} (hb : ∀ t, ‖B t‖ ≤ N)
    {f : ℝ → Y} (hf : MemLp f 2 (timeMeasure (hi - lo)))
    {v : ℝ → Z} (hv : MemLp v 2 (timeMeasure (hi - lo))) :
    Integrable (fun s => B (projIcc lo hi hlt (lo+s)) (f s) (v s)) (timeMeasure (hi - lo)) := by
  apply integrable_bilinear_of_apply_aestronglyMeasurable
    (fun s => B (projIcc lo hi hlt (lo+s))) _ (ae_of_all _ (fun s => hb _)) hf hv
  intro y z
  exact ((hc y z).comp
    (continuous_projIcc.comp (continuous_const.add continuous_id))).aestronglyMeasurable

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility with the manifold topology. -/
private local instance : BorelSpace M := ⟨rfl⟩
variable (g₀ : SmoothRiemannianMetric I M)
variable (g : ℝ → SmoothRiemannianMetric I M) {lo hi C : ℝ}
variable (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
local notation "K" => Icc lo hi
local notation "L" => Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
local notation "X" => TensorH1Compl g₀ 0 0

omit [I.Boundaryless] in
private lemma volume_ac (t : K) :
    riemannianVolumeMeasure I M (g t) ≪ riemannianVolumeMeasure I M g₀ := by
  rw [riemannianVolumeMeasure_eq_withDensity g₀ (g t)]
  exact withDensity_absolutelyContinuous _ _


private lemma energy_bound (t : K) :
    ‖scalarMetricFamilyEnergy g₀ g hb t‖ ≤ |Real.sqrt (C ^ Module.finrank ℝ E) * C| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  intro b
  exact ((scalarMetricFamilyForms_bound g₀ g hb t a b).2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      (norm_nonneg _))


private lemma cutoff_pair (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B)
    (t : K) (f : L) (b : X) :
    let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
    Integrable (fun x => f x * χ x*scalarH1ToL2 g₀ b x)
      (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricMassEquiv g₀ g hb t f (scalarH1ToL2 g₀ (Lχ b)) =
      ∫ x, f x * χ x*scalarH1ToL2 g₀ b x ∂riemannianVolumeMeasure I M (g t) := by
  dsimp only
  obtain ⟨hm,he⟩ := scalarH1Mul_scalar g₀ χ hχ A B hA hB ha hgrad b
  have hpair := scalarMetricMassEquiv_pair g₀ g hb t f
    (scalarH1ToL2 g₀ (scalarH1Mul g₀ χ hχ A B hA hB ha hgrad b))
  have he' : (fun x => f x*scalarH1ToL2 g₀
      (scalarH1Mul g₀ χ hχ A B hA hB ha hgrad b) x) =ᵐ[riemannianVolumeMeasure I M (g t)]
      (fun x => f x * χ x*scalarH1ToL2 g₀ b x) := by
    rw [he]
    filter_upwards [(volume_ac g₀ g t).ae_eq hm.coeFn_toLp] with x hx
    rw [hx]
    ring
  exact ⟨hpair.1.congr he',hpair.2.1.trans (integral_congr_ae he')⟩


omit [I.Boundaryless] in
private lemma mass_apply_continuous {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (f b : L) :
    Continuous (fun t : K => scalarMetricMassEquiv g₀ g hb t f b) := by
  have hc : Continuous (fun t : K => scalarMetricMassEquiv g₀ g hb t f) :=
    Continuous.comp (g := fun p : K × L => scalarMetricMassEquiv g₀ g hb p.1 p.2)
      (f := fun t : K => (t,f)) (scalarMetricMassEquiv_continuous g₀ g hb hg hKD).1
      (continuous_id.prodMk continuous_const)
  exact (ContinuousLinearMap.apply ℝ ℝ b).continuous.comp hc

private lemma energy_apply_continuous {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (a b : X) :
    Continuous (fun t : K => scalarMetricFamilyEnergy g₀ g hb t a b) := by
  exact Continuous.comp
    (g := fun p : K × (X × X) => scalarMetricFamilyEnergy g₀ g hb p.1 p.2.1 p.2.2)
    (f := fun t : K => (t,(a,b))) (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2
    (continuous_id.prodMk continuous_const)

end Geometry


section Headline
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- Native Borel compatibility. -/
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev timeTestingConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (_hκ : 0 ≤ κ)
    (_hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let s₀ : K := ⟨lo,le_rfl,hlt.le⟩
  let τ := hi-lo
  let μ := fun s => riemannianVolumeMeasure I M (g (pt (lo+s)))
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧ ∀ (f₀ : L) (F : Lp L 2 ν),
    ∃ (V : Lp X 2 ν) (u : K → L),
      ‖V‖^2 ≤ A*(‖f₀‖^2+‖F‖^2) ∧
      (∀ b : L, Continuous (fun t => ⟪u t,b⟫_ℝ)) ∧
      u s₀ = f₀ ∧ Tendsto u (𝓝 s₀) (𝓝 f₀) ∧
      (fun r => u (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V r)) ∧
      ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ), HasCompactSupport χ →
      ∃ Aχ Bχ : ℝ, ∃ hAχ : 0 ≤ Aχ, ∃ hBχ : 0 ≤ Bχ,
        ∃ ha : ∀ x, |χ x| ≤ Aχ,
        ∃ hgχ : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ Bχ,
        let Lχ := scalarH1Mul g₀ χ hχ Aχ Bχ hAχ hBχ ha hgχ
        ∀ ζ : timeH1 X τ,
          let Pair := fun s => ∫ x,u (pt (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x ∂μ s
          let Kin := fun s => ∫ x,u (pt (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.deriv s) x ∂μ s
          let Load := fun s => ∫ x,F (lo+s) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x ∂μ s
          let Energy := fun s => e (pt (lo+s)) (V (lo+s)) (Lχ (ζ.toFun s))
          let Curv := fun s => ∫ x,metricScalarAt (g (pt (lo+s))) x*
            scalarH1ToL2 g₀ (V (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x ∂μ s
          let rhs := fun s => Kin s+Load s-Energy s-Curv s
          (∀ s : ℝ,
            Integrable (fun x => u (pt (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x) (μ s) ∧
            Integrable (fun x => u (pt (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.deriv s) x) (μ s) ∧
            Integrable (fun x => F (lo+s) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x) (μ s) ∧
            Integrable (fun x => metricScalarAt (g (pt (lo+s))) x*
              scalarH1ToL2 g₀ (V (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x) (μ s)) ∧
          MemLp Pair 2 (timeMeasure τ) ∧ MemLp rhs 2 (timeMeasure τ) ∧
          Integrable Kin (timeMeasure τ) ∧ Integrable Load (timeMeasure τ) ∧
          Integrable Energy (timeMeasure τ) ∧ Integrable Curv (timeMeasure τ) ∧
          ∃ Z : timeH1 ℝ τ,
            (∀ s ∈ Icc (0 : ℝ) τ, Z.toFun s = Pair s) ∧
            Z.deriv =ᵐ[timeMeasure τ] rhs ∧
            AbsolutelyContinuousOnInterval Pair 0 τ ∧
            (∀ a ∈ Icc (0 : ℝ) τ, ∀ b ∈ Icc (0 : ℝ) τ,
              Pair b-Pair a = ∫ s in a..b,rhs s) ∧
            Pair 0 = ∫ x,f₀ x*χ x*scalarH1ToL2 g₀ (ζ.toFun 0) x
              ∂riemannianVolumeMeasure I M (g lo) ∧
            (∫ s,rhs s ∂timeMeasure τ) = Pair τ-
              ∫ x,f₀ x*χ x*scalarH1ToL2 g₀ (ζ.toFun 0) x
                ∂riemannianVolumeMeasure I M (g lo)

/-- One scalar weak evolution supports all compact spatial cutoffs and all genuine native
time-H¹ tests, with actual physical integrability and both endpoint terms. -/
theorem scalarWeakEvolutionTimeTesting
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
    timeTestingConclusion g₀ hg hlt hKD hb hpde κ hκ hR := by
  dsimp only [timeTestingConclusion]
  let X := TensorH1Compl g₀ 0 0
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let K := Icc lo hi
  let pt := projIcc lo hi hlt.le
  let τ := hi-lo
  have hτ : 0 ≤ τ := sub_nonneg.mpr hlt.le
  obtain ⟨A,hA,hall⟩ := scalarWeakEvolution g₀ hg hlt hKD hb hpde κ hκ hR
  refine ⟨A,hA,?_⟩
  intro f₀ F
  obtain ⟨V,u,hV,hu,h0,hae,hm,hs,hs',hH,hHn,hBar,hBar0,hMass,ht⟩ := hall f₀ F
  refine ⟨V,u,hV,hu,h0,hs,hae,?_⟩
  intro χ hχ hχc
  obtain ⟨Aχ,Bχ,hAχ,hBχ,ha,hgrad,N,hN,hdual⟩ :=
    scalarWeakEvolutionLocalDual g₀ hg hlt hKD hb χ hχ hχc
  let Lχ := scalarH1Mul g₀ χ hχ Aχ Bχ hAχ hBχ ha hgrad
  obtain ⟨p,q,hpp,hpn,hpc,hqp,hqn,hpm,hqm,hpmb,hqmb,w,hw,hdw,hpac,hqi,hftc⟩ :=
      hdual F V u hu hae (by
    intro ψ hψ hψc b P Q η hη hηc hηs
    obtain ⟨hsp,hinit,hmp,hP,hE,hSc,hL,hr,hac,hpc,hzero,hprim,hd,hinc,htest⟩ := ht ψ hψ hψc
    have hlo : η lo = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hηs h).1.false)
    have hhi : η hi = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hηs h).2.false)
    have he : Q = (fun r => (∫ x,F r x*ψ x
        ∂riemannianVolumeMeasure I M (g (pt r))) -
        (∫ x,(g (pt r)).inner x
          (scalarGlobalGradient (g (pt r))
            (scalarH1MetricEquiv g₀ (g (pt r)) (hb _ (pt r).property) (V r)) x)
          (gradFun (g (pt r)) ψ x) ∂riemannianVolumeMeasure I M (g (pt r))) -
        ∫ x,metricScalarAt (g (pt r)) x*scalarH1ToL2 g₀ (V r) x*ψ x
          ∂riemannianVolumeMeasure I M (g (pt r))) := by
      funext r
      dsimp only [Q,b]
      rw [(hsp r).2.2.2.2]
    rw [he]
    simpa only [hlo,hhi,zero_mul,sub_zero] using htest η (hη.of_le (by norm_num)))
  refine ⟨Aχ,Bχ,hAχ,hBχ,ha,hgrad,?_⟩
  intro ζ
  let μ := fun s => riemannianVolumeMeasure I M (g (pt (lo+s)))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let Pair := fun s => ∫ x,u (pt (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x ∂μ s
  let Kin := fun s => ∫ x,u (pt (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.deriv s) x ∂μ s
  let Load := fun s => ∫ x,F (lo+s) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x ∂μ s
  let Energy := fun s => e (pt (lo+s)) (V (lo+s)) (Lχ (ζ.toFun s))
  let Curv := fun s => ∫ x,metricScalarAt (g (pt (lo+s))) x*
    scalarH1ToL2 g₀ (V (lo+s)) x*χ x*scalarH1ToL2 g₀ (ζ.toFun s) x ∂μ s
  let rhs := fun s => Kin s+Load s-Energy s-Curv s
  obtain ⟨Z,hZi,hZ,hZd⟩ := exists_timeH1_clm_apply w ζ
  have hZe (s) (hs : s ∈ Icc (0 : ℝ) τ) : Z.toFun s = Pair s := by
    rw [hZ s hs,hw s hs]
    exact (hpp _ _).2
  have hZrhs : Z.deriv =ᵐ[timeMeasure τ] rhs := by
    filter_upwards [hZd,hdw,ae_restrict_mem measurableSet_Icc] with s hz hd hsi
    rw [hz,hd,hw s hsi,(hqp (lo+s) (ζ.toFun s)).2.2.2.2,
      (hpp (pt (lo+s)) (ζ.deriv s)).2]
    change Load s-Energy s-Curv s+Kin s = rhs s
    dsimp only [rhs]
    ring
  have hreg := scalar_pair_regular hτ Z Pair rhs hZe hZrhs
  have hζ : MemLp ζ.toFun 2 (timeMeasure τ) := memLp_of_continuousOn ζ.continuousOn_toFun
  have hshift := shift_preserving lo hi
  have hFshift : MemLp (fun s => F (lo+s)) 2 (timeMeasure τ) :=
    (Lp.memLp F).comp_measurePreserving hshift
  have hVshift : MemLp (fun s => V (lo+s)) 2 (timeMeasure τ) :=
    (Lp.memLp V).comp_measurePreserving hshift
  have hLζ : MemLp (fun s => Lχ (ζ.toFun s)) 2 (timeMeasure τ) := Lχ.comp_memLp' hζ
  have hjLζ : MemLp (fun s => scalarH1ToL2 g₀ (Lχ (ζ.toFun s))) 2 (timeMeasure τ) :=
    (scalarH1ToL2 g₀).comp_memLp' hLζ
  have hLoad : Integrable Load (timeMeasure τ) := by
    have hh := time_bilinear_integrable hlt.le
      (fun t : K => (scalarMetricMassEquiv g₀ g hb t).toContinuousLinearMap)
      (mass_apply_continuous g₀ g hb hg hKD)
      (fun t => (scalarMetricMassEquiv_bounds g₀ g hb t).1) hFshift hjLζ
    apply hh.congr
    exact ae_of_all _ (fun s =>
      (cutoff_pair g₀ g hb χ hχ Aχ Bχ hAχ hBχ ha hgrad (pt (lo+s)) (F (lo+s)) (ζ.toFun s)).2)
  have hEnergy : Integrable Energy (timeMeasure τ) :=
    time_bilinear_integrable hlt.le (scalarMetricFamilyEnergy g₀ g hb)
      (energy_apply_continuous g₀ g hb hg hKD) (energy_bound g₀ g hb) hVshift hLζ
  have hPshift : MemLp (fun s => p (pt (lo+s))) 2 (timeMeasure τ) :=
    hpm.comp_measurePreserving hshift
  have hQshift : MemLp (fun s => q (lo+s)) 2 (timeMeasure τ) :=
    hqm.comp_measurePreserving hshift
  have hKin : Integrable Kin (timeMeasure τ) := by
    have hh := integrable_bilinear_of_apply_aestronglyMeasurable
      (fun _ : ℝ => ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
      (fun _ _ => aestronglyMeasurable_const) (ae_of_all _ (fun _ => le_rfl))
      hPshift (Lp.memLp ζ.deriv)
    apply hh.congr
    exact ae_of_all _ (fun s => (hpp _ _).2)
  have hQζ : Integrable (fun s => q (lo+s) (ζ.toFun s)) (timeMeasure τ) :=
    integrable_bilinear_of_apply_aestronglyMeasurable
      (fun _ : ℝ => ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
      (fun _ _ => aestronglyMeasurable_const) (ae_of_all _ (fun _ => le_rfl)) hQshift hζ
  have hCurv : Integrable Curv (timeMeasure τ) := by
    apply ((hLoad.sub hEnergy).sub hQζ).congr
    apply ae_of_all
    intro s
    dsimp only [Pi.sub_apply]
    rw [(hqp (lo+s) (ζ.toFun s)).2.2.2.2]
    change Load s-Energy s-(Load s-Energy s-Curv s) = Curv s
    ring
  have hPair0 : Pair 0 = ∫ x,f₀ x*χ x*scalarH1ToL2 g₀ (ζ.toFun 0) x
      ∂riemannianVolumeMeasure I M (g lo) := by
    dsimp only [Pair,μ,pt]
    simp only [add_zero,projIcc_of_mem hlt.le (show lo ∈ Icc lo hi from ⟨le_rfl,hlt.le⟩),h0]
  refine ⟨?_,hreg.1,hreg.2.1,hKin,hLoad,hEnergy,hCurv,Z,hZe,hZrhs,hreg.2.2.1,
    hreg.2.2.2,hPair0,?_⟩
  · intro s
    exact ⟨(hpp _ _).1,(hpp _ _).1,(hqp (lo+s) (ζ.toFun s)).1,
      (hqp (lo+s) (ζ.toFun s)).2.1⟩
  · have he := hreg.2.2.2 0 ⟨le_rfl,hτ⟩ τ ⟨hτ,le_rfl⟩
    rw [hPair0,intervalIntegral.integral_of_le hτ,setIntegral_congr_set Ioc_ae_eq_Icc] at he
    exact he.symm

end Headline
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
