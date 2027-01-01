/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGalerkinInitialStrongTrace

/-!
# Finite-energy scalar weak evolution under Ricci flow

The native Galerkin limit and physical mass inverse produce one weak evolution.
Its compact-test masses have literal physical integrals, absolute continuity,
and both endpoint laws; the initial spatial L² trace is strong.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Native Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility with the manifold topology. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma compact_physical_pair (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : Icc lo hi) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let b := scalarH1ToL2 g₀
      (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩)
    Integrable (fun x => f x * ψ x) (riemannianVolumeMeasure I M (g t)) ∧
      scalarMetricMassEquiv g₀ g hb t f b =
        ∫ x, f x * ψ x ∂riemannianVolumeMeasure I M (g t) := by
  intro b
  have hb0 : b =ᵐ[riemannianVolumeMeasure I M g₀] ψ := by
    dsimp only [b]
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    filter_upwards [(SmoothCcTensor.memLp_scalar0 g₀
      (SmoothCcTensor.ofScalar g₀ ψ hψ hψc) 2).coeFn_toLp] with x hx
    exact hx.trans (congrFun (SmoothCcTensor.scalar0_ofScalar g₀ ψ hψ hψc) x)
  have hv := volumeMeasure_le g₀ (g t) (lt_of_lt_of_le zero_lt_one (hb t t.property).1)
    (fun x v => ((hb t t.property).2 x (mem_univ x) v).2)
  have hac := Measure.absolutelyContinuous_of_le_smul hv
  have he : (fun x => f x * b x) =ᵐ[riemannianVolumeMeasure I M (g t)]
      fun x => f x * ψ x := by
    filter_upwards [hac.ae_eq hb0] with x hx
    rw [hx]
  have hp := scalarMetricMassEquiv_pair g₀ g hb t f b
  exact ⟨hp.1.congr he, hp.2.1.trans (integral_congr_ae he)⟩

private lemma ae_deriv_of_eqOn {lo hi : ℝ} {P Q d : ℝ → ℝ}
    (he : EqOn P Q (Icc lo hi))
    (hd : ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt Q (d r) r) :
    ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt P (d r) r := by
  rw [← restrict_Ioo_eq_restrict_Icc] at hd ⊢
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with r hr hri
  apply hr.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hri.1 hri.2] with x hx
  exact he ⟨hx.1.le,hx.2.le⟩

private abbrev weakEvolutionConclusion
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
  let H₁ := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let s : K := ⟨lo,le_rfl,hlt.le⟩
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧ ∀ (f₀ : L) (F : Lp L 2 ν),
    ∃ (V : Lp H₁ 2 ν) (u : K → L),
      ‖V‖^2 ≤ A*(‖f₀‖^2+‖F‖^2) ∧
      (∀ b : L, Continuous (fun t => ⟪u t,b⟫_ℝ)) ∧
      u s = f₀ ∧
      (fun r => u (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V r)) ∧
      AEStronglyMeasurable (fun r => u (pt r)) ν ∧
      Tendsto u (𝓝 s) (𝓝 f₀) ∧
      Tendsto (fun r => u (pt r)) (𝓝[K] lo) (𝓝 f₀) ∧
      let Hsrc := fun r => ∫ x, (F r x)^2 ∂μ r
      let M₀ := ∫ x, (f₀ x)^2 ∂riemannianVolumeMeasure I M (g lo)
      let barrier := fun t => Real.exp ((κ+1)*(t-lo))*M₀ +
        ∫ r in lo..t, Real.exp ((κ+1)*(t-r))*Hsrc r
      Integrable Hsrc ν ∧ (∀ r, 0 ≤ Hsrc r) ∧
      ContinuousOn barrier K ∧ barrier lo = M₀ ∧
      (∀ t : K, Integrable (fun x => (u t x)^2) (riemannianVolumeMeasure I M (g t)) ∧
        0 ≤ (∫ x, (u t x)^2 ∂riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, (u t x)^2 ∂riemannianVolumeMeasure I M (g t)) ≤ barrier t) ∧
      ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let P := fun r => ∫ x, u (pt r) x * ψ x ∂μ r
        let Elim := fun r => ∫ x, (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
          (gradFun (g (pt r)) ψ x) ∂μ r
        let Rlim := fun r => ∫ x, metricScalarAt (g (pt r)) x *
          scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Load := fun r => ∫ x, F r x * ψ x ∂μ r
        let rhs := fun r => Load r-Elim r-Rlim r
        let I₀ := ∫ x, f₀ x*ψ x ∂riemannianVolumeMeasure I M (g lo)
        (∀ r : ℝ,
          Integrable (fun x => u (pt r) x*ψ x) (μ r) ∧
          Integrable (fun x => (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
            (gradFun (g (pt r)) ψ x)) (μ r) ∧
          Integrable (fun x => metricScalarAt (g (pt r)) x *
            scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
          Integrable (fun x => F r x*ψ x) (μ r) ∧
          e (pt r) (V r) b = Elim r) ∧
        Integrable (fun x => f₀ x*ψ x) (riemannianVolumeMeasure I M (g lo)) ∧
        (fun r => m (pt r) (V r) b) =ᵐ[ν] P ∧
        Integrable P ν ∧ Integrable Elim ν ∧ Integrable Rlim ν ∧
        Integrable Load ν ∧ Integrable rhs ν ∧
        AbsolutelyContinuousOnInterval P lo hi ∧ ContinuousOn P K ∧ P lo = I₀ ∧
        (∀ r ∈ K, P r = I₀ + ∫ t in lo..r, rhs t) ∧
        (∀ᵐ r ∂ν, HasDerivAt P (rhs r) r) ∧
        (∀ a ∈ K, ∀ b ∈ K, P b-P a = ∫ r in a..b, rhs r) ∧
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
          Integrable (fun r => deriv η r*P r+η r*rhs r) ν ∧
          (∫ r, deriv η r*P r+η r*rhs r ∂ν) = η hi*P hi-η lo*I₀


/-- A smooth Ricci family with uniform metric comparison and a scalar lower bound
produces a finite-energy forced scalar weak evolution, with strong original L²
trace and the literal physical compact-test identity at both time endpoints. -/
theorem scalarWeakEvolution
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
    weakEvolutionConclusion g₀ hg hlt hKD hb hpde κ hκ hR := by
  classical
  unfold weakEvolutionConclusion
  intro μ₀ L H₁ K ν pt s μ T m e
  obtain ⟨A,hA,v,hv,hc,_hd,_hdL,_happ,φ,hφ,hφc,hJ,
    _hJeq,_hJr,_hφsup,_hwsup,_had,_hcoh,hall⟩ :=
    scalarGalerkinMassDual g₀ hg hlt hKD hb hpde κ hκ hR
  refine ⟨A,hA,?_⟩
  intro f₀ F
  obtain ⟨_hX,V,σ,hσ,_hweak,hlo,hhi,hpairs,ell,hn,hcontinuous,heval,htests⟩ := hall f₀ F
  have hell (t) : ‖ell t‖ ≤ Real.sqrt (A * (‖f₀‖^2+‖F‖^2)) :=
    Real.le_sqrt_of_sq_le (hn t)
  have hs := scalarGalerkinInitialStrongTrace g₀ hg hlt hKD hb hpde κ hκ hR
    (fun n => scalarH1CountableSpan g₀ v hv hc n) φ hφ hφc hJ f₀ F
  have ht := hs.2.2.2.2.2 V σ hσ (fun B => (hpairs B).2.2.2.1) ell
    (Real.sqrt (A * (‖f₀‖^2+‖F‖^2))) (Real.sqrt_nonneg _) hell hcontinuous
    (fun b => (heval b).2.2.1) (fun b => (heval b).2.2.2.2)
  let u : K → L := fun t => (scalarMetricMassEquiv g₀ g hb t).symm (ell t)
  have hum : AEStronglyMeasurable (fun r => u (pt r)) ν :=
    ((scalarH1ToL2 g₀).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable V)).congr ht.1.symm
  refine ⟨V,u,hlo.trans hhi,ht.2.1,ht.2.2.1,ht.1,hum,
    ht.2.2.2.2.1,ht.2.2.2.2.2,?_⟩
  intro Hsrc M₀ barrier
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,ht.2.2.2.1,?_⟩
  intro ψ hψ hψc b P Elim Rlim Load rhs I₀
  obtain ⟨hsp,hinit,hM,hE,hRint,hL,_hw,hrhs,hac,hct,heq,hzero,
    hder,hinc,_hlo',_hwithin,_hunique,htrace,hbal⟩ := htests ψ hψ hψc
  let mhat := fun r => I₀ + ∫ t in lo..r, rhs t
  have hpair (t : K) :
      Integrable (fun x => u t x * ψ x) (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, u t x * ψ x ∂riemannianVolumeMeasure I M (g t)) =
        ell t (scalarH1ToL2 g₀ b) := by
    have hp := compact_physical_pair g₀ g hb t (u t) ψ hψ hψc
    refine ⟨hp.1,?_⟩
    rw [← hp.2]
    exact congrArg (fun z => z (scalarH1ToL2 g₀ b))
      ((scalarMetricMassEquiv g₀ g hb t).apply_symm_apply (ell t))
  have hPeq : EqOn P mhat K := by
    intro r hr
    change (∫ x, u (pt r) x * ψ x ∂μ r) = _
    rw [(hpair (pt r)).2,htrace]
    simp only [pt,projIcc_of_mem hlt.le hr]
    rfl
  have hPeqae : P =ᵐ[ν] mhat := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hPeq hr
  have hMP : (fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r) =ᵐ[ν] P :=
    heq.trans hPeqae.symm
  have hmP : (fun r => m (pt r) (V r) b) =ᵐ[ν] P := by
    filter_upwards [hMP] with r hr
    exact (hsp r).2.2.2.2.1.trans hr
  have hP : Integrable P ν := hM.congr hMP
  have hPac : AbsolutelyContinuousOnInterval P lo hi :=
    hac.congr (by simpa only [uIcc_of_le hlt.le] using hPeq.symm)
  have hPc : ContinuousOn P K := hct.congr (fun r hr => hPeq hr)
  have hP0 : P lo = I₀ := (hPeq ⟨le_rfl,hlt.le⟩).trans hzero
  refine ⟨fun r => ⟨(hpair (pt r)).1,(hsp r).2.1,(hsp r).2.2.1,
    (hsp r).2.2.2.1,(hsp r).2.2.2.2.2⟩,
    hinit,hmP,hP,hE,hRint,hL,hrhs,hPac,hPc,hP0,hPeq,
    ae_deriv_of_eqOn hPeq hder,?_,?_⟩
  · intro a ha b' hb'
    rw [hPeq hb',hPeq ha]
    exact hinc a ha b' hb'
  · intro η hη
    have hh := hbal η hη
    have he : (fun r => deriv η r *
        (∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r) + η r * rhs r) =ᵐ[ν]
        (fun r => deriv η r * P r + η r * rhs r) := by
      filter_upwards [hMP] with r hr
      rw [hr]
    refine ⟨hh.1.congr he,?_⟩
    rw [← integral_congr_ae he,hh.2,hPeq ⟨hlt.le,le_rfl⟩]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
