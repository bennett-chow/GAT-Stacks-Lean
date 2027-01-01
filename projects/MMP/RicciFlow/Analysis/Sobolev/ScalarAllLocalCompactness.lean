/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarLocalCompactWeakLimit
import RicciFlow.Analysis.Sobolev.ScalarMetricCompactTest
import RicciFlow.Analysis.Sobolev.ScalarGalerkinWeakCompactness
import RicciFlow.Analysis.Sobolev.ScalarH1CompactCutoff
import DifferentialGeometry.Analysis.Integration.Lp.Steklov

/-!
# One scalar weak subsequence for every compact cutoff

Weak limits of the source and native H¹ field identify all local strong cluster limits.
Thus the same selected sequence converges after every compact smooth cutoff, with both
physical volume error limits and the original compact-test weak equation.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma strong_of_weak_and_subseq
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : X →L[ℝ] Y) (v : ℕ → X) (a : X)
    (hw : ∀ ℓ : X →L[ℝ] ℝ, Tendsto (fun n => ℓ (v n)) atTop (𝓝 (ℓ a)))
    (hc : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ (ms : ℕ → ℕ) (b : Y), StrictMono ms ∧
        Tendsto (fun n => K (v (ns (ms n)))) atTop (𝓝 b)) :
    Tendsto (fun n => K (v n)) atTop (𝓝 (K a)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,b,hms,hb⟩ := hc ns hns
  have he : b = K a := by
    apply ext_inner_left ℝ
    intro w
    have hs := ((innerSL ℝ w).continuous.tendsto b).comp hb
    have hh := ((hw ((innerSL ℝ w).comp K)).comp hns).comp hms.tendsto_atTop
    exact tendsto_nhds_unique hs hh
  exact ⟨ms,he ▸ hb⟩

private lemma time_lp_norm_sq {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] {ν : Measure ℝ} (f : Lp L 2 ν) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_self_eq_norm_sq _)

private lemma physical_error_limits {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) (μ : ℝ → Measure α) (ν : Measure ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hμ : ∀ r, μ r ≤ ENNReal.ofReal c • μ₀)
    (J : ℝ → Lp ℝ 2 μ₀ →L[ℝ] Lp ℝ 2 μ₀ →L[ℝ] ℝ)
    (hJ : ∀ f h, AEStronglyMeasurable (fun r => J r f h) ν)
    (hJn : ∀ r, ‖J r‖ ≤ c)
    (hJp : ∀ r f h, J r f h = ∫ x, f x * h x ∂μ r)
    (z : ℕ → Lp (Lp ℝ 2 μ₀) 2 ν) (b : Lp (Lp ℝ 2 μ₀) 2 ν)
    (hb : Tendsto z atTop (𝓝 b)) (raw : ℕ → ℝ → α → ℝ)
    (hm : ∀ n r, MemLp (raw n r) 2 μ₀)
    (hr : ∀ n, ∀ᵐ r ∂ν, (z n r : α → ℝ) =ᵐ[μ₀] raw n r) :
    let err := fun n r x => raw n r x - b r x
    let E₀ := fun n r => ∫ x, (err n r x)^2 ∂μ₀
    let E := fun n r => ∫ x, (err n r x)^2 ∂μ r
    (∀ n, (∀ r, MemLp (err n r) 2 μ₀ ∧ MemLp (err n r) 2 (μ r) ∧
      Integrable (fun x => (err n r x)^2) μ₀ ∧
      Integrable (fun x => (err n r x)^2) (μ r) ∧ 0 ≤ E₀ n r ∧ 0 ≤ E n r) ∧
      Integrable (E₀ n) ν ∧ Integrable (E n) ν ∧ ‖z n - b‖^2 = ∫ r, E₀ n r ∂ν) ∧
      Tendsto (fun n => ∫ r, E₀ n r ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ r, E n r ∂ν) atTop (𝓝 0) := by
  dsimp only
  let err := fun n r x => raw n r x - b r x
  let E₀ := fun n r => ∫ x, (err n r x)^2 ∂μ₀
  let E := fun n r => ∫ x, (err n r x)^2 ∂μ r
  have hm₀ (n r) : MemLp (err n r) 2 μ₀ := (hm n r).sub (Lp.memLp (b r))
  have hmm (n r) : MemLp (err n r) 2 (μ r) :=
    (hm₀ n r).of_measure_le_smul ENNReal.ofReal_ne_top (hμ r)
  have he (n : ℕ) : ∀ᵐ r ∂ν, ((z n - b) r : α → ℝ) =ᵐ[μ₀] err n r := by
    filter_upwards [hr n, Lp.coeFn_sub (z n) b] with r hr hs
    rw [hs, Pi.sub_apply]
    filter_upwards [Lp.coeFn_sub (z n r) (b r), hr] with x hx hy
    simp only [hx, Pi.sub_apply, hy, err]
  have he₀ (n : ℕ) : (fun r => ‖(z n - b) r‖ ^ 2) =ᵐ[ν] E₀ n := by
    filter_upwards [he n] with r hr
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hr.mono fun x hx => by simp only [Real.inner_apply, hx, pow_two])
  have hem (n : ℕ) : (fun r => J r ((z n - b) r) ((z n - b) r)) =ᵐ[ν] E n := by
    filter_upwards [he n] with r hr
    rw [hJp]
    have ha := Measure.absolutelyContinuous_of_le_smul (hμ r)
    apply integral_congr_ae
    filter_upwards [ha hr] with x hx
    simp only [hx, pow_two]
  have hi₀ (n : ℕ) : Integrable (E₀ n) ν :=
    ((Lp.memLp (z n - b)).integrable_norm_pow (by norm_num)).congr (he₀ n)
  have him (n : ℕ) : Integrable (E n) ν :=
    (integrable_bilinear_of_apply_aestronglyMeasurable J hJ (ae_of_all _ hJn)
      (Lp.memLp (z n - b)) (Lp.memLp (z n - b))).congr (hem n)
  have hn (n : ℕ) : ‖z n - b‖^2 = ∫ r, E₀ n r ∂ν := by
    rw [time_lp_norm_sq]
    exact integral_congr_ae (he₀ n)
  have hbound (n r) : E n r ≤ c * E₀ n r := by
    have hh := integral_mono_measure (hμ r) (ae_of_all _ fun x => sq_nonneg (err n r x))
      ((hm₀ n r).integrable_sq.smul_measure ENNReal.ofReal_ne_top)
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul] using hh
  have hlim : Tendsto (fun n => ∫ r, E₀ n r ∂ν) atTop (𝓝 0) := by
    simp_rw [← hn]
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (hb.sub_const b).norm.pow 2
  refine ⟨fun n => ⟨fun r => ⟨hm₀ n r, hmm n r, (hm₀ n r).integrable_sq,
    (hmm n r).integrable_sq, integral_nonneg (fun _ => sq_nonneg _),
    integral_nonneg (fun _ => sq_nonneg _)⟩, hi₀ n, him n, hn n⟩, hlim, ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (g := fun n => c * ∫ r, E₀ n r ∂ν)
  · intro n
    rw [← integral_const_mul]
    exact integral_mono (him n) ((hi₀ n).const_mul c) (hbound n)
  · simpa only [mul_zero] using tendsto_const_nhds.mul hlim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev allLocalCompactnessConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
    ∀ (F : ℕ → Lp L 2 ν) (V : ℕ → Lp X 2 ν) (u : ℕ → K → L),
      (∀ n, ∀ b : L, Continuous (fun t => ⟪u n t, b⟫_ℝ)) →
      (∀ n, (fun r => u n (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V n r))) →
      (∀ n, ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u n (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F n r x * ψ x ∂μ r) - e (pt r) (V n r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) = 0) →
      ∀ R : ℝ, 0 ≤ R → (∀ n, ‖F n‖^2 + ‖V n‖^2 ≤ R^2) →
      ∃ (σ : ℕ → ℕ) (Flim : Lp L 2 ν) (Vlim : Lp X 2 ν),
        StrictMono σ ∧ ‖Flim‖ ≤ R ∧ ‖Vlim‖ ≤ R ∧
        (∀ ℓ : Lp L 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (F (σ n))) atTop (𝓝 (ℓ Flim))) ∧
        (∀ ℓ : Lp X 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (V (σ n))) atTop (𝓝 (ℓ Vlim))) ∧
        (∀ (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (_hρc : HasCompactSupport ρ),
          ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
          ∃ ha : ∀ x, |ρ x| ≤ A,
          ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x)) ≤ B,
          let Lρ := scalarH1Mul g₀ ρ hρ A B hA hB ha hgrad
          let Kρ : X →L[ℝ] L := (scalarH1ToL2 g₀).comp Lρ
          IsCompactOperator Kρ ∧
          let b := Kρ.compLp Vlim
          ‖b‖ ≤ ‖Kρ‖ * R ∧
          (∀ᵐ r ∂ν, (fun x => b r x) =ᵐ[μ₀]
            (fun x => ρ x * scalarH1ToL2 g₀ (Vlim r) x)) ∧
          (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, x ∉ tsupport ρ → b r x = 0) ∧
          Tendsto (fun n => Kρ.compLp (V (σ n))) atTop (𝓝 b) ∧
          (let err := fun n r x => ρ x * u (σ n) (pt r) x - b r x
           let Err₀ := fun n r => ∫ x, (err n r x)^2 ∂μ₀
           let Err := fun n r => ∫ x, (err n r x)^2 ∂μ r
           (∀ n,
             (∀ r : ℝ,
               MemLp (err n r) 2 μ₀ ∧ MemLp (err n r) 2 (μ r) ∧
               Integrable (fun x => (err n r x)^2) μ₀ ∧
               Integrable (fun x => (err n r x)^2) (μ r) ∧
               0 ≤ Err₀ n r ∧ 0 ≤ Err n r) ∧
             Integrable (Err₀ n) ν ∧ Integrable (Err n) ν ∧
             ‖Kρ.compLp (V (σ n)) - b‖^2 = ∫ r, Err₀ n r ∂ν) ∧
           Tendsto (fun n => ∫ r, Err₀ n r ∂ν) atTop (𝓝 0) ∧
           Tendsto (fun n => ∫ r, Err n r ∂ν) atTop (𝓝 0)) ∧
          (∀ (ψ : M → ℝ) (_hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (_hψc : HasCompactSupport ψ),
            tsupport ψ ⊆ {x | ρ x = 1} →
              (∀ᵐ r ∂ν, Integrable (fun x => b r x * ψ x) (μ r) ∧
                (∫ x, b r x * ψ x ∂μ r) =
                  ∫ x, scalarH1ToL2 g₀ (Vlim r) x * ψ x ∂μ r))) ∧
        ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
          let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
          let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
          let w := fun r => scalarH1ToL2 g₀ (Vlim r)
          let P := fun r => ∫ x, w r x * ψ x ∂μ r
          let Load := fun r => ∫ x, Flim r x * ψ x ∂μ r
          let Energy := fun r => ∫ x, (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
            (gradFun (g (pt r)) ψ x) ∂μ r
          let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * w r x * ψ x ∂μ r
          let Pn := fun n r => ∫ x, u (σ n) (pt r) x * ψ x ∂μ r
          let Ln := fun n r => ∫ x, F (σ n) r x * ψ x ∂μ r
          let En := fun n r => e (pt r) (V (σ n) r) bψ
          let Rn := fun n r => ∫ x, metricScalarAt (g (pt r)) x *
            scalarH1ToL2 g₀ (V (σ n) r) x * ψ x ∂μ r
          (∀ r : ℝ,
            Integrable (fun x => w r x * ψ x) (μ r) ∧
            Integrable (fun x => Flim r x * ψ x) (μ r) ∧
            Integrable (fun x => (g (pt r)).inner x
              (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
              (gradFun (g (pt r)) ψ x)) (μ r) ∧
            Integrable (fun x => metricScalarAt (g (pt r)) x * w r x * ψ x) (μ r) ∧
            e (pt r) (Vlim r) bψ = Energy r) ∧
          Integrable P ν ∧ Integrable Load ν ∧ Integrable Energy ν ∧ Integrable Curv ν ∧
          (∀ n, Integrable (Pn n) ν ∧ Integrable (Ln n) ν ∧
            Integrable (En n) ν ∧ Integrable (Rn n) ν) ∧
          ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
            tsupport η ⊆ Ioo lo hi →
            Integrable (fun r => deriv η r * P r) ν ∧
            Integrable (fun r => η r * Load r) ν ∧
            Integrable (fun r => η r * Energy r) ν ∧
            Integrable (fun r => η r * Curv r) ν ∧
            (∀ n, Integrable (fun r => deriv η r * Pn n r) ν ∧
              Integrable (fun r => η r * Ln n r) ν ∧
              Integrable (fun r => η r * En n r) ν ∧
              Integrable (fun r => η r * Rn n r) ν) ∧
            Tendsto (fun n => ∫ r, deriv η r * Pn n r ∂ν) atTop
              (𝓝 (∫ r, deriv η r * P r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Ln n r ∂ν) atTop
              (𝓝 (∫ r, η r * Load r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * En n r ∂ν) atTop
              (𝓝 (∫ r, η r * Energy r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Rn n r ∂ν) atTop
              (𝓝 (∫ r, η r * Curv r ∂ν)) ∧
            Integrable (fun r => deriv η r * P r + η r * (Load r-Energy r-Curv r)) ν ∧
            (∫ r, deriv η r * P r + η r * (Load r-Energy r-Curv r) ∂ν) = 0

/-- One native weak subsequence of bounded scalar evolutions converges strongly after
all compact smooth cutoffs, and the same field satisfies every physical compact test. -/
theorem scalarWeakEvolutionAllLocalCompactness
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
    allLocalCompactnessConclusion g₀ hg hlt hKD hb hpde := by
  unfold allLocalCompactnessConclusion
  dsimp only
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  intro F V u huc hae hw R hR hbound
  obtain ⟨_,_,_,_,_,_,_,hbase⟩ := scalarWeakEvolutionLocalCompactWeakLimit
    g₀ hg hlt hKD hb hpde (fun _ => 0) contMDiff_const HasCompactSupport.zero
  obtain ⟨σ,_,Flim,Vlim,hσ,hFn,hVn,hFw,hVw,_,_,_,_,_,_,htest⟩ :=
    hbase F V u huc hae hw R hR hbound
  refine ⟨σ,Flim,Vlim,hσ,hFn,hVn,hFw,hVw,?_,?_⟩
  · intro ρ hρ hρc
    obtain ⟨A,B,hA,hB,ha,hgrad,hcompact,hfamily⟩ :=
      scalarWeakEvolutionLocalCompactness g₀ hg hlt hKD hb hpde ρ hρ hρc
    let Kρ : X →L[ℝ] L := (scalarH1ToL2 g₀).comp
      (scalarH1Mul g₀ ρ hρ A B hA hB ha hgrad)
    let b := Kρ.compLp Vlim
    have hstrong : Tendsto (fun n => Kρ.compLp (V (σ n))) atTop (𝓝 b) := by
      apply strong_of_weak_and_subseq (Kρ.compLpL 2 ν) (fun n => V (σ n)) Vlim hVw
      intro ns hns
      obtain ⟨ms,c,hms,_,_,hc,_⟩ := hfamily
        (fun n => F (σ (ns n))) (fun n => V (σ (ns n))) (fun n => u (σ (ns n)))
        (fun n => huc (σ (ns n))) (fun n => hae (σ (ns n)))
        (fun n => hw (σ (ns n))) R hR (fun n => hbound (σ (ns n)))
      exact ⟨ms,c,hms,hc⟩
    have hbn : ‖b‖ ≤ ‖Kρ‖ * R := (Kρ.norm_compLp_le Vlim).trans
      (mul_le_mul_of_nonneg_left hVn (norm_nonneg Kρ))
    have hbae : ∀ᵐ r ∂ν, (fun x => b r x) =ᵐ[μ₀]
        (fun x => ρ x * scalarH1ToL2 g₀ (Vlim r) x) := by
      filter_upwards [Kρ.coeFn_compLp Vlim] with r hr
      change b r = Kρ (Vlim r) at hr
      rw [hr]
      obtain ⟨hm,he⟩ := scalarH1Mul_scalar g₀ ρ hρ A B hA hB ha hgrad (Vlim r)
      change Kρ (Vlim r) = hm.toLp _ at he
      rw [he]
      exact hm.coeFn_toLp
    have hsupp : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, x ∉ tsupport ρ → b r x = 0 := by
      filter_upwards [hbae] with r hr
      filter_upwards [hr] with x hx
      intro hxs
      rw [hx,image_eq_zero_of_notMem_tsupport hxs,zero_mul]
    refine ⟨A,B,hA,hB,ha,hgrad,hcompact,hbn,hbae,hsupp,hstrong,?_,?_⟩
    · let c := Real.sqrt (C ^ Module.finrank ℝ E)
      have hc : 0 ≤ c := Real.sqrt_nonneg _
      have hvol (r : ℝ) : μ r ≤ ENNReal.ofReal c • μ₀ :=
        volumeMeasure_le g₀ (g (pt r)) (lt_of_lt_of_le zero_lt_one (hb _ (pt r).property).1)
          (fun x v => ((hb _ (pt r).property).2 x (mem_univ x) v).2)
      let J := fun r => (scalarMetricMassEquiv g₀ g hb (pt r)).toContinuousLinearMap
      have hJ (f h : L) : AEStronglyMeasurable (fun r => J r f h) ν := by
        have hcont : Continuous (fun r : ℝ => scalarMetricMassEquiv g₀ g hb (pt r) f h) :=
          ((scalarMetricMassEquiv_continuous g₀ g hb hg hKD).1.comp
            ((continuous_projIcc (h := hlt.le)).prodMk continuous_const)).clm_apply continuous_const
        exact hcont.aestronglyMeasurable
      have hJn (r : ℝ) : ‖J r‖ ≤ c := (scalarMetricMassEquiv_bounds g₀ g hb (pt r)).1
      have hJp (r : ℝ) (f h : L) : J r f h = ∫ x, f x * h x ∂μ r :=
        (scalarMetricMassEquiv_pair g₀ g hb (pt r) f h).2.1
      have hm (n r) : MemLp (fun x => ρ x * u (σ n) (pt r) x) 2 μ₀ :=
        (memLp_top_of_bound hρ.continuous.aestronglyMeasurable A
          (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (ha x))).fun_mul (Lp.memLp _)
      have hraw (n : ℕ) : ∀ᵐ r ∂ν,
          (Kρ.compLp (V (σ n)) r : M → ℝ) =ᵐ[μ₀] fun x => ρ x * u (σ n) (pt r) x := by
        filter_upwards [Kρ.coeFn_compLp (V (σ n)),hae (σ n)] with r hr he
        rw [hr,he]
        obtain ⟨hm,he⟩ := scalarH1Mul_scalar g₀ ρ hρ A B hA hB ha hgrad (V (σ n) r)
        change Kρ (V (σ n) r) = hm.toLp _ at he
        rw [he]
        exact hm.coeFn_toLp
      exact physical_error_limits μ₀ μ ν hc hvol J hJ hJn hJp
        (fun n => Kρ.compLp (V (σ n))) b hstrong _ hm hraw
    · intro ψ hψ hψc hplateau
      filter_upwards [hbae] with r hr
      have hv : μ r ≤ ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) • μ₀ :=
        volumeMeasure_le g₀ (g (pt r)) (lt_of_lt_of_le zero_lt_one (hb _ (pt r).property).1)
          (fun x v => ((hb _ (pt r).property).2 x (mem_univ x) v).2)
      have he : (fun x => b r x * ψ x) =ᵐ[μ r]
          (fun x => scalarH1ToL2 g₀ (Vlim r) x * ψ x) := by
        filter_upwards [Measure.absolutelyContinuous_of_le_smul hv hr] with x hx
        by_cases hz : ψ x = 0
        · simp only [hz,mul_zero]
        · rw [hx,show ρ x = 1 from hplateau (subset_tsupport ψ hz),one_mul]
      exact ⟨((htest ψ hψ hψc).1 r).1.congr he.symm,integral_congr_ae he⟩
  · intro ψ hψ hψc
    obtain ⟨hs,hiP,hiL,hiE,hiC,hni,_,ht⟩ := htest ψ hψ hψc
    exact ⟨hs,hiP,hiL,hiE,hiC,hni,ht⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
