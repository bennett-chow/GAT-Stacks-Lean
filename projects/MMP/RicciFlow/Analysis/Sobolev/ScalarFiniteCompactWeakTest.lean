/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMetricCompactTest
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2ForcedEvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Compact physical weak tests for finite rough scalar evolution

A range-admissible compact scalar test retains the actual moving-volume weak
identity, including absolute continuity and oriented weighted integration.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma ac_const {V : Type*} [NormedAddCommGroup V] (v : V) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => v) a b :=
  (LipschitzWith.const v).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma ac_sum {V ι : Type*} [NormedAddCommGroup V] (S : Finset ι)
    {f : ι → ℝ → V} {a b : ℝ}
    (hf : ∀ i ∈ S, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ S, f i t) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ac_const (0 : V) a b
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using! (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma ac_of_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hc : ContinuousOn f' (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : LipschitzOnWith (Real.toNNReal (max 0 R)) f (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd
    intro t ht
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.coe_toNNReal' (max 0 R), max_eq_left (le_max_left 0 R)] using
      (hR t ht).trans (le_max_right 0 R)
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

private lemma integrable_slab_mul {lo hi : ℝ} {f w : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi)))
    (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * f r) (volume.restrict (Icc lo hi)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  apply hf.bdd_mul (c := R) (hw.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hR t ht

private lemma slab_interval {V : Type*} [NormedAddCommGroup V]
    {lo hi : ℝ} {f : ℝ → V} (hf : Integrable f (volume.restrict (Icc lo hi)))
    (a b : Icc lo hi) : IntervalIntegrable f volume a.val b.val :=
  (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hf (uIcc_subset_Icc a.property b.property))

private lemma ac_integral_identity {lo hi : ℝ} (hlt : lo < hi) {f d : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f lo hi)
    (hd : ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt f (d r) r)
    (a b : Icc lo hi) : ∫ r in a.val..b.val, d r = f b.val - f a.val := by
  have hab : uIcc a.val b.val ⊆ uIcc lo hi := by
    rw [uIcc_of_le hlt.le]
    exact uIcc_subset_Icc a.property b.property
  calc
    _ = ∫ r in a.val..b.val, deriv f r := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hs : uIoc a.val b.val ⊆ Icc lo hi :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc a.property b.property)
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hd] with r hr
      exact hr.deriv.symm
    _ = _ := (hf.mono hab).integral_deriv_eq_sub

private lemma ac_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : ℝ → V →L[ℝ] ℝ} {v : ℝ → V} {a b : ℝ}
    (hF : ∀ w, AbsolutelyContinuousOnInterval (fun t => F t w) a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => F t (v t)) a b := by
  let e := stdOrthonormalBasis ℝ V
  have hc := ac_sum Finset.univ (fun i _ =>
    ((innerSL ℝ (e i)).lipschitzWith.comp_absolutelyContinuousOnInterval hv).smul (hF (e i)))
  apply hc.congr
  intro t _
  change (∑ i, ⟪e i, v t⟫_ℝ • F t (e i)) = F t (v t)
  simpa only [map_sum, map_smul] using congrArg (F t) (e.sum_repr' (v t))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The native scalar structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma trial_test_eq (g₀ : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (w : W) (hw : scalarCompactTrialMap g₀ φ hφ hφc w =
      smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) :
    scalarCompactTrialFunction φ w = ψ := by
  let := riemannianVolumeMeasure_isOpenPosMeasure g₀
  have ha := scalarCompactTrialMap_scalar g₀ φ hφ hφc w
  rw [hw, scalarH1ToL2_smoothToTensorH1Compl] at ha
  have hb : (fun x => scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) x) =ᵐ[riemannianVolumeMeasure I M g₀] ψ := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      (SmoothCcTensor.memLp_scalar0 g₀ (SmoothCcTensor.ofScalar g₀ ψ hψ hψc) 2).coeFn_toLp
  rw [scalarH1ToL2_smoothToTensorH1Compl] at hb
  exact Measure.eq_of_ae_eq (ha.symm.trans hb)
    (ContMDiff.continuous (ContMDiff.sum fun i _ => contMDiff_const.mul (hφ i))) hψ.continuous

private abbrev compactWeakTestConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (_hψrange : ∃ w : W, scalarCompactTrialMap g₀ φ hφ hφc w =
      smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) : Prop :=
  let K := Icc lo hi
  let ν := volume.restrict K
  let μ₀ := riemannianVolumeMeasure I M g₀
  let pTime := projIcc lo hi hlt.le
  let μ := fun r : ℝ => riemannianVolumeMeasure I M (g (pTime r))
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  ∀ (F : Lp (Lp ℝ 2 μ₀) 2 ν) (s : K) (u : W),
    let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u
    let X := fun r => J (U r)
    let v := fun r => scalarCompactTrialFunction φ (U r)
    let mass := fun r => ∫ x, v r x * ψ x ∂μ r
    let energy := fun r => ∫ x, (g (pTime r)).inner x
      (gradFun (g (pTime r)) (v r) x) (gradFun (g (pTime r)) ψ x) ∂μ r
    let curvature := fun r => ∫ x, metricScalarAt (g (pTime r)) x * v r x * ψ x ∂μ r
    let load := fun r => ∫ x, F r x * ψ x ∂μ r
    (∀ r ∈ K,
      Integrable (fun x => v r x * ψ x) (μ r) ∧
      Integrable (fun x => (g (pTime r)).inner x
        (gradFun (g (pTime r)) (v r) x) (gradFun (g (pTime r)) ψ x)) (μ r) ∧
      Integrable (fun x => metricScalarAt (g (pTime r)) x * v r x * ψ x) (μ r) ∧
      Integrable (fun x => F r x * ψ x) (μ r) ∧
      scalarMetricFamilyMass g₀ g hb (pTime r) (X r) b = mass r ∧
      scalarMetricFamilyEnergy g₀ g hb (pTime r) (X r) b = energy r) ∧
    AbsolutelyContinuousOnInterval mass lo hi ∧
    Integrable mass ν ∧ Integrable energy ν ∧ Integrable curvature ν ∧ Integrable load ν ∧
    (∀ᵐ r ∂ν, HasDerivAt mass (load r - energy r - curvature r) r) ∧
    (∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → ∀ (t₁ t₂ : ℝ), t₁ ∈ K → t₂ ∈ K →
      IntervalIntegrable (fun r => deriv η r * mass r +
        η r * (load r - energy r - curvature r)) volume t₁ t₂ ∧
      η t₂ * mass t₂ - η t₁ * mass t₁ =
        ∫ r in t₁..t₂, deriv η r * mass r +
          η r * (load r - energy r - curvature r))

/-- A range-admissible compact test of the actual rough finite trajectory satisfies
absolute continuity and the oriented physical weak identity on the closed slab. -/
theorem scalarFiniteCompactWeakTest
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψrange : ∃ w : W, scalarCompactTrialMap g₀ φ hφ hφc w =
      smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) :
    compactWeakTestConclusion g₀ hg hlt hKD hb hpde φ hφ hφc hJ ψ hψ hψc hψrange := by
  classical
  obtain ⟨w, hw⟩ := hψrange
  have hraw := trial_test_eq g₀ φ hφ hφc ψ hψ hψc w hw
  obtain ⟨B, R, _, hRp, hRc, hRd, _, hRX, _⟩ :=
    scalarMetricCompactTest g₀ hg hlt hKD hb hpde ψ hψ hψc
  dsimp only [compactWeakTestConclusion]
  intro F s u
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u
  let X := fun r => J (U r)
  let raw := fun r => scalarCompactTrialFunction φ (U r)
  let μ := fun r : ℝ => riemannianVolumeMeasure I M (g (pt r))
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  let mass := fun r => ∫ x, raw r x * ψ x ∂μ r
  let energy := fun r => ∫ x, (g (pt r)).inner x
    (gradFun (g (pt r)) (raw r) x) (gradFun (g (pt r)) ψ x) ∂μ r
  let curvature := fun r => ∫ x, metricScalarAt (g (pt r)) x * raw r x * ψ x ∂μ r
  let load := fun r => ∫ x, F r x * ψ x ∂μ r
  have hphys (r : ℝ) :
      Integrable (fun x => raw r x * ψ x) (μ r) ∧
      Integrable (fun x => (g (pt r)).inner x
        (gradFun (g (pt r)) (raw r) x) (gradFun (g (pt r)) ψ x)) (μ r) ∧
      m (pt r) (X r) b = mass r ∧ e (pt r) (X r) b = energy r := by
    simpa only [hraw, hw] using scalarCompactTrialMap_physical g₀ g hb φ hφ hφc (pt r) (U r) w
  have hcurv (r : ℝ) :
      Integrable (fun x => metricScalarAt (g (pt r)) x * raw r x * ψ x) (μ r) ∧
      R (pt r) (X r) = -curvature r := by
    have hvol := volumeMeasure_le g₀ (g (pt r))
      (lt_of_lt_of_le zero_lt_one (hb (pt r) (pt r).property).1)
      (fun x v => ((hb (pt r) (pt r).property).2 x (mem_univ x) v).2)
    have ha := (Measure.absolutelyContinuous_of_le_smul hvol).ae_eq
      (scalarCompactTrialMap_scalar g₀ φ hφ hφc (U r))
    have he : (fun x => metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (X r) x * ψ x)
        =ᵐ[μ r] (fun x => metricScalarAt (g (pt r)) x * raw r x * ψ x) := by
      filter_upwards [ha] with x hx
      rw [hx]
    exact ⟨((hRp (pt r) (X r)).2.2.1).congr he,
      ((hRp (pt r) (X r)).2.2.2.1).trans (congrArg Neg.neg (integral_congr_ae he))⟩
  have hload (r : ℝ) : Integrable (fun x => F r x * ψ x) (μ r) := by
    simpa only [hraw] using (scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc (pt r) (F r) w).1
  have hUac : AbsolutelyContinuousOnInterval U lo hi :=
    scalarFiniteL2ForcedEvolution_absolutelyContinuous g₀ hg hlt hKD hb φ hφ hφc hJ F s u
  have hUc : ContinuousOn U K := by
    simpa only [uIcc_of_le hlt.le] using hUac.continuousOn
  have hXc : ContinuousOn X K := J.continuous.comp_continuousOn hUc
  have hmac : AbsolutelyContinuousOnInterval mass lo hi := by
    let L : ℝ → W →L[ℝ] ℝ := fun r => ((m (pt r)).flip b).comp J
    have hfixed (z : W) : AbsolutelyContinuousOnInterval (fun r => L r z) lo hi := by
      apply ac_of_deriv hlt.le (f' := fun r => R (pt r) (J z))
      · intro t ht
        simpa only [L, pt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          projIcc_of_mem hlt.le ht] using hRd (J z) t ht
      · exact (hRc.comp ((continuous_projIcc (h := hlt.le)).prodMk continuous_const)).continuousOn
    apply (ac_apply hfixed hUac).congr
    intro r _
    exact (hphys r).2.2.1
  have hmc : ContinuousOn mass K := by
    simpa only [uIcc_of_le hlt.le] using hmac.continuousOn
  have hec : ContinuousOn energy K := by
    have hh := (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2.comp_continuousOn
      ((continuous_projIcc (h := hlt.le)).continuousOn.prodMk
        (hXc.prodMk (continuousOn_const (c := b))))
    exact hh.congr (fun r _ => (hphys r).2.2.2.symm)
  have hcc : ContinuousOn curvature K := by
    have hh := (hRc.comp_continuousOn
      ((continuous_projIcc (h := hlt.le)).continuousOn.prodMk hXc)).neg
    exact hh.congr (fun r _ => by
      change curvature r = -R (pt r) (X r)
      rw [(hcurv r).2, neg_neg])
  have hli : Integrable load ν := by
    obtain ⟨L, _, N, _, hLc, _, _, hLd, _⟩ :=
      scalarFiniteL2Source g₀ hg hlt hKD hb φ hφ hφc hJ
    have hc : Continuous (fun p : K × Lp ℝ 2 (riemannianVolumeMeasure I M g₀) => L p.1 p.2 w) :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp hLc
    have hm := hc.comp_aestronglyMeasurable
      ((continuous_projIcc (h := hlt.le)).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable F))
    have hlp : MemLp (fun r => L (pt r) (F r) w) 2 ν := by
      apply (Lp.memLp F).of_le_mul (c := N * ‖w‖) hm
      filter_upwards [] with r
      calc
        ‖L (pt r) (F r) w‖ ≤ ‖L (pt r) (F r)‖ * ‖w‖ := (L (pt r) (F r)).le_opNorm w
        _ ≤ (N * ‖F r‖) * ‖w‖ := mul_le_mul_of_nonneg_right (hLd (pt r) (F r)).1 (norm_nonneg w)
        _ = (N * ‖w‖) * ‖F r‖ := by ring
    apply (MemLp.integrable (by norm_num) hlp).congr
    exact ae_of_all _ (fun r => by simpa only [hraw] using ((hLd (pt r) (F r)).2.2.2.2.2.2.1 w).2.1)
  have hd : ∀ᵐ r ∂ν, HasDerivAt mass (load r - energy r - curvature r) r := by
    have hint : ∀ᵐ t ∂ν, t ∈ Ioo lo hi := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ t : ℝ, t ≠ lo by rw [ae_iff]; simp,
        show ∀ᵐ t : ℝ, t ≠ hi by rw [ae_iff]; simp] with t hl hh ht
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hl), lt_of_le_of_ne ht.2 hh⟩
    filter_upwards [scalarFiniteL2ForcedEvolution_ae_hasDerivAt
      g₀ hg hlt hKD hb φ hφ hφc hJ F s u, hint] with r hUr hri
    have hr : r ∈ K := ⟨hri.1.le, hri.2.le⟩
    let d := -(scalarFiniteEvolution g₀ g hb J hJ (pt r)) (U r) +
      scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ (pt r) (F r)
    have hXd : HasDerivWithinAt X (J d) K r :=
      J.hasFDerivAt.comp_hasDerivWithinAt r hUr.hasDerivWithinAt
    have h := (hRX X (J d) r hr hXd).hasDerivAt (Icc_mem_nhds hri.1 hri.2)
    have hfun : (fun t => m (pt t) (X t) b) = mass := funext (fun t => (hphys t).2.2.1)
    change HasDerivAt (fun t => m (pt t) (X t) b) (m ⟨r, hr⟩ (J d) b + R ⟨r, hr⟩ (X r)) r at h
    rw [hfun] at h
    have heq := (scalarFiniteL2ForcedEvolution_physical g₀ hg hlt hKD hb φ hφ hφc hJ F s u r hr w).2
    simp only [hw, hraw] at heq
    change m (pt r) (J d) b + e (pt r) (X r) b = _ at heq
    rw [(hphys r).2.2.2] at heq
    have hload_eq : (∫ x, F r x * ψ x ∂riemannianVolumeMeasure I M (g r)) = load r := by
      simp only [load, μ, pt, projIcc_of_mem hlt.le hr]
    rw [hload_eq] at heq
    have hrate := (hcurv r).2
    rw [show pt r = ⟨r, hr⟩ from projIcc_of_mem hlt.le hr] at heq hrate
    convert h using 1
    linarith
  refine ⟨fun r _ => ⟨(hphys r).1, (hphys r).2.1, (hcurv r).1, hload r,
    (hphys r).2.2.1, (hphys r).2.2.2⟩, hmac, hmc.integrableOn_Icc,
    hec.integrableOn_Icc, hcc.integrableOn_Icc, hli, hd, ?_⟩
  intro η hη t₁ t₂ ht₁ ht₂
  have hηac : AbsolutelyContinuousOnInterval η lo hi :=
    ac_of_deriv hlt.le
      (fun r _ => ((hη.differentiable (by norm_num)) r).hasDerivAt.hasDerivWithinAt)
      hη.continuous_deriv_one.continuousOn
  have hwac := hηac.mul hmac
  have hwd : ∀ᵐ r ∂ν, HasDerivAt (fun t => η t * mass t)
      (deriv η r * mass r + η r * (load r - energy r - curvature r)) r := by
    filter_upwards [hd] with r hr
    exact ((hη.differentiable (by norm_num)) r).hasDerivAt.mul hr
  have hwi : Integrable (fun r => deriv η r * mass r +
      η r * (load r - energy r - curvature r)) ν :=
    (integrable_slab_mul hmc.integrableOn_Icc hη.continuous_deriv_one.continuousOn).add
      (integrable_slab_mul ((hli.sub hec.integrableOn_Icc).sub hcc.integrableOn_Icc)
        hη.continuous.continuousOn)
  exact ⟨slab_interval hwi ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩,
    (ac_integral_identity hlt hwac hwd ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩).symm⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
