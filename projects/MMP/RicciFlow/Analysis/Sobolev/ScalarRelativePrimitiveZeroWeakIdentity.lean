/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeSupportedBochnerTimeTests
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Primitive-zero scalar weak identities

The existing named relative scalar evolution obeys the native primitive-zero weak
law on H¹-valued L² time classes. One supported family retains its full approximation
suite, exact finite native balances and convergence of the physical residual.
-/

noncomputable section
open Set MeasureTheory Filter Bundle Manifold TopologicalSpace
open scoped Topology ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def massDual (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) : scalarRelativeFormDomain g D →L[ℝ] ℝ :=
  (innerSL ℝ (scalarRelativeToL2 g D a)).comp (scalarRelativeToL2 g D)

private def energyDual (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) : scalarRelativeFormDomain g D →L[ℝ] ℝ :=
  (scalarMinimalEnergy g a).comp (scalarRelativeFormDomain g D).subtypeL

private lemma massDual_continuous (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) :
    Continuous (fun t : ℝ => massDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b)) := by
  have hc := (continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal
  exact (((innerSL ℝ).continuous.comp ((scalarRelativeToL2 g D).continuous.comp hc)).clm_comp
    continuous_const)

private lemma energyDual_continuous (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) :
    Continuous (fun t : ℝ => energyDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b)) := by
  have hc := continuous_subtype_val.comp
    ((continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal)
  exact (((scalarMinimalEnergy g).continuous.comp hc).clm_comp continuous_const)

private lemma massDual_integral (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (t : NNReal) :
    massDual g D (scalarRelativeEvolution g D t b) - massDual g D b =
      -(∫ s in (0 : ℝ)..(t : ℝ), energyDual g D
        (scalarRelativeEvolution g D (Real.toNNReal s) b)) := by
  apply ContinuousLinearMap.ext
  intro c
  have he : IntervalIntegrable (fun s : ℝ => energyDual g D
      (scalarRelativeEvolution g D (Real.toNNReal s) b)) volume 0 (t : ℝ) :=
    (energyDual_continuous g D b).intervalIntegrable 0 t
  rw [sub_apply, neg_apply,
    ContinuousLinearMap.intervalIntegral_apply he]
  exact (scalarRelativeEvolution_weak_identity g D b c t).2

private lemma native_pair_hasDerivAt (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (φ : ℝ → scalarRelativeFormDomain g D)
    (hφ : ContDiff ℝ 1 φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => massDual g D
      (scalarRelativeEvolution g D (Real.toNNReal s) b) (φ s))
      (-energyDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t) +
        massDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b) (deriv φ t)) t := by
  let e : ℝ → scalarRelativeFormDomain g D →L[ℝ] ℝ := fun s =>
    energyDual g D (scalarRelativeEvolution g D (Real.toNNReal s) b)
  have hd := (hasDerivAt_const t (massDual g D b)).sub
    (((energyDual_continuous g D b).integral_hasStrictDerivAt 0 t).hasDerivAt)
  have heq : (fun s : ℝ => massDual g D (scalarRelativeEvolution g D (Real.toNNReal s) b)) =ᶠ[𝓝 t]
      (fun x => massDual g D b - ∫ s in (0 : ℝ)..x, e s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    have h := massDual_integral g D b (Real.toNNReal x)
    rw [Real.coe_toNNReal x hx.le] at h
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  have hc := hd.congr_of_eventuallyEq heq
  have h := hc.clm_apply (((hφ.differentiable (by norm_num)) t).hasDerivAt)
  simpa only [zero_sub, neg_apply] using h

private lemma native_c1_balance (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (φ : ℝ → scalarRelativeFormDomain g D)
    (hφ : ContDiff ℝ 1 φ) (T : NNReal) (h0 : φ 0 = 0) (hT : φ T = 0) :
    (∫ t in (0 : ℝ)..(T : ℝ), massDual g D
      (scalarRelativeEvolution g D (Real.toNNReal t) b) (deriv φ t)) =
    ∫ t in (0 : ℝ)..(T : ℝ), scalarMinimalEnergy g
      (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t) := by
  let mass : ℝ → ℝ := fun t => massDual g D
    (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t)
  let energy : ℝ → ℝ := fun t => energyDual g D
    (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t)
  let test : ℝ → ℝ := fun t => massDual g D
    (scalarRelativeEvolution g D (Real.toNNReal t) b) (deriv φ t)
  have hm : Continuous mass := (massDual_continuous g D b).clm_apply hφ.continuous
  have he : Continuous energy := (energyDual_continuous g D b).clm_apply hφ.continuous
  have ht : Continuous test := (massDual_continuous g D b).clm_apply hφ.continuous_deriv_one
  have hiE : IntervalIntegrable energy volume 0 (T : ℝ) := he.intervalIntegrable 0 T
  have hiT : IntervalIntegrable test volume 0 (T : ℝ) := ht.intervalIntegrable 0 T
  have hd t (ht : t ∈ Ioo (0 : ℝ) (T : ℝ)) : HasDerivAt mass (-energy t + test t) t :=
    native_pair_hasDerivAt g D b φ hφ ht.1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.coe_nonneg
    hm.continuousOn hd (hiE.neg.add hiT)
  have hm0 : mass 0 = 0 := by
    change (massDual g D (scalarRelativeEvolution g D (Real.toNNReal 0) b)) (φ 0) = 0
    rw [h0, map_zero]
  have hmT : mass T = 0 := by
    change (massDual g D (scalarRelativeEvolution g D (Real.toNNReal T) b)) (φ T) = 0
    rw [hT, map_zero]
  rw [hm0, hmT, sub_self] at h
  have hadd := intervalIntegral.integral_add hiE.neg hiT
  dsimp only [Pi.neg_apply] at hadd
  rw [hadd, intervalIntegral.integral_neg] at h
  change (∫ t in (0 : ℝ)..(T : ℝ), test t) = ∫ t in (0 : ℝ)..(T : ℝ), energy t
  linarith

private lemma l2_energy_pair (g : SmoothRiemannianMetric I M) (D : Set M)
    (ν : Measure ℝ) (a b : Lp (scalarRelativeFormDomain g D) 2 ν) :
    let F := scalarRelativeToL2 g D
    Integrable (fun t => scalarMinimalEnergy g (a t) (b t)) ν ∧
      (∫ t, scalarMinimalEnergy g (a t) (b t) ∂ν) =
        ⟪a, b⟫_ℝ - ⟪F.compLp a, F.compLp b⟫_ℝ := by
  intro F
  have hi := (L2.integrable_inner (𝕜 := ℝ) a b).sub
    (L2.integrable_inner (𝕜 := ℝ) (F.compLp a) (F.compLp b))
  have hae : (fun t => ⟪a t, b t⟫_ℝ - ⟪(F.compLp a) t, (F.compLp b) t⟫_ℝ) =ᵐ[ν]
      (fun t => scalarMinimalEnergy g (a t) (b t)) := by
    filter_upwards [F.coeFn_compLp a, F.coeFn_compLp b] with t ha hb
    rw [ha, hb]
    rfl
  refine ⟨hi.congr hae, ?_⟩
  rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner a b)
    (L2.integrable_inner _ _)]
  exact integral_congr_ae hae.symm

private lemma raw_pairings (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) (φ ψ : ℝ → scalarRelativeFormDomain g D)
    (hφ : MemLp φ 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (hψ : MemLp ψ 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let F := scalarRelativeToL2 g D
    let Z := scalarRelativeL2Evolution g D
    let uf := scalarRelativeTimeEvolution g D T f
    Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (uf t) (φ t)) ν ∧
      (∫ t, ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ ∂ν) =
        ⟪F.compLp uf, F.compLp (hψ.toLp ψ)⟫_ℝ ∧
      (∫ t, scalarMinimalEnergy g (uf t) (φ t) ∂ν) =
        ⟪uf, hφ.toLp φ⟫_ℝ - ⟪F.compLp uf, F.compLp (hφ.toLp φ)⟫_ℝ := by
  intro ν F Z uf
  have hmass : (fun t => ⟪(F.compLp uf) t, (F.compLp (hψ.toLp ψ)) t⟫_ℝ) =ᵐ[ν]
      (fun t => ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ) := by
    filter_upwards [F.coeFn_compLp uf, F.coeFn_compLp (hψ.toLp ψ), hψ.coeFn_toLp,
      scalarRelativeTimeEvolution_realizes g D T f] with t h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have henergy : (fun t => scalarMinimalEnergy g (uf t) ((hφ.toLp φ) t)) =ᵐ[ν]
      (fun t => scalarMinimalEnergy g (uf t) (φ t)) := by
    filter_upwards [hφ.coeFn_toLp] with t ht
    rw [ht]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (F.compLp uf) (F.compLp (hψ.toLp ψ))).congr hmass,
    (l2_energy_pair g D ν uf (hφ.toLp φ)).1.congr henergy, ?_, ?_⟩
  · rw [L2.inner_def]
    exact integral_congr_ae hmass.symm
  · exact (integral_congr_ae henergy).symm.trans (l2_energy_pair g D ν uf (hφ.toLp φ)).2

private lemma rough_c1_balance (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) (φ ψ : ℝ → scalarRelativeFormDomain g D)
    (hφ : ContDiff ℝ 1 φ) (hder : ∀ t, HasDerivAt φ (ψ t) t)
    (hm : MemLp φ 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (hmd : MemLp ψ 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (h0 : φ 0 = 0) (hT : φ T = 0) :
    let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let F := scalarRelativeToL2 g D
    let Z := scalarRelativeL2Evolution g D
    let uf := scalarRelativeTimeEvolution g D T f
    Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (uf t) (φ t)) ν ∧
      (∫ t, ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ ∂ν) =
        ∫ t, scalarMinimalEnergy g (uf t) (φ t) ∂ν := by
  intro ν F Z uf
  have hr := raw_pairings g D T f φ ψ hm hmd
  by_cases hTzero : T = 0
  · have hbot : ae ν = ⊥ := by simp [ν, hTzero]
    have hz (q : ℝ → ℝ) : (∫ t, q t ∂ν) = 0 :=
      integral_eq_zero_of_ae (by rw [hbot]; exact Filter.eventually_bot)
    exact ⟨hr.1, hr.2.1, (hz _).trans (hz _).symm⟩
  let S := scalarRelativeTimeEvolution g D T
  let x := hm.toLp φ
  let xd := hmd.toLp ψ
  let A : scalarRelativeL2Domain g D → ℝ := fun z => ⟪F.compLp (S z), F.compLp xd⟫_ℝ
  let B : scalarRelativeL2Domain g D → ℝ := fun z =>
    ⟪S z, x⟫_ℝ - ⟪F.compLp (S z), F.compLp x⟫_ℝ
  have hS : Continuous S := S.continuous
  have hFS : Continuous (fun z => F.compLp (S z)) := (F.compLpL 2 ν).continuous.comp hS
  have hA : Continuous A := hFS.inner continuous_const
  have hB : Continuous B := (hS.inner continuous_const).sub (hFS.inner continuous_const)
  have heq : A = B := (scalarRelativeToL2_denseRange g D).equalizer hA hB (by
    funext b
    have hb := raw_pairings g D T (F b) φ ψ hm hmd
    have hφder : deriv φ = ψ := funext fun t => (hder t).deriv
    have hn := native_c1_balance g D b φ hφ T h0 hT
    rw [hφder] at hn
    have hnative : (∫ t, massDual g D
        (scalarRelativeEvolution g D (Real.toNNReal t) b) (ψ t) ∂ν) =
        ∫ t, scalarMinimalEnergy g
          (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t) ∂ν := by
      simpa only [intervalIntegral.integral_of_le T.coe_nonneg,
        restrict_Ioc_eq_restrict_Icc] using hn
    have hmass : (∫ t, ⟪Z (Real.toNNReal t) (F b), F (ψ t)⟫_ℝ ∂ν) =
        ∫ t, massDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b) (ψ t) ∂ν := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      change ⟪scalarRelativeL2Evolution g D (Real.toNNReal t)
        (scalarRelativeToL2 g D b), F (ψ t)⟫_ℝ = _
      rw [scalarRelativeL2Evolution_apply_scalarRelativeToL2]
      rfl
    have henergy : (∫ t, scalarMinimalEnergy g (S (F b) t) (φ t) ∂ν) =
        ∫ t, scalarMinimalEnergy g (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t) ∂ν := by
      apply integral_congr_ae
      filter_upwards [scalarRelativeTimeEvolution_ae_native g D T b] with t ht
      rw [ht]
    exact hb.2.2.1.symm.trans (hmass.trans (hnative.trans (henergy.symm.trans hb.2.2.2))))
  refine ⟨hr.1, hr.2.1, ?_⟩
  rw [hr.2.2.1, hr.2.2.2]
  exact congrFun heq f

private lemma weak_identity_of_tests (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (u du : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (φ ψ : ℕ → ℝ → scalarRelativeFormDomain g D)
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hder : ∀ n t, HasDerivAt (φ n) (ψ n t) t)
    (hm : ∀ n, MemLp (φ n) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (hmd : ∀ n, MemLp (ψ n) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (h0 : ∀ n, φ n 0 = 0) (hT : ∀ n, φ n T = 0)
    (ha : Tendsto (fun n => (hm n).toLp (φ n)) atTop (𝓝 u))
    (had : Tendsto (fun n => (hmd n).toLp (ψ n)) atTop (𝓝 du))
    (f : scalarRelativeL2Domain g D) :
    let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let F := scalarRelativeToL2 g D
    let Z := scalarRelativeL2Evolution g D
    let uf := scalarRelativeTimeEvolution g D T f
    Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
      (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) =
        ∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν := by
  intro ν F Z uf
  let a n := (hm n).toLp (φ n)
  let ad n := (hmd n).toLp (ψ n)
  have hfinite n : ⟪F.compLp uf, F.compLp (ad n)⟫_ℝ =
      ⟪uf, a n⟫_ℝ - ⟪F.compLp uf, F.compLp (a n)⟫_ℝ := by
    have hb := rough_c1_balance g D T f (φ n) (ψ n) (hφ n) (hder n) (hm n) (hmd n) (h0 n) (hT n)
    have hr := raw_pairings g D T f (φ n) (ψ n) (hm n) (hmd n)
    rw [← hr.2.2.1, ← hr.2.2.2]
    exact hb.2.2
  have hFa : Tendsto (fun n => F.compLp (a n)) atTop (𝓝 (F.compLp u)) :=
    ((F.compLpL 2 ν).continuous.tendsto u).comp ha
  have hFad : Tendsto (fun n => F.compLp (ad n)) atTop (𝓝 (F.compLp du)) :=
    ((F.compLpL 2 ν).continuous.tendsto du).comp had
  have hlimM : Tendsto (fun n => ⟪F.compLp uf, F.compLp (ad n)⟫_ℝ) atTop
      (𝓝 ⟪F.compLp uf, F.compLp du⟫_ℝ) := tendsto_const_nhds.inner hFad
  have hlimE : Tendsto (fun n => ⟪uf, a n⟫_ℝ - ⟪F.compLp uf, F.compLp (a n)⟫_ℝ) atTop
      (𝓝 (⟪uf, u⟫_ℝ - ⟪F.compLp uf, F.compLp u⟫_ℝ)) :=
    (tendsto_const_nhds.inner ha).sub (tendsto_const_nhds.inner hFa)
  have heq := tendsto_nhds_unique hlimM
    (hlimE.congr' (Eventually.of_forall fun n => (hfinite n).symm))
  have hr := raw_pairings g D T f (u : ℝ → scalarRelativeFormDomain g D)
    (du : ℝ → scalarRelativeFormDomain g D) (Lp.memLp u) (Lp.memLp du)
  refine ⟨hr.1, hr.2.1, ?_⟩
  rw [hr.2.2.1, hr.2.2.2, Lp.toLp_coeFn, Lp.toLp_coeFn]
  exact heq


/-- Intrinsic target on the existing Lp pair; no extra spatial family is selected.
This auxiliary type is fully stated, not an assumption of the joint contract. -/
def ScalarRelativePrimitiveZeroWeakIdentityFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let F := scalarRelativeToL2 g D
  let Z := scalarRelativeL2Evolution g D
  ∀ T : NNReal,
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    ∀ u du : Lp Q 2 ν, ScalarRelativeTimePrimitiveZeroPair g D T u du →
    ∀ f : K,
      let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
      Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
      ((∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) =
        ∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν)

/-- Complete joint headline: every 469 conclusion is retained.
The sole insertion is at the end of the SAME time-pair / α / flow-f block. -/
def ScalarRelativePrimitiveZeroWeakTestsJointFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧
      HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P := scalarRelativeCountableSpan g D v hv
  DenseRange a ∧ Dense (⋃ n, (P n : Set Q)) ∧
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 μ),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), j (b : Q) = (hmem n b).toLp (J n b)) ∧
    (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
    (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
      scalarRelativeTimeCompactSupport v n ⊆ D) ∧
    (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    (
    ∀ (r : ℝ) (hr : 0 < r) (b : Q) (φ : ℝ → Q), ContDiff ℝ 1 φ →
      let B := scalarRelativeBoundedGenerator g D r hr
      let Z : ℝ → Q := fun t => scalarRelativeBoundedEvolution g D r hr t b
      let Zd : ℝ → Q := fun t => -(B (Z t))
      let F : ℝ → Lp ℝ 2 μ := fun t => r • j (Z t)
      let Y : ℝ → Q := fun t => scalarRelativeVariationalSolution g D r hr (F t)
      let p : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (Y t)
      let q : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (φ t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv φ t)
      let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
      let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
      let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
      let mass : ℝ → ℝ := fun t => ⟪j (Z t), j (φ t)⟫_ℝ
      let test : ℝ → ℝ := fun t => ⟪j (Z t), j (deriv φ t)⟫_ℝ
      let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (φ t)
      let massd : ℝ → ℝ := fun t => test t - energy t
      let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * z n t x ∂μ
      let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * zp n t x ∂μ
      let massdn : ℕ → ℝ → ℝ := fun n t =>
        (∫ x, (j (Zd t)) x * z n t x ∂μ) + testn n t
      let energyn : ℕ → ℝ → ℝ := fun n t =>
        ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
      let residual : ℕ → ℝ → ℝ := fun n t =>
        massdn n t + energyn n t - testn n t
      Z 0 = b ∧ ContDiff ℝ 1 Z ∧ Continuous Zd ∧
      ContDiff ℝ 1 F ∧ ContDiff ℝ 1 Y ∧
      (∀ t, HasDerivAt Z (Zd t) t ∧ deriv Z t = Zd t) ∧
      (∀ t (c : Q), scalarMinimalEnergy g (Y t) c = -⟪j (Zd t), j c⟫_ℝ) ∧
      (∀ n t, w n t = scalarRelativeTimeStage g D v hv J n Y t ∧
        z n t = scalarRelativeTimeStage g D v hv J n φ t ∧
        zp n t = scalarRelativeTimeStageDerivative g D v hv J n φ t) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
        ContDiff ℝ 1 (fun t => z n t x) ∧ Continuous (fun t => zp n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => z n s x) (zp n t x) t) ∧
      (∀ n t,
        Integrable (fun x => (j (Z t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Zd t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Z t)) x * zp n t x) μ ∧
        Integrable (fun x =>
          g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x)) μ) ∧
      (∀ n t,
        massn n t = ⟪j (Z t), j (q n t : Q)⟫_ℝ ∧
        testn n t = ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        massdn n t = ⟪j (Zd t), j (q n t : Q)⟫_ℝ +
          ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        energyn n t = scalarMinimalEnergy g (p n t : Q) (q n t : Q)) ∧
      (∀ n t, massdn n t + scalarMinimalEnergy g (Y t) (q n t : Q) -
        testn n t = 0) ∧
      ContDiff ℝ 1 mass ∧ Continuous massd ∧
      Continuous energy ∧ Continuous test ∧
      (∀ t, HasDerivAt mass (massd t) t) ∧
      (∀ n, ContDiff ℝ 1 (massn n) ∧ Continuous (massdn n) ∧
        Continuous (energyn n) ∧ Continuous (testn n) ∧ Continuous (residual n)) ∧
      (∀ n t, HasDerivAt (massn n) (massdn n t) t) ∧
      (∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn massn mass atTop T ∧
        TendstoUniformlyOn massdn massd atTop T ∧
        TendstoUniformlyOn energyn energy atTop T ∧
        TendstoUniformlyOn testn test atTop T ∧
        TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T) ∧
      (∀ n x, tsupport (fun t => z n t x) ⊆ tsupport φ ∧
        tsupport (fun t => zp n t x) ⊆ tsupport φ) ∧
      ∀ s t : ℝ,
        IntervalIntegrable mass volume s t ∧
        IntervalIntegrable massd volume s t ∧
        IntervalIntegrable energy volume s t ∧
        IntervalIntegrable test volume s t ∧
        (∀ n,
          IntervalIntegrable (massn n) volume s t ∧
          IntervalIntegrable (massdn n) volume s t ∧
          IntervalIntegrable (energyn n) volume s t ∧
          IntervalIntegrable (testn n) volume s t ∧
          IntervalIntegrable (residual n) volume s t ∧
          IntegrableOn (fun τ => |residual n τ|) (Icc s t) (volume : Measure ℝ)) ∧
        (∀ n, (∫ τ in s..t, massdn n τ) = massn n t - massn n s) ∧
        ((∫ τ in s..t, massd τ) = mass t - mass s) ∧
        (mass t - mass s + (∫ τ in s..t, energy τ) -
          (∫ τ in s..t, test τ) = 0) ∧
        (∀ n, (∫ τ in s..t, residual n τ) = massn n t - massn n s +
          (∫ τ in s..t, energyn n τ) - (∫ τ in s..t, testn n τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massn n τ) atTop
          (𝓝 (∫ τ in s..t, mass τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massdn n τ) atTop
          (𝓝 (∫ τ in s..t, massd τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, energyn n τ) atTop
          (𝓝 (∫ τ in s..t, energy τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, testn n τ) atTop
          (𝓝 (∫ τ in s..t, test τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, residual n τ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ τ in Icc s t, |residual n τ| ∂(volume : Measure ℝ))
          atTop (𝓝 0) ∧
        (tsupport φ ⊆ Ioo s t →
          mass s = 0 ∧ mass t = 0 ∧
          (∫ τ in s..t, energy τ) = (∫ τ in s..t, test τ) ∧
          (∀ n, massn n s = 0 ∧ massn n t = 0) ∧
          Tendsto (fun n => (∫ τ in s..t, energyn n τ) -
            (∫ τ in s..t, testn n τ)) atTop (𝓝 0))
    ) ∧
    (let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ (T : NNReal) (f : K),
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       let u : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
       let proj : ∀ n, Q →L[ℝ] P n := fun n =>
         scalarRelativeCountableProjection g D v hv n
       let S : ℕ → Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
       let c : ∀ n, Lp (P n) 2 ν := fun n => (proj n).compLp u
       let un : ℕ → Lp Q 2 ν := fun n => (S n).compLp u
       let q : ∀ n, ℝ → P n := fun n s => proj n (u s)
       let w : ℕ → ℝ → M → ℝ := fun n s => J n (q n s)
       let massn : ℕ → ℝ → ℝ := fun n s => ∫ x, (w n s x) ^ 2 ∂μ
       let energyn : ℕ → ℝ → ℝ := fun n s =>
         ∫ x, g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x) ∂μ
       (∀ᵐ s ∂ν, F (u s) = Z (Real.toNNReal s) f) ∧
       (∀ n, StronglyMeasurable (q n) ∧ MemLp (q n) 2 ν ∧
         (∀ x, StronglyMeasurable (fun s => w n s x))) ∧
       (∀ n, ∀ᵐ s ∂ν, c n s = q n s ∧ un n s = (q n s : Q)) ∧
       (∀ n s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n s) ∧
         HasCompactSupport (w n s) ∧
         tsupport (w n s) ⊆ scalarRelativeTimeCompactSupport v n ∧
         tsupport (w n s) ⊆ D ∧
         MemLp (w n s) 2 μ ∧
         Integrable (fun x => (w n s x) ^ 2) μ ∧
         Integrable (fun x =>
           g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x)) μ) ∧
       (∀ n s, scalarRelativeCompactLift g D (w n s)
         (hJ n (q n s)).1 (hJ n (q n s)).2.1 (hJ n (q n s)).2.2 = (q n s : Q)) ∧
       (∀ n s, j (q n s : Q) = (hmem n (q n s)).toLp (w n s)) ∧
       (∀ n s, massn n s = ‖j (q n s : Q)‖ ^ 2 ∧
         energyn n s = scalarMinimalEnergy g (q n s : Q) (q n s : Q) ∧
         massn n s + energyn n s = ‖(q n s : Q)‖ ^ 2 ∧
         0 ≤ massn n s ∧ 0 ≤ energyn n s) ∧
       (∀ n, Integrable (massn n) ν ∧ Integrable (energyn n) ν ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) = ‖un n‖ ^ 2 ∧
         ‖un n‖ ≤ ‖u‖ ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) ≤
           ((T : ℝ) + 1 / 2) * ‖f‖ ^ 2) ∧
       Tendsto un atTop (𝓝 u) ∧
       Tendsto (fun n => j.compLp (un n)) atTop (𝓝 (j.compLp u)) ∧
       Tendsto (fun n => F.compLp (un n)) atTop (𝓝 (F.compLp u)) ∧
       Tendsto (fun n => ∫ s, ‖(q n s : Q) - u s‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
       Integrable (fun s => ‖Z (Real.toNNReal s) f‖ ^ 2) ν ∧
       Integrable (fun s => scalarMinimalEnergy g (u s) (u s)) ν ∧
       Tendsto (fun n => ∫ s, massn n s ∂ν) atTop
         (𝓝 (∫ s, ‖Z (Real.toNNReal s) f‖ ^ 2 ∂ν)) ∧
       Tendsto (fun n => ∫ s, energyn n s ∂ν) atTop
         (𝓝 (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν)) ∧
       (‖Z T f‖ ^ 2 + 2 * (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν) = ‖f‖ ^ 2) ∧
       (∀ b : Q, F b = f → ∀ᵐ s ∂ν,
         u s = scalarRelativeEvolution g D (Real.toNNReal s) b) ∧
       (∀ u' : Lp Q 2 ν, (∀ᵐ s ∂ν, F (u' s) = Z (Real.toNNReal s) f) → u' = u) ∧
       (T = 0 → u = 0 ∧ ∀ n, un n = 0 ∧
         (∫ s, massn n s ∂ν) = 0 ∧ (∫ s, energyn n s ∂ν) = 0)
    ) ∧
    (let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ (T : NNReal),
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       ∀ (u du : Lp Q 2 ν), ScalarRelativeTimePrimitiveZeroPair g D T u du →
       let U : ℝ → Q := fun t => ∫ s in (0 : ℝ)..t, du s
       ContinuousOn U (Icc (0 : ℝ) (T : ℝ)) ∧ U 0 = 0 ∧ U T = 0 ∧
       ∃ (α : ∀ n, ℝ → P n)
         (_ : ∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
           tsupport (α n) ⊆ Ioo (0 : ℝ) (T : ℝ)),
         let β : ℕ → ℝ → Q := fun n t => (α n t : Q)
         let βd : ℕ → ℝ → Q := fun n t => ((deriv (α n) t : P n) : Q)
         let w : ℕ → ℝ → M → ℝ := fun n t => J n (α n t)
         let wd : ℕ → ℝ → M → ℝ := fun n t => J n (deriv (α n) t)
         ∃ (hm : ∀ n, MemLp (β n) 2 ν) (hmd : ∀ n, MemLp (βd n) 2 ν),
           let an : ℕ → Lp Q 2 ν := fun n => (hm n).toLp (β n)
           let adn : ℕ → Lp Q 2 ν := fun n => (hmd n).toLp (βd n)
           (∀ t, α 0 t = 0) ∧
           (∀ n, ContDiff ℝ 1 (β n) ∧
             (∀ t, HasDerivAt (β n) (βd n t) t ∧ deriv (β n) t = βd n t) ∧
             β n 0 = 0 ∧ β n T = 0 ∧ βd n 0 = 0 ∧ βd n T = 0 ∧
             HasCompactSupport (β n) ∧ tsupport (β n) ⊆ Ioo (0 : ℝ) (T : ℝ)) ∧
           (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
             (∀ t, HasDerivAt (fun s => w n s x) (wd n t x) t) ∧
             HasCompactSupport (fun t => w n t x) ∧
             tsupport (fun t => w n t x) ⊆ Ioo (0 : ℝ) (T : ℝ) ∧
             tsupport (fun t => wd n t x) ⊆ Ioo (0 : ℝ) (T : ℝ)) ∧
           (∀ n t,
             ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n t) ∧ HasCompactSupport (w n t) ∧
             tsupport (w n t) ⊆ scalarRelativeTimeCompactSupport v n ∧
             ContMDiff I 𝓘(ℝ, ℝ) ∞ (wd n t) ∧ HasCompactSupport (wd n t) ∧
             tsupport (wd n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
           (∀ n t,
             j (β n t) = (hmem n (α n t)).toLp (w n t) ∧
             j (βd n t) = (hmem n (deriv (α n) t)).toLp (wd n t)) ∧
           (∀ n t,
             scalarRelativeCompactLift g D (w n t) (hJ n (α n t)).1
               (hJ n (α n t)).2.1 (hJ n (α n t)).2.2 = β n t ∧
             scalarRelativeCompactLift g D (wd n t) (hJ n (deriv (α n) t)).1
               (hJ n (deriv (α n) t)).2.1 (hJ n (deriv (α n) t)).2.2 = βd n t) ∧
           Tendsto an atTop (𝓝 u) ∧ Tendsto adn atTop (𝓝 du) ∧
           Tendsto (fun n => ‖an n - u‖ + ‖adn n - du‖) atTop (𝓝 0) ∧
           TendstoUniformlyOn β U atTop (Icc (0 : ℝ) (T : ℝ)) ∧
           Tendsto (fun n => j.compLp (an n)) atTop (𝓝 (j.compLp u)) ∧
           Tendsto (fun n => j.compLp (adn n)) atTop (𝓝 (j.compLp du)) ∧
           Tendsto (fun n => ∫ t, ∫ x,
             g.inner x (gradFun g (w n t) x) (gradFun g (w n t) x) ∂μ ∂ν)
             atTop (𝓝 (∫ t, scalarMinimalEnergy g (u t) (u t) ∂ν)) ∧
           (T = 0 → u = 0 ∧ du = 0 ∧ ∀ n t, α n t = 0) ∧
           ∀ f : K,
             let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
             let qf : ∀ n, ℝ → P n := fun n t =>
               scalarRelativeCountableProjection g D v hv n (uf t)
             let wf : ℕ → ℝ → M → ℝ := fun n t => J n (qf n t)
             let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * w n t x ∂μ
             let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * wd n t x ∂μ
             let energyn : ℕ → ℝ → ℝ := fun n t => ∫ x,
               g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x) ∂μ
             (∀ n t, Integrable (fun x => wf n t x * w n t x) μ ∧
               Integrable (fun x => wf n t x * wd n t x) μ ∧
               Integrable (fun x =>
                 g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x)) μ) ∧
             (∀ n t, massn n t = ⟪F (qf n t : Q), F (β n t)⟫_ℝ ∧
               testn n t = ⟪F (qf n t : Q), F (βd n t)⟫_ℝ ∧
               energyn n t = scalarMinimalEnergy g (qf n t : Q) (β n t)) ∧
             (∀ n, Integrable (massn n) ν ∧ Integrable (testn n) ν ∧
               Integrable (energyn n) ν) ∧
             Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ) ν ∧
             Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
             Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
             Tendsto (fun n => ∫ t, massn n t ∂ν) atTop
               (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ ∂ν)) ∧
             Tendsto (fun n => ∫ t, testn n t ∂ν) atTop
               (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν)) ∧
             Tendsto (fun n => ∫ t, energyn n t ∂ν) atTop
               (𝓝 (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν)) ∧
             (∀ n,
               Integrable (fun t =>
                 ⟪Z (Real.toNNReal t) f, F (βd n t)⟫_ℝ) ν ∧
               Integrable (fun t => scalarMinimalEnergy g (uf t) (β n t)) ν ∧
               (∫ t, ⟪Z (Real.toNNReal t) f, F (βd n t)⟫_ℝ ∂ν) =
                 ∫ t, scalarMinimalEnergy g (uf t) (β n t) ∂ν) ∧
             ((∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) =
               ∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν) ∧
             Tendsto (fun n => ∫ t, testn n t - energyn n t ∂ν)
               atTop (𝓝 0))


/-- The named relative scalar evolution satisfies the intrinsic primitive-zero weak law
on the existing native H¹-valued L² time classes. -/
theorem scalarRelativePrimitiveZeroWeakIdentity
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativePrimitiveZeroWeakIdentityFullProp g D := by
  intro T ν u du hpair f
  obtain ⟨v, hv, _, _, _, _, J, hJ, hmem, _, _, _, _, _, _, _, _, _, htime⟩ :=
    exists_dense_scalarRelativeSupportedBochnerTimeTests g D
  obtain ⟨_, _, _, α, _, hm, hmd, _, hβ, _, _, _, _, ha, had, _⟩ := htime T u du hpair
  exact weak_identity_of_tests g D T u du
    (fun n t => (α n t : scalarRelativeFormDomain g D))
    (fun n t => ((deriv (α n) t : scalarRelativeCountableSpan g D v hv n) :
      scalarRelativeFormDomain g D))
    (fun n => (hβ n).1) (fun n t => ((hβ n).2.1 t).1) hm hmd
    (fun n => (hβ n).2.2.1) (fun n => (hβ n).2.2.2.1) ha had f

/-- One existing supported family retains the complete approximation suite and adds
the exact finite native weak balances and the limit of the physical residual. -/
theorem exists_dense_scalarRelativePrimitiveZeroWeakTests
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativePrimitiveZeroWeakTestsJointFullProp g D := by
  obtain ⟨v, hv, hd, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hrate, hflow, htime⟩ := exists_dense_scalarRelativeSupportedBochnerTimeTests g D
  refine ⟨v, hv, hd, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hrate, hflow, ?_⟩
  intro K F Z T ν u du hpair
  obtain ⟨hU, hU0, hUT, α, hα, hm, hmd, h0, hβ, hraw, hspace, hj, hlift,
    ha, had, hsum, huniform, hju, hjdu, hE, hzero, hmix⟩ := htime T u du hpair
  let Q := scalarRelativeFormDomain g D
  let β : ℕ → ℝ → Q := fun n t => (α n t : Q)
  let βd : ℕ → ℝ → Q := fun n t => ((deriv (α n) t : scalarRelativeCountableSpan g D v hv n) : Q)
  refine ⟨hU, hU0, hUT, α, hα, hm, hmd, h0, hβ, hraw, hspace, hj, hlift,
    ha, had, hsum, huniform, hju, hjdu, hE, hzero, ?_⟩
  intro f
  have hweak := weak_identity_of_tests g D T u du β βd
    (fun n => (hβ n).1) (fun n t => ((hβ n).2.1 t).1) hm hmd
    (fun n => (hβ n).2.2.1) (fun n => (hβ n).2.2.2.1) ha had f
  have hfinite n := rough_c1_balance g D T f (β n) (βd n) (hβ n).1
    (fun t => ((hβ n).2.1 t).1) (hm n) (hmd n) (hβ n).2.2.1 (hβ n).2.2.2.1
  obtain ⟨hspatial, hphysical, hi, hiM, hiT, hiE, hlimM, hlimT, hlimE⟩ := hmix f
  refine ⟨hspatial, hphysical, hi, hiM, hiT, hiE, hlimM, hlimT, hlimE,
    hfinite, hweak.2.2, ?_⟩
  have hlim := hlimT.sub hlimE
  rw [hweak.2.2, sub_self] at hlim
  have hid n := integral_sub (hi n).2.1 (hi n).2.2
  apply hlim.congr'
  exact Eventually.of_forall fun n => (hid n).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
