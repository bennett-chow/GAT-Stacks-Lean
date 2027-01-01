/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSplittingActionProof
import RicciFlow.Bamler.Structure.PastSliceActionChartGenProof
import RicciFlow.Bamler.Structure.PastSplittingActionGenSplit
import RicciFlow.Bamler.Structure.LaneAClosuresNov30
import RicciFlow.Bamler.Structure.CentredLimitWindowLinesFromSplitting
import RicciFlow.Bamler.Structure.CentredPastTiedLimitGenProof

/-! # (S3′) assembled; (S3′-a-Gen) ported; (S3′-Gen) proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, the spacetime clause line 5343).

## `n = 4`

* `pastSplittingAction'`: (S3′) `PastSplittingActionStatement'`, by
  `pastSplittingAction'_of_children` over the four proved children `pastSliceActionCore'`,
  `pastSliceActionContinuity'`, `pastSliceActionChart'`, `pastChartTimeConst'`.
* One level up: `centredLimitSpacetimeSplitting_of_tiedLines'` (the frozen
  `CentredLimitSpacetimeSplittingStatement` over (S2′) and the Theorem 15.50 premises, with
  (S1′) `centredPastTiedLimit'` and (S3′) discharged) and
  `centredLimitWindowGradientLines'_of_tiedLines` ((α2a′) over the same, with
  `calibratedLineIntegralCurve`).

## General `k`

* `parallelGradientRadialActionGen`: the port (`Fin 2 ↦ Fin k`) of
  `parallelGradientRadialAction`.
* `pastSliceActionCoreGen'`: (S3′-a-Gen) `PastSliceActionCoreStatementGen'`, the port of
  `pastSliceActionCore'_of_children` over `pastSliceGradientCompleteGen` (J188),
  `parallelGradientRadialActionGen` and the dimension-free `integralCurveLocalPull`. For `k = 0`
  the action is the identity (`pastSliceActionCoreGen_fin_zero`); for `k ≥ 1` slice manifolds of
  dimension `0` are empty at times `< -1/2` (`pastSliceManifoldGen_dim_ne_zero`).
* `pastSplittingActionGen'`: (S3′-Gen) `PastSplittingActionStatementGen'`, over the proved
  (a), (b) `pastSliceActionContinuityGen'`, (c) `pastSliceActionChartGen'`.
* `centredLimitWindowGradientLinesGen'_of_tiedLines`: (α2a′-Gen) over (W-Gen) and (S2′-Gen).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
  (gradientFun inner_gradientFun gradientFun_contMDiffAt gradientFun_localPull)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## `n = 4`: (S3′) assembled, and one level up -/

/-- **(S3′), proved**: the past slice action of Theorem 15.50 (line 5343), over the four proved
children. -/
theorem pastSplittingAction' : PastSplittingActionStatement'.{u} :=
  pastSplittingAction'_of_children pastSliceActionCore' pastSliceActionContinuity'
    pastSliceActionChart' pastChartTimeConst'

section Up

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The past spacetime splitting over (S2′)** and the Theorem 15.50 premises (iv), (v), with
(S1′) `centredPastTiedLimit'` and (S3′) `pastSplittingAction'` discharged. -/
theorem centredLimitSpacetimeSplitting_of_tiedLines'
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (hKer : Thm1550KernelIdentityStatement.{u} E 2)
    (h2 : CentredPastTiedLinesStatement'.{u} E) :
    CentredLimitSpacetimeSplittingStatement.{u} E :=
  centredLimitSpacetimeSplitting_of_children' hComp hKer centredPastTiedLimit' h2
    pastSplittingAction'

/-- **(α2a′) over (S2′)** and the Theorem 15.50 premises (iv), (v): the spacetime splitting of
`centredLimitSpacetimeSplitting_of_tiedLines'` and the proved `calibratedLineIntegralCurve`. -/
theorem centredLimitWindowGradientLines'_of_tiedLines
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (hKer : Thm1550KernelIdentityStatement.{u} E 2)
    (h2 : CentredPastTiedLinesStatement'.{u} E) :
    CentredLimitWindowGradientLinesStatement'.{u} E :=
  centredLimitWindowGradientLines'_of_spacetimeSplitting
    (centredLimitSpacetimeSplitting_of_tiedLines' hComp hKer h2) calibratedLineIntegralCurve

end Up

/-! ## General `k`: vocabulary -/

section VocabularyGen

/-- **An `ℝᵏ`-action by parallel gradients, with radial integral curves** (port of
`IsParallelGradientRadialAction`, `Fin 2 ↦ Fin k`). -/
structure IsParallelGradientRadialActionGen {d k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin k → M → ℝ)
    (Φ : M → EuclideanSpace ℝ (Fin k) → M) : Prop where
  /-- The action law at `0`. -/
  zero : ∀ x, Φ x 0 = x
  /-- The action law. -/
  add : ∀ x v w, Φ (Φ x v) w = Φ x (v + w)
  /-- `yₐ ∘ Φ(·, v) = yₐ + vₐ`. -/
  shift : ∀ x v a, yS a (Φ x v) = yS a x + v a
  /-- Unit speed: `d_g(x, Φ(x, v)) ≤ |v|`. -/
  dist_le : ∀ x v, riemannianEDistOf g x (Φ x v) ≤ ENNReal.ofReal ‖v‖
  /-- The radial curves are integral curves of `Σₐ vₐ ∇yₐ`. -/
  integralCurve : ∀ x v, IsMIntegralCurve (fun s : ℝ => Φ x (s • v))
    (fun p => ∑ a, v a • gradientFun g (yS a) p)

variable {I : Set ℝ}

/-- **The chosen action on the slice manifold `(t, n)`, `k` coordinates** (port of
`pastSliceFlow`). -/
def pastSliceFlowGen (F : MetricFlow.{u} I) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ) (t : ℝ)
    (n : ℕ) : SliceManifold F t n → EuclideanSpace ℝ (Fin k) → SliceManifold F t n :=
  open Classical in
  if h : ∃ Φ, IsParallelGradientRadialActionGen (SliceManifold.metric F t n)
      (pastSliceCoordGen F yinf t n) Φ then h.choose else fun z _ => z

/-- **The slice action, `k` coordinates** (port of `pastSliceActionOf`): at a point `x` of `X_t`
lying on a slice manifold, the chosen action of that slice manifold; the identity elsewhere. -/
def pastSliceActionOfGen (F : MetricFlow.{u} I) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ)
    (t : I) (v : EuclideanSpace ℝ (Fin k)) (x : F.Slice t) : F.Slice t :=
  open Classical in
  if h : ∃ (n : ℕ) (z : SliceManifold F t n), ((z : F.regularPart) : F.SpaceTime) = ⟨t, x⟩ then
    SliceManifold.toSlice t.2 (pastSliceFlowGen F yinf t h.choose h.choose_spec.choose v)
  else x

end VocabularyGen

/-- **Child (a-ii-Gen, generic): complete parallel orthonormal gradients generate an `ℝᵏ`-action
with radial integral curves** (port of `ParallelGradientRadialActionStatement`,
`Fin 2 ↦ Fin k`). -/
def ParallelGradientRadialActionStatementGen : Prop :=
  ∀ (d k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    (∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (yS a) x = 0) →
    (∀ a x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (gradientFun g (yS a))) →
    ∃ Φ : M → EuclideanSpace ℝ (Fin k) → M, IsParallelGradientRadialActionGen g yS Φ

/-- **Child (a-ii-Gen), proved** (port of `parallelGradientRadialAction`). -/
theorem parallelGradientRadialActionGen : ParallelGradientRadialActionStatementGen.{u} := by
  intro d k _ M _ _ _ _ g yS hyS horth hpar hcomp
  set X : Fin k → (x : M) → TangentSpace (𝓡 d) x := fun a x => gradientFun g (yS a) x with hX
  have hXs : ∀ a, ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun x => (⟨x, X a x⟩ : TangentBundle (𝓡 d) M)) :=
    fun a x => gradientFun_contMDiffAt g ((hyS a).contMDiffAt)
  have hLC : ∀ a (y : M) (v : TangentSpace (𝓡 d) y),
      (LeviCivita (I := 𝓡 d) g) (X a) y v = 0 :=
    fun a y v => ParallelRadialGen.leviCivita_gradient_eq_zero g (hyS a) (hpar a y) v
  have hbr : ∀ a b (x : M), VectorField.mlieBracket (𝓡 d) (X a) (X b) x = 0 := by
    intro a b x
    have hA : MDiffAt (T% (X a)) x := ((hXs a) x).mdifferentiableAt (by simp)
    have hB : MDiffAt (T% (X b)) x := ((hXs b) x).mdifferentiableAt (by simp)
    rw [← (CovariantDerivative.torsion_eq_zero_iff (LeviCivita (I := 𝓡 d) g)).mp
      (LeviCivita_torsion_eq_zero (I := 𝓡 d) g) hA hB, hLC, hLC, sub_zero]
  obtain ⟨Φ₀, h0, -, hadd, hsm, hderiv⟩ :=
    RicciFlow.Analysis.Manifold.FlowPreservesFieldProof.commutingFlowAction
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (𝓡 d) M (Fin k) X univ isOpen_univ
      hXs (fun a b x _ => hbr a b x)
      (fun a x _ => by
        obtain ⟨γ, hγ0, hγ⟩ := hcomp a x
        exact ⟨γ, hγ0, hγ, fun _ => trivial⟩)
  set e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ) with he
  have hea : ∀ (v : EuclideanSpace ℝ (Fin k)) a, e v a = v a := fun _ _ => rfl
  have hΦ₀s : ContMDiff ((𝓡 d).prod 𝓘(ℝ, Fin k → ℝ)) (𝓡 d) ∞
      (fun p : M × (Fin k → ℝ) => Φ₀ p.1 p.2) := by
    rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact hsm
  have hΦs : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (𝓡 d) ∞
      (fun p : M × EuclideanSpace ℝ (Fin k) => Φ₀ p.1 (e p.2)) :=
    hΦ₀s.comp (contMDiff_fst.prodMk (e.contDiff.contMDiff.comp contMDiff_snd))
  have hinS : ∀ (p : M) b (c : EuclideanSpace ℝ (Fin k)),
      g.inner p (X b p) (∑ a, c a • X a p) = c b := by
    intro p b c
    simp only [map_sum, map_smul, smul_eq_mul, hX, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hdy : ∀ a (p : M) (w : TangentSpace (𝓡 d) p),
      mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (yS a) p w = g.inner p (X a p) w :=
    fun a p w => (inner_gradientFun g (yS a) p w).symm
  have hnormS : ∀ (p : M) (c : EuclideanSpace ℝ (Fin k)),
      g.inner p (∑ a, c a • X a p) (∑ a, c a • X a p) = ‖c‖ ^ 2 := by
    intro p c
    have hlin : ∀ w : TangentSpace (𝓡 d) p,
        g.inner p w (∑ a, c a • X a p) = ∑ a, c a * g.inner p w (X a p) := fun w => by
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hlin, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [g.symm, hinS, Real.norm_eq_abs, sq_abs, sq]
  -- the radial curves `τ ↦ Φ(x, τ v)`
  have hrad : ∀ (x : M) (v : EuclideanSpace ℝ (Fin k)) (τ : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun τ : ℝ => Φ₀ x (e (τ • v))) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, v a • X a (Φ₀ x (e (τ • v))))) := by
    intro x v τ
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin k → ℝ) (fun τ : ℝ => e (τ • v)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (e v)) := by
      refine hasMFDerivAt_iff_hasFDerivAt.2 ((e.hasFDerivAt.comp τ
        ((hasDerivAt_id' τ).smul_const v).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext_ring ?_))
      simp only [one_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe]
      exact (one_smul ℝ (e v)).symm
    have hΦx : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) (𝓡 d) (Φ₀ x) (e (τ • v)) :=
      ((hΦ₀s.comp (contMDiff_const.prodMk contMDiff_id)) (e (τ • v))).mdifferentiableAt
        (by simp)
    refine (hΦx.hasMFDerivAt.comp τ hc).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓡 d) (Φ₀ x) (e (τ • v)) ((1 : ℝ) • e v) =
      (1 : ℝ) • ∑ a, v a • X a (Φ₀ x (e (τ • v)))
    rw [one_smul, one_smul, hderiv x (mem_univ x)]
    exact Finset.sum_congr rfl fun i _ => by rw [hea]
  -- `yₐ(Φ(x, v)) = yₐ(x) + vₐ`
  have hshift : ∀ x (v : EuclideanSpace ℝ (Fin k)) a, yS a (Φ₀ x (e v)) = yS a x + v a := by
    intro x v a
    have hf : ∀ t, HasDerivAt (fun t : ℝ => yS a (Φ₀ x (e (t • v)))) (v a) t := by
      intro t
      have hya := (((hyS a) (Φ₀ x (e (t • v)))).mdifferentiableAt (by simp)).hasMFDerivAt
      have h := hya.comp t (hrad x v t)
      refine (hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      change mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (yS a) (Φ₀ x (e (t • v)))
        ((1 : ℝ) • ∑ b, v b • X b (Φ₀ x (e (t • v)))) = (1 : ℝ) • v a
      rw [one_smul, one_smul, hdy, hinS]
    have hk : ∀ t, HasDerivAt (fun t : ℝ => yS a (Φ₀ x (e (t • v))) - t * v a) 0 t := by
      intro t
      have h := (hf t).sub ((hasDerivAt_id' t).mul_const (v a))
      rwa [one_mul, sub_self] at h
    have h10 := is_const_of_deriv_eq_zero (fun t => (hk t).differentiableAt)
      (fun t => (hk t).deriv) 1 0
    simp only [one_smul, zero_smul, map_zero, h0 x (mem_univ x), one_mul, zero_mul,
      sub_zero] at h10
    linarith
  refine ⟨fun x v => Φ₀ x (e v), ⟨fun x => ?_, fun x v w => ?_, hshift, fun x v => ?_,
    fun x v s => hrad x v s⟩⟩
  · rw [map_zero]
    exact h0 x (mem_univ x)
  · rw [hadd x (mem_univ x), map_add]
  · -- `d(x, Φ(x, v)) ≤ |v|` along the curve `t ↦ Φ(x, t v)` of speed `|v|`
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (fun t : ℝ => Φ₀ x (e (t • v))) :=
      hΦs.comp (contMDiff_const.prodMk (contDiff_id.smul (contDiff_const (c := v))).contMDiff)
    have hspeed : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => Φ₀ x (e (t • v))) t 1 =
        ∑ a, v a • X a (Φ₀ x (e (t • v))) := by
      intro t
      rw [(hrad x v t).mfderiv]
      exact one_smul ℝ _
    have hle := GradientFlowBall.riemannianEDistOf_le_of_speed_le g zero_le_one
      (hγ.contMDiffOn.of_le (by simp)) (C := ‖v‖) (fun t _ => by
        beta_reduce
        rw [hspeed, hnormS, Real.sqrt_sq (norm_nonneg v)])
    simpa [h0 x (mem_univ x)] using hle

/-! ## General `k`: the assembly -/

section AssemblyGen

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The slice action through any representative**, `k` coordinates (port of
`pastSliceActionOf_spec`). -/
theorem pastSliceActionOfGen_spec {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ) (t : I) {n : ℕ}
    (z : SliceManifold F t n) {x : F.Slice t}
    (hz : ((z : F.regularPart) : F.SpaceTime) = ⟨t, x⟩) (v : EuclideanSpace ℝ (Fin k)) :
    (⟨t, pastSliceActionOfGen F yinf t v x⟩ : F.SpaceTime) =
      ((pastSliceFlowGen F yinf t n z v : F.regularPart) : F.SpaceTime) := by
  have key : ∀ (n' : ℕ) (z' : SliceManifold F t n'),
      ((z' : F.regularPart) : F.SpaceTime) = ⟨t, x⟩ →
      (⟨t, SliceManifold.toSlice t.2 (pastSliceFlowGen F yinf t n' z' v)⟩ : F.SpaceTime) =
        ((pastSliceFlowGen F yinf t n z v : F.regularPart) : F.SpaceTime) := by
    intro n' z' hz'
    obtain ⟨φ, h, a, ha⟩ := z'.exists_eq_toSliceManifold
    have hφ : φ.toSpaceTime (a, ⟨t, h.1.1⟩) = ((z : F.regularPart) : F.SpaceTime) := by
      rw [hz, ← hz', ← ha]
      rfl
    have hn : n' = n := h.2.symm.trans (z.dim_eq_of_toSpaceTime_eq φ h.1.1 hφ)
    subst hn
    have hzz : z' = z := SliceManifold.ext (Subtype.ext (hz'.trans hz.symm))
    subst hzz
    exact SliceManifold.mk_toSlice t.2 _
  have hex : ∃ (n' : ℕ) (z' : SliceManifold F t n'),
      ((z' : F.regularPart) : F.SpaceTime) = ⟨t, x⟩ := ⟨n, z, hz⟩
  unfold pastSliceActionOfGen
  rw [dite_eq_left hex]
  exact key _ _ hex.choose_spec.choose_spec

/-- The point form of `pastSliceActionOfGen_spec`. -/
theorem pastSliceActionPointGen_eq_flow {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ)
    {x : F.SpaceTime} {n : ℕ} (z : SliceManifold F x.time n)
    (hz : ((z : F.regularPart) : F.SpaceTime) = x) (v : EuclideanSpace ℝ (Fin k)) :
    pastSliceActionPointGen (pastSliceActionOfGen F yinf) v x =
      ((pastSliceFlowGen F yinf x.time n z v : F.regularPart) : F.SpaceTime) :=
  pastSliceActionOfGen_spec yinf x.time z hz v

/-- The slice point of the slice action is `toSlice` of the chosen action. -/
theorem pastSliceActionOfGen_eq_toSlice {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ)
    {x : F.SpaceTime} {n : ℕ} (z : SliceManifold F x.time n)
    (hz : ((z : F.regularPart) : F.SpaceTime) = x) (v : EuclideanSpace ℝ (Fin k)) :
    pastSliceActionOfGen F yinf x.time v x.point =
      SliceManifold.toSlice x.time.2 (pastSliceFlowGen F yinf x.time n z v) :=
  ((SliceManifold.toSlice_eq_iff x.time.2 _ _).2
    (pastSliceActionPointGen_eq_flow yinf z hz v).symm).symm

/-- **(S3′-a-Gen) at `k = 0`**: the identity is a slice action (the field is the empty sum). -/
theorem pastSliceActionCoreGen_fin_zero (yinf : Fin 0 → F.SpaceTime → ℝ) :
    PastSliceActionCoreGen F yinf (fun _ _ x => x) where
  regular x hx _ := hx.1
  zero _ _ := rfl
  add _ _ _ _ := rfl
  lipschitz _ _ := LipschitzWith.const' _
  shift _ _ _ a := a.elim0
  integralCurve c τ hτ _ b v :=
    ⟨fun _ => b, rfl,
      (isMIntegralCurve_const (by simp [pastChartSliceFieldGen])).isMIntegralCurveAt 0,
      Filter.Eventually.of_forall fun _ => rfl⟩

end AssemblyGen

/-- **The chosen slice action has `IsParallelGradientRadialActionGen`** at times `< -1/2` in
dimension `n ≠ 0` (port of `pastSliceFlow_spec`). -/
theorem pastSliceFlowGen_spec (hA : PastSliceGradientCompleteStatementGen'.{u})
    (hB : ParallelGradientRadialActionStatementGen.{u}) {k : ℕ}
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0} (hconc : R.flow.IsHConcentrated H)
    (htimes : R.times = Iic 0) (yinf : Fin k → R.flow.SpaceTime → ℝ)
    (hids : PastChartIdentitiesGen' R.flow yinf)
    (hcont : ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow))
    (hlines : PastSliceLinesGen R.flow yinf) {t : ℝ} (ht : t < -1 / 2) {n : ℕ} (hn : n ≠ 0) :
    IsParallelGradientRadialActionGen (SliceManifold.metric R.flow t n)
      (pastSliceCoordGen R.flow yinf t n) (pastSliceFlowGen R.flow yinf t n) := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨hI, hIn, hIt⟩ := past_times_props htimes ht
  obtain ⟨hsm, horth, hpar⟩ := pastSliceCoordGen_identities hI hIn hids ht hIt n
  have hex := hB n k (SliceManifold R.flow t n) (SliceManifold.metric R.flow t n)
    (pastSliceCoordGen R.flow yinf t n) hsm horth hpar
    (hA k R hconc htimes yinf hids hcont hlines t ht n hn)
  unfold pastSliceFlowGen
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- **(S3′-a-Gen) over its three children** (port of `pastSliceActionCore'_of_children`). -/
theorem pastSliceActionCoreGen'_of_children (hA : PastSliceGradientCompleteStatementGen'.{u})
    (hB : ParallelGradientRadialActionStatementGen.{u})
    (hC : IntegralCurveLocalPullStatement.{u}) : PastSliceActionCoreStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ _ x => x, pastSliceActionCoreGen_fin_zero yinf⟩
  have hspec := fun {t : ℝ} (ht : t < -1 / 2) {n : ℕ} (hn : n ≠ 0) =>
    pastSliceFlowGen_spec hA hB R hconc htimes yinf hids hcont hlines ht hn
  refine ⟨pastSliceActionOfGen R.flow yinf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- regular
    intro x hx v
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    rw [pastSliceActionPointGen_eq_flow yinf z hz v]
    exact (pastSliceFlowGen R.flow yinf x.time n z v : R.flow.regularPart).2
  · -- zero
    intro x hx
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    have hn := pastSliceManifoldGen_dim_ne_zero hids hk hx.2 z
    rw [pastSliceActionOfGen_eq_toSlice yinf z hz, (hspec hx.2 hn).zero]
    exact (SliceManifold.toSlice_eq_iff x.time.2 z x.point).2 hz
  · -- add
    intro x hx v w
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    have hn := pastSliceManifoldGen_dim_ne_zero hids hk hx.2 z
    set z' := pastSliceFlowGen R.flow yinf x.time n z w with hz'
    have hz'x : ((z' : R.flow.regularPart) : R.flow.SpaceTime) =
        ⟨x.time, pastSliceActionOfGen R.flow yinf x.time w x.point⟩ :=
      (pastSliceActionOfGen_spec yinf x.time z hz w).symm
    have h1 := pastSliceActionOfGen_spec yinf x.time z' hz'x v
    have h2 := pastSliceActionOfGen_spec yinf x.time z hz (v + w)
    rw [hz', (hspec hx.2 hn).add, add_comm w v, ← h2] at h1
    exact (eq_of_heq (SpaceTime.mk.inj h1).2).symm
  · -- lipschitz
    intro x hx
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    have hn := pastSliceManifoldGen_dim_ne_zero hids hk hx.2 z
    refine LipschitzWith.of_edist_le fun v w => ?_
    simp only [pastSliceActionOfGen_eq_toSlice yinf z hz]
    refine (SliceManifold.edist_toSlice_le_riemannianEDistOf x.time.2 _ _).trans ?_
    have hw : pastSliceFlowGen R.flow yinf x.time n z w = pastSliceFlowGen R.flow yinf x.time n
        (pastSliceFlowGen R.flow yinf x.time n z v) (w - v) := by
      rw [(hspec hx.2 hn).add, add_sub_cancel]
    rw [hw, edist_dist, dist_eq_norm, ← norm_neg, neg_sub]
    exact (hspec hx.2 hn).dist_le _ _
  · -- shift
    intro x hx v a
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    have hn := pastSliceManifoldGen_dim_ne_zero hids hk hx.2 z
    rw [pastSliceActionPointGen_eq_flow yinf z hz v]
    have h := (hspec hx.2 hn).shift z v a
    simp only [pastSliceCoordGen, hz] at h
    exact h
  · -- integralCurve
    intro c τ hτ hτ' b v
    set ι := c.toSliceManifold hτ rfl with hι
    have hloc := c.isLocalDiffeomorph_toSliceManifold hτ (rfl : c.dim = c.dim)
    have hn := pastSliceManifoldGen_dim_ne_zero hids hk hτ' (ι b)
    have hfl := hspec hτ' hn
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
    obtain ⟨hI, hIn, hIt⟩ := past_times_props htimes hτ'
    obtain ⟨hsm, -, -⟩ := pastSliceCoordGen_identities hI hIn hids hτ' hIt c.dim
    have hgrad : ∀ (a : Fin k) (p : c.Carrier),
        gradientFun (c.metric τ) (fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ.1⟩))) p =
          (hloc.mfderivToContinuousLinearEquiv (by simp) p).symm
            (gradientFun (SliceManifold.metric R.flow τ c.dim)
              (pastSliceCoordGen R.flow yinf τ c.dim a) (ι p)) := by
      intro a p
      have h := gradientFun_localPull (SliceManifold.metric R.flow τ c.dim) ι hloc
        (pastSliceCoordGen R.flow yinf τ c.dim a) p ((hsm a).mdifferentiableAt (by simp))
      rw [c.localPullMetric_sliceMetric hτ rfl] at h
      exact h
    have hrel : ∀ p, mfderiv (𝓡 c.dim) (𝓡 c.dim) ι p
        (pastChartSliceFieldGen R.flow yinf c hτ.1 v p) =
          ∑ a, v a • gradientFun (SliceManifold.metric R.flow τ c.dim)
            (pastSliceCoordGen R.flow yinf τ c.dim a) (ι p) := by
      intro p
      rw [← hloc.mfderivToContinuousLinearEquiv_coe (by simp) p]
      simp only [pastChartSliceFieldGen, hgrad, map_sum, map_smul, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨γ, hγ0, hγ, hev⟩ := hC c.dim c.dim c.Carrier (SliceManifold R.flow τ c.dim) ι hloc
      _ _ hrel b (fun s => pastSliceFlowGen R.flow yinf τ c.dim (ι b) (s • v))
      (by simp only [zero_smul, hfl.zero]) (hfl.integralCurve (ι b) v)
    refine ⟨γ, hγ0, hγ, hev.mono fun s hs => ?_⟩
    rw [pastSliceActionPointGen_eq_flow yinf (x := c.toSpaceTime (b, ⟨τ, hτ.1⟩)) (ι b) rfl]
    exact (congrArg (fun w : SliceManifold R.flow τ c.dim =>
      ((w : R.flow.regularPart) : R.flow.SpaceTime)) hs).symm

/-- **(S3′-a-Gen), proved**: the past slice action core with `k` coordinates. -/
theorem pastSliceActionCoreGen' : PastSliceActionCoreStatementGen'.{u} :=
  pastSliceActionCoreGen'_of_children pastSliceGradientCompleteGen
    parallelGradientRadialActionGen integralCurveLocalPull

/-- **(S3′-Gen), proved**: the past slice action of `k` complete parallel gradients, over the
four proved Gen children. -/
theorem pastSplittingActionGen' : PastSplittingActionStatementGen'.{u} :=
  pastSplittingActionGen'_of_core_continuity_chart pastSliceActionCoreGen'
    pastSliceActionContinuityGen' pastSliceActionChartGen'

section UpGen

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(α2a′-Gen) over (W-Gen) and (S2′-Gen)**, with (S3′-Gen) `pastSplittingActionGen'`
discharged. -/
theorem centredLimitWindowGradientLinesGen'_of_tiedLines {n : ℕ}
    (hW : CentredPastWindowTiedLimitStatementGen.{u} E n)
    (h2 : CentredPastTiedLinesStatementGen'.{u} E n) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_windowChildren hW h2 pastSplittingActionGen'

end UpGen

end RicciFlow.Bamler.Structure
