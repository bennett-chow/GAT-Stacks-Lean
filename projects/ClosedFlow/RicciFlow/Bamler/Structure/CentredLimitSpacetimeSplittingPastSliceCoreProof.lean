/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSliceCoreChildren
import RicciFlow.Bamler.Structure.ParallelGradientTranslationProof
import RicciFlow.Bamler.Structure.WindowLineComponentLeavesProof
import RicciFlow.Bamler.Structure.CalibratedLineIntegralCurveProof

/-! # Proofs of children of (S3′-a)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50, line 5343.
Children of `CentredLimitSpacetimeSplittingPastSliceCoreChildren.lean`.

* `pastSliceGradientComplete`: (a-i) `PastSliceGradientCompleteStatement'`. As the proof of
  (γ1b-1) `windowSliceManifoldLine` at a general time `t < -1/2` and dimension `n ≠ 0`: the
  regular line of `PastSliceLines` lies in one slice manifold (a clopen set of parameters), its
  lift is continuous, calibrated and `1`-Lipschitz for `d_{g_t}` (`d_t = d_{g_t}` locally,
  `le_ofReal_abs_of_locally_le`), so `calibratedLineIntegralCurve` makes it a gradient line.
* `parallelGradientRadialAction`: (a-ii) `ParallelGradientRadialActionStatement`. As the proof
  of (α2b) `parallelGradientTranslation`: parallel gradients commute (torsion freeness), the
  proved `commutingFlowAction` gives `Φ` with `∂ᵥΦ · b = Σ bₐ ∇yₐ`, so the radial curves are the
  integral curves of `Σ vₐ ∇yₐ`, `yₐ` grows at rate `vₐ` along them, and their speed is `|v|`.
* `integralCurveLocalPull`: (a-iii) `IntegralCurveLocalPullStatement`. With `L` the local
  inverse of `ι` at `b`, `γ = L ∘ η` near `0`; `Dι ∘ DL = id` on the source of `L` and `Dι` is
  injective, so `DL(X) = Y ∘ L`.
* `pastSliceActionCore'`: (S3′-a) `PastSliceActionCoreStatement'`, by
  `pastSliceActionCore'_of_children` over the three.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun gradientFun_contMDiffAt)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

universe u

/-- **Child (a-ii), proved**: complete parallel orthonormal gradients generate an `ℝ²`-action
with radial integral curves. -/
theorem parallelGradientRadialAction : ParallelGradientRadialActionStatement.{u} := by
  intro d _ M _ _ _ _ g yS hyS horth hpar hcomp
  set X : Fin 2 → (x : M) → TangentSpace (𝓡 d) x := fun a x => gradientFun g (yS a) x with hX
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
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (𝓡 d) M (Fin 2) X univ isOpen_univ
      hXs (fun a b x _ => hbr a b x)
      (fun a x _ => by
        obtain ⟨γ, hγ0, hγ⟩ := hcomp a x
        exact ⟨γ, hγ0, hγ, fun _ => trivial⟩)
  set e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ) with he
  have hea : ∀ (v : EuclideanSpace ℝ (Fin 2)) a, e v a = v a := fun _ _ => rfl
  have hΦ₀s : ContMDiff ((𝓡 d).prod 𝓘(ℝ, Fin 2 → ℝ)) (𝓡 d) ∞
      (fun p : M × (Fin 2 → ℝ) => Φ₀ p.1 p.2) := by
    rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact hsm
  have hΦs : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓡 d) ∞
      (fun p : M × EuclideanSpace ℝ (Fin 2) => Φ₀ p.1 (e p.2)) :=
    hΦ₀s.comp (contMDiff_fst.prodMk (e.contDiff.contMDiff.comp contMDiff_snd))
  have hinS : ∀ (p : M) b (c : EuclideanSpace ℝ (Fin 2)),
      g.inner p (X b p) (∑ a, c a • X a p) = c b := by
    intro p b c
    simp only [map_sum, map_smul, smul_eq_mul, hX, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hdy : ∀ a (p : M) (w : TangentSpace (𝓡 d) p),
      mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (yS a) p w = g.inner p (X a p) w :=
    fun a p w => (inner_gradientFun g (yS a) p w).symm
  have hnormS : ∀ (p : M) (c : EuclideanSpace ℝ (Fin 2)),
      g.inner p (∑ a, c a • X a p) (∑ a, c a • X a p) = ‖c‖ ^ 2 := by
    intro p c
    have hlin : ∀ w : TangentSpace (𝓡 d) p,
        g.inner p w (∑ a, c a • X a p) = ∑ a, c a * g.inner p w (X a p) := fun w => by
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hlin, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [g.symm, hinS, Real.norm_eq_abs, sq_abs, sq]
  -- the radial curves `τ ↦ Φ(x, τ v)`
  have hrad : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun τ : ℝ => Φ₀ x (e (τ • v))) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, v a • X a (Φ₀ x (e (τ • v))))) := by
    intro x v τ
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun τ : ℝ => e (τ • v)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (e v)) := by
      refine hasMFDerivAt_iff_hasFDerivAt.2 ((e.hasFDerivAt.comp τ
        ((hasDerivAt_id' τ).smul_const v).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext_ring ?_))
      simp only [one_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe]
      exact (one_smul ℝ (e v)).symm
    have hΦx : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) (𝓡 d) (Φ₀ x) (e (τ • v)) :=
      ((hΦ₀s.comp (contMDiff_const.prodMk contMDiff_id)) (e (τ • v))).mdifferentiableAt
        (by simp)
    refine (hΦx.hasMFDerivAt.comp τ hc).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 d) (Φ₀ x) (e (τ • v)) ((1 : ℝ) • e v) =
      (1 : ℝ) • ∑ a, v a • X a (Φ₀ x (e (τ • v)))
    rw [one_smul, one_smul, hderiv x (mem_univ x)]
    exact Finset.sum_congr rfl fun i _ => by rw [hea]
  -- `yₐ(Φ(x, v)) = yₐ(x) + vₐ`
  have hshift : ∀ x (v : EuclideanSpace ℝ (Fin 2)) a, yS a (Φ₀ x (e v)) = yS a x + v a := by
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

/-- **Child (a-iii), proved**: integral curves lift along local diffeomorphisms. -/
theorem integralCurveLocalPull : IntegralCurveLocalPullStatement.{u} := by
  intro m k M N _ _ _ _ _ _ ι hloc X Y hrel b η hηb hη
  set L := (hloc b).localInverse with hL
  have hsrc : IsOpen L.source := L.open_source
  have hbsrc : η 0 ∈ L.source := hηb ▸ (hloc b).localInverse_mem_source
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), η s ∈ L.source :=
    hη.continuous.continuousAt.preimage_mem_nhds (hsrc.mem_nhds hbsrc)
  have hright : ∀ q ∈ L.source, ι (L q) = q := fun q hq => (hloc b).localInverse_right_inv hq
  have hLd : ∀ q ∈ L.source, MDifferentiableAt (𝓡 k) (𝓡 m) L q := fun q hq =>
    ((L.contMDiffOn q hq).contMDiffAt (hsrc.mem_nhds hq)).mdifferentiableAt (by simp)
  have hpush : ∀ q ∈ L.source, mfderiv (𝓡 k) (𝓡 m) L q (X q) = Y (L q) := by
    intro q hq
    have hcomp : mfderiv (𝓡 k) (𝓡 k) (ι ∘ L) q = mfderiv (𝓡 k) (𝓡 k) id q :=
      (Filter.eventuallyEq_of_mem (hsrc.mem_nhds hq) (hloc b).localInverse_eqOn_right).mfderiv_eq
    rw [mfderiv_comp q (hloc.mdifferentiable (by simp) (L q)) (hLd q hq), mfderiv_id] at hcomp
    have h1 : mfderiv (𝓡 m) (𝓡 k) ι (L q) (mfderiv (𝓡 k) (𝓡 m) L q (X q)) = X q := by
      exact congrArg (fun T => T (X q)) hcomp
    have h2 : mfderiv (𝓡 m) (𝓡 k) ι (L q) (Y (L q)) = X q := by
      have := hrel (L q)
      rw [hright q hq] at this
      exact this
    have hE := hloc.mfderivToContinuousLinearEquiv_coe (by simp) (L q)
    have hE' : ∀ w, hloc.mfderivToContinuousLinearEquiv (by simp) (L q) w =
        mfderiv (𝓡 m) (𝓡 k) ι (L q) w := fun w => congrArg (fun T => T w) hE
    apply (hloc.mfderivToContinuousLinearEquiv (by simp) (L q)).injective
    exact ((hE' _).trans h1).trans ((hE' _).trans h2).symm
  refine ⟨fun s => L (η s), ?_, ?_, hev.mono fun s hs => hright _ hs⟩
  · change L (η 0) = b
    rw [hηb]
    exact (hloc b).localInverse_left_inv (hloc b).localInverse_mem_target
  · refine hev.mono fun s hs => ?_
    refine ((hLd _ hs).hasMFDerivAt.comp s (hη s)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    change mfderiv (𝓡 k) (𝓡 m) L (η s) ((1 : ℝ) • X (η s)) = (1 : ℝ) • Y (L (η s))
    rw [one_smul, one_smul]
    exact hpush _ hs

open WindowLineComponentLeavesProof in
/-- **Child (a-i), proved**: complete slice gradients at times `< -1/2`. -/
theorem pastSliceGradientComplete : PastSliceGradientCompleteStatement'.{u} := by
  intro R H _ htimes yinf hids _ hlines t ht n hn a x
  have ht0 : t ∈ R.times := by
    rw [htimes]
    exact mem_Iic.2 (by linarith)
  let tt : R.times := ⟨t, ht0⟩
  have hxreg : (⟨tt, SliceManifold.toSlice ht0 x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    rw [SliceManifold.mk_toSlice]
    exact (x : R.flow.regularPart).2
  obtain ⟨γ, hγ0, hreg, hlipγ, hcal⟩ := hlines tt ht (SliceManifold.toSlice ht0 x) hxreg a
  have hγc : Continuous γ := hlipγ.continuous
  have hacc : IsLeftAccumulationTime R.times t :=
    SliceManifold.isLeftAccumulationTime_of_ne_zero hn x
  have en := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := n) ht0 fun _ => hacc
  -- every regular point of the slice lies in a slice manifold of some dimension
  have hcover : ∀ y : R.flow.Slice tt, (⟨tt, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∃ m, ∃ w : SliceManifold R.flow t m, SliceManifold.toSlice ht0 w = y := by
    intro y hy
    obtain ⟨φ, hφ, ⟨b, s, hs⟩, hp⟩ := hy
    have hpt : s = t := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hp
    subst hpt
    have hopen : s ∈ φ.openTimes := ⟨hs, hφ⟩
    obtain ⟨w, hw⟩ := (SliceManifold.mem_range_coe_iff (F := R.flow) (t := s)
      (n := φ.dim)).2 ⟨φ, ⟨hopen, rfl⟩, b, hp⟩
    exact ⟨φ.dim, w, (SliceManifold.toSlice_eq_iff ht0 w y).2 hw⟩
  let G : Set ℝ := γ ⁻¹' range (SliceManifold.toSlice (F := R.flow) (n := n) ht0)
  have hGo : IsOpen G := en.isOpen_range.preimage hγc
  have hGc : IsOpen Gᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro σ hσ
    obtain ⟨m, w, hw⟩ := hcover (γ σ) (hreg σ)
    have em := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := m) ht0 fun _ => hacc
    refine Filter.mem_of_superset
      (hγc.continuousAt.preimage_mem_nhds (em.isOpen_range.mem_nhds ⟨w, hw⟩)) ?_
    rintro τ ⟨w', hw'⟩ ⟨z, hz⟩
    have hm : m = n := dim_eq_of_coe_eq w' z
      ((SliceManifold.mk_toSlice ht0 w').symm.trans (by
        rw [hw', ← hz]
        exact SliceManifold.mk_toSlice ht0 z))
    subst hm
    exact hσ ⟨w, hw⟩
  have hGuniv : G = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.1 hGc, hGo⟩ ⟨0, ⟨x, hγ0.symm⟩⟩
  have hG : ∀ σ, ∃ w : SliceManifold R.flow t n, SliceManifold.toSlice ht0 w = γ σ :=
    fun σ => show σ ∈ G by rw [hGuniv]; exact mem_univ σ
  choose Γ hΓ using hG
  have hcomp : SliceManifold.toSlice ht0 ∘ Γ = γ := funext hΓ
  have hpt : ∀ z : SliceManifold R.flow t n,
      ((z : R.flow.regularPart) : R.flow.SpaceTime) = ⟨tt, SliceManifold.toSlice ht0 z⟩ :=
    fun z => (SliceManifold.mk_toSlice ht0 z).symm
  have hΓ0 : Γ 0 = x := SliceManifold.injective_toSlice ht0 ((hΓ 0).trans hγ0)
  have hΓc : Continuous Γ := en.isEmbedding.continuous_iff.2 (by rw [hcomp]; exact hγc)
  have hΓlip : ∀ σ σ', riemannianEDistOf (SliceManifold.metric R.flow t n) (Γ σ) (Γ σ') ≤
      ENNReal.ofReal |σ - σ'| := by
    intro σ σ'
    refine le_ofReal_abs_of_locally_le (γ := Γ)
      (fun z w => riemannianEDistOf (SliceManifold.metric R.flow t n) z w)
      (fun z w => edist (SliceManifold.toSlice ht0 z) (SliceManifold.toSlice ht0 w))
      (fun z w v => riemannianEDistOf_triangle _ z w v) (fun p => ?_) hΓc (fun σ σ' => ?_) σ σ'
    · obtain ⟨V, hV, hVeq⟩ := SliceManifold.exists_mem_nhds_edist_toSlice_eq ht0 p
      exact ⟨V, hV, fun z hz w hw => (hVeq z hz w hw).ge⟩
    · simp only [hΓ]
      refine (hlipγ.edist_le_mul σ σ').trans_eq ?_
      rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨hI, hIn, hIt⟩ := past_times_props htimes ht
  obtain ⟨hsm, horth, -⟩ := pastSliceCoord_identities hI hIn hids ht hIt n
  refine ⟨Γ, hΓ0, calibratedLineIntegralCurve n _ (SliceManifold.metric R.flow t n)
    (pastSliceCoord R.flow yinf t n a) (hsm a) (fun z => by simpa using horth a a z) Γ hΓc
    hΓlip fun σ => ?_⟩
  change yinf a _ = yinf a _ + σ
  rw [hΓ0, hpt (Γ σ), hpt x, hΓ σ]
  exact hcal σ

/-- **(S3′-a), proved**: the past slice action core, over the three proved children. -/
theorem pastSliceActionCore' : PastSliceActionCoreStatement'.{u} :=
  pastSliceActionCore'_of_children pastSliceGradientComplete parallelGradientRadialAction
    integralCurveLocalPull

end RicciFlow.Bamler.Structure
