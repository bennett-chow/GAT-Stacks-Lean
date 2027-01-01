/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ParabolicInteriorChartChildren

/-! # Parabolic interior chart bound (conjugate case) over the localized scalar child

`parabolicInteriorChartBoundConjugate_of_children` (in
`RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundProof`) rests on
`ChartScalarUniformlySmoothStatement E`, which is false as frozen (see
`RicciFlow.Analysis.Heat.ParabolicInteriorChartChildren`). Here we prove the same frozen
conclusion `ParabolicInteriorChartBoundConjugateStatement E` over the localized sibling
`ChartScalarUniformlySmoothLocalStatement E` instead.

Proof. Smoothness of `v ∘ Φᵢ` on the whole window is `contDiffOn_chartExpression`. For the
bounds on a compact `Q ⊆ (-η, η) × U`, choose a compact `K` with `pr₂ Q ⊆ interior K` and
`K ⊆ U`, and run the Euclidean interior child on `U' = interior K`, where the localized
scalar child supplies the potential `c = R ∘ Φᵢ`; `Q ⊆ (-η, η) × U'`.

We then prove `ChartScalarUniformlySmoothLocalStatement E` over one pointwise geometric child,
`ChartScalarJetFormulaStatement E`: the scalar curvature at `Φ z` is a fixed smooth function
`F` of the coordinate `2`-jet `(G, ∂G, ∂²G)` of `Φ^* h` at `z`, on an open set of jets
containing those with `G` positive definite. The analytic part is proved here: with
`P i (σ, z) = Φᵢ^* gᵢ(sᵢ + σ)` at `z`, the family `P` (expanded in the standard basis), its
spatial derivatives `∂_z P`, `∂_z² P`, and the jet `J i = (P, ∂_z P, ∂_z² P)` are eventually
uniformly smooth on `(-η, η) × U`; ellipticity on `{0} × K` makes `Φᵢ` eventually an immersion
on `K`, so `J i` maps `(-η, η) × U'` into the domain of `F`, and ellipticity on each compact
`Q` puts `J i '' Q` in a fixed compact set of positive definite jets. Faà di Bruno
(`norm_iteratedFDerivWithin_comp_le`) then bounds every derivative of `F ∘ J i`, which equals
`R ∘ Φᵢ` on `(-η, η) × U'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Analysis.Heat.ParabolicInterior

/-- Eventual uniform smoothness passes to subsets. -/
theorem EventuallyUniformlySmoothOn.mono {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W W' : Set V} {F : ℕ → V → ℝ} (h : EventuallyUniformlySmoothOn W F)
    (hW : W' ⊆ W) : EventuallyUniformlySmoothOn W' F :=
  ⟨h.1.mono fun _ hn => hn.mono hW, fun Q hQ hQW m => h.2 Q hQ (hQW.trans hW) m⟩

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Parabolic interior estimates in charts, conjugate heat equation**, over the
Euclidean interior estimate, the chart Laplacian formula, the chart volume lower bound and
the localized chart scalar curvature bounds. -/
theorem parabolicInteriorChartBoundConjugate_of_children'
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (hLap : SliceChartLaplacianFormulaStatement.{u} E)
    (hVol : ChartVolumeLowerStatement.{u} E)
    (hScal : ChartScalarUniformlySmoothLocalStatement.{u} E) :
    ParabolicInteriorChartBoundConjugateStatement.{u} E := by
  intro M _ _ _ _ _ _ _ g s η v d Φ U hd hU hη hΦ hinj hG hell hv hL1
  refine ⟨?_, fun Q hQ hQs m => ?_⟩
  · filter_upwards [hv, hΦ] with i hvi hΦi
    exact contDiffOn_chartExpression hvi.1 hΦi
  obtain ⟨K, hK, hQK, hKU⟩ := exists_compact_between (hQ.image continuous_snd) hU
    (by rintro _ ⟨q, hq, rfl⟩; exact (hQs hq).2)
  set U' := interior K with hU'def
  have hU'U : U' ⊆ U := interior_subset.trans hKU
  have hQ' : Q ⊆ Ioo (-η) η ×ˢ U' := fun q hq => ⟨(hQs hq).1, hQK ⟨q, hq, rfl⟩⟩
  have hwin : Ioo (-η) η ×ˢ U' ⊆ Ioo (-η) η ×ˢ U := prod_mono subset_rfl hU'U
  have hloc : EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U')
      (fun i p => v i (s i + p.1) (Φ i p.2)) := by
    refine hEuc d (fun i σ => pullbackMetricCoefficients (g i (s i + σ)) (Φ i))
      (fun i p => metricScalarAt (g i (s i + p.1)) (Φ i p.2))
      (fun i p => v i (s i + p.1) (Φ i p.2)) η (-1) 1 U' isOpen_interior hη (by norm_num)
      le_rfl (hG.mono (prod_mono subset_rfl (prod_mono hU'U subset_rfl))) ?_
      (fun Q hQ hQs => hell Q hQ (hQs.trans hwin))
      (hScal M g s η d Φ U U' K hd hU hη isOpen_interior hK interior_subset hKU hΦ hG hell)
      ?_ ?_ ?_
    · exact Eventually.of_forall fun i σ z v v' => (g i (s i + σ)).symm (Φ i z)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v')
    · filter_upwards [hv, hΦ] with i hvi hΦi
      exact (contDiffOn_chartExpression hvi.1 hΦi).mono hwin
    · intro Q hQ hQs
      obtain ⟨lam, hlam, hev⟩ := hell Q hQ (hQs.trans hwin)
      filter_upwards [hv, hΦ, hev] with i hvi hΦi hevi q hq
      have hqs := hwin (hQs hq)
      have ht : s i + q.1 ∈ Ioo (s i - η) (s i + η) :=
        ⟨by linarith [hqs.1.1], by linarith [hqs.1.2]⟩
      have hder := (hvi.2 (s i + q.1) ht (Φ i q.2)).comp_const_add (s i) q.1
      have hdet : (coordJet (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i))
          (fun z => v i (s i + q.1) (Φ i z)) q.2).1.det ≠ 0 :=
        coordJet_det_ne_zero fun w hw => lt_of_lt_of_le
          (mul_pos hlam (pow_pos (norm_pos_iff.mpr hw) 2)) (hevi q hq w)
      have hformula := hLap (M i) (g i (s i + q.1)) d (Φ i) (v i (s i + q.1)) q.2 hd
        (hΦi.contMDiffAt (hU.mem_nhds hqs.2)) (contMDiff_slice hvi.1 ht) hdet
      convert hder using 1
      change _ = -laplacian (LeviCivita (g i (s i + q.1))) (g i (s i + q.1))
        (v i (s i + q.1)) (Φ i q.2) + _
      rw [hformula]
      ring
    · intro K' hK'U hK' a ha haη
      have hK'U' : K' ⊆ U := hK'U.trans hU'U
      obtain ⟨lam, hlam, hev⟩ :=
        hell _ (isCompact_Icc.prod hK') (Icc_prod_subset_window hK'U' haη)
      obtain ⟨C, hC⟩ := hL1 K' hK'U' hK'
      have hκ : 0 < Real.sqrt lam ^ d := pow_pos (Real.sqrt_pos.mpr hlam) d
      refine ⟨C / Real.sqrt lam ^ d, ?_⟩
      filter_upwards [hv, hΦ, hev, hC, hinj K' hK'U' hK'] with i hvi hΦi hevi hCi hinji σ hσ
      have hση : σ ∈ Ioo (-η) η := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have ht : s i + σ ∈ Ioo (s i - η) (s i + η) :=
        ⟨by linarith [hση.1], by linarith [hση.2]⟩
      have hcont := (contMDiff_slice hvi.1 ht).continuous
      have hvol := hVol (M i) (g i (s i + σ)) d (Φ i) U K' lam
        (fun x => ENNReal.ofReal |v i (s i + σ) x|) hd hU hΦi hK'U' hK' hinji hlam
        (fun z hz w => hevi (σ, z) ⟨hσ, hz⟩ w) hcont.abs.measurable.ennreal_ofReal
      refine le_ofReal_div_of_mul_le hκ ?_
      simp only [Real.rpow_one]
      exact hvol.trans (hCi σ hση)
  exact hloc.2 Q hQ hQ' m

/-! ## Vector-valued eventual uniform smoothness -/

section Vec

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- `EventuallyUniformlySmoothOn` for families with values in a normed space. -/
def EventuallyUniformlySmoothOnVec (W : Set X) (F : ℕ → X → Y) : Prop :=
  (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) W) ∧
    ∀ Q, IsCompact Q → Q ⊆ W → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ Q, ‖iteratedFDeriv ℝ m (F n) x‖ ≤ C

namespace EventuallyUniformlySmoothOnVec

/-- Bounds for each order give a common bound for all orders up to `m`. -/
theorem bounds_le {Q : Set X} {F : ℕ → X → Y}
    (h : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Q, ‖iteratedFDeriv ℝ m (F n) x‖ ≤ C) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k ≤ m, ∀ x ∈ Q, ‖iteratedFDeriv ℝ k (F n) x‖ ≤ C := by
  intro m
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := h 0
    exact ⟨C, hC.mono fun n hn k hk x hx => by
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact hn x hx⟩
  | succ m ih =>
    obtain ⟨C₁, h₁⟩ := ih
    obtain ⟨C₂, h₂⟩ := h (m + 1)
    refine ⟨max C₁ C₂, (h₁.and h₂).mono fun n hn k hk x hx => ?_⟩
    rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
    · exact (hn.1 k (Nat.lt_succ_iff.mp hk') x hx).trans (le_max_left _ _)
    · obtain rfl : k = m + 1 := le_antisymm hk hk'
      exact (hn.2 x hx).trans (le_max_right _ _)

theorem mono {W W' : Set X} {F : ℕ → X → Y} (h : EventuallyUniformlySmoothOnVec W F)
    (hW : W' ⊆ W) : EventuallyUniformlySmoothOnVec W' F :=
  ⟨h.1.mono fun _ hn => hn.mono hW, fun Q hQ hQW m => h.2 Q hQ (hQW.trans hW) m⟩

/-- A fixed smooth function on an open set. -/
theorem const {W : Set X} (hW : IsOpen W) {f : X → Y} (hf : ContDiffOn ℝ ∞ f W) :
    EventuallyUniformlySmoothOnVec W (fun _ => f) := by
  refine ⟨Eventually.of_forall fun _ => hf, fun Q hQ hQW m => ?_⟩
  have hc : ContinuousOn (iteratedFDeriv ℝ m f) W :=
    (hf.continuousOn_iteratedFDerivWithin (mod_cast le_top) hW.uniqueDiffOn).congr
      fun x hx => (iteratedFDerivWithin_of_isOpen m hW hx).symm
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (hc.mono hQW)
  exact ⟨C, Eventually.of_forall fun _ => hC⟩

/-- Composition, when the inner family maps compacta into fixed compacta. -/
theorem comp {W : Set X} {T : Set Y} (hW : IsOpen W) (hT : IsOpen T) {F : ℕ → Y → Z}
    {J : ℕ → X → Y} (hF : EventuallyUniformlySmoothOnVec T F)
    (hJ : EventuallyUniformlySmoothOnVec W J) (hmap : ∀ᶠ n in atTop, MapsTo (J n) W T)
    (hrange : ∀ Q, IsCompact Q → Q ⊆ W → ∃ K, IsCompact K ∧ K ⊆ T ∧
      ∀ᶠ n in atTop, ∀ x ∈ Q, J n x ∈ K) :
    EventuallyUniformlySmoothOnVec W (fun n => F n ∘ J n) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [hF.1, hJ.1, hmap] with n hFn hJn hmn
    exact hFn.comp hJn hmn
  obtain ⟨K, hK, hKT, hJK⟩ := hrange Q hQ hQW
  obtain ⟨C, hC⟩ := bounds_le (hF.2 K hK hKT) m
  obtain ⟨B, hB⟩ := bounds_le (hJ.2 Q hQ hQW) m
  refine ⟨m.factorial * C * max B 1 ^ m, ?_⟩
  filter_upwards [hF.1, hJ.1, hmap, hJK, hC, hB] with n hFn hJn hmn hJKn hCn hBn x hx
  have hxW := hQW hx
  have key := norm_iteratedFDerivWithin_comp_le hFn hJn (n := m) (mod_cast le_top)
    hT.uniqueDiffOn hW.uniqueDiffOn hmn hxW (C := C) (D := max B 1)
    (fun k hk => by
      rw [iteratedFDerivWithin_of_isOpen k hT (hmn hxW)]
      exact hCn k hk _ (hJKn x hx))
    (fun k hk1 hk => by
      rw [iteratedFDerivWithin_of_isOpen k hW hxW]
      exact (hBn k hk x hx).trans ((le_max_left _ _).trans
        (le_self_pow₀ (le_max_right _ _) (by omega))))
  rwa [iteratedFDerivWithin_of_isOpen m hW hxW] at key

/-- Post-composition with a fixed continuous linear map. -/
theorem clm_comp {W : Set X} (hW : IsOpen W) (Λ : Y →L[ℝ] Z) {J : ℕ → X → Y}
    (hJ : EventuallyUniformlySmoothOnVec W J) :
    EventuallyUniformlySmoothOnVec W (fun n => Λ ∘ J n) := by
  refine ⟨hJ.1.mono fun n hn => Λ.contDiff.comp_contDiffOn hn, fun Q hQ hQW m => ?_⟩
  obtain ⟨C, hC⟩ := hJ.2 Q hQ hQW m
  refine ⟨‖Λ‖ * C, ?_⟩
  filter_upwards [hJ.1, hC] with n hJn hCn x hx
  rw [Λ.iteratedFDeriv_comp_left (hJn.contDiffAt (hW.mem_nhds (hQW hx))) (mod_cast le_top)]
  exact (Λ.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hCn x hx) (norm_nonneg _))

theorem add {W : Set X} (hW : IsOpen W) {F G : ℕ → X → Y}
    (hF : EventuallyUniformlySmoothOnVec W F) (hG : EventuallyUniformlySmoothOnVec W G) :
    EventuallyUniformlySmoothOnVec W (fun n => F n + G n) := by
  refine ⟨(hF.1.and hG.1).mono fun n hn => hn.1.add hn.2, fun Q hQ hQW m => ?_⟩
  obtain ⟨C₁, h₁⟩ := hF.2 Q hQ hQW m
  obtain ⟨C₂, h₂⟩ := hG.2 Q hQ hQW m
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [hF.1, hG.1, h₁, h₂] with n hFn hGn h₁n h₂n x hx
  have hxW := hW.mem_nhds (hQW hx)
  rw [iteratedFDeriv_add_apply ((hFn.contDiffAt hxW).of_le (mod_cast le_top))
    ((hGn.contDiffAt hxW).of_le (mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add (h₁n x hx) (h₂n x hx))

theorem sum {W : Set X} (hW : IsOpen W) {ι : Type*} (s : Finset ι) {F : ι → ℕ → X → Y}
    (hF : ∀ a ∈ s, EventuallyUniformlySmoothOnVec W (F a)) :
    EventuallyUniformlySmoothOnVec W (fun n => ∑ a ∈ s, F a n) := by
  classical
  revert hF
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have h0 : (fun n => ∑ a ∈ (∅ : Finset ι), F a n) = fun _ _ => (0 : Y) := by
      funext n x
      simp
    rw [h0]
    exact const hW contDiffOn_const
  | @insert a s ha ih =>
    intro hF
    simp only [Finset.sum_insert ha]
    exact add hW (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

theorem prodMk {W : Set X} (hW : IsOpen W) {F : ℕ → X → Y} {G : ℕ → X → Z}
    (hF : EventuallyUniformlySmoothOnVec W F) (hG : EventuallyUniformlySmoothOnVec W G) :
    EventuallyUniformlySmoothOnVec W (fun n x => (F n x, G n x)) := by
  refine ⟨(hF.1.and hG.1).mono fun n hn => hn.1.prodMk hn.2, fun Q hQ hQW m => ?_⟩
  obtain ⟨C₁, h₁⟩ := hF.2 Q hQ hQW m
  obtain ⟨C₂, h₂⟩ := hG.2 Q hQ hQW m
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hF.1, hG.1, h₁, h₂] with n hFn hGn h₁n h₂n x hx
  have hxW := hW.mem_nhds (hQW hx)
  rw [iteratedFDeriv_prodMk (hFn.contDiffAt hxW) (hGn.contDiffAt hxW) (mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (h₁n x hx) (h₂n x hx)

theorem fderiv_family {W : Set X} (hW : IsOpen W) {F : ℕ → X → Y}
    (hF : EventuallyUniformlySmoothOnVec W F) :
    EventuallyUniformlySmoothOnVec W (fun n => fderiv ℝ (F n)) := by
  refine ⟨hF.1.mono fun n hn => ((contDiffOn_infty_iff_fderiv_of_isOpen hW).1 hn).2,
    fun Q hQ hQW m => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 Q hQ hQW (m + 1)
  exact ⟨C, hC.mono fun n hn x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hn x hx⟩

/-- The partial derivative in the second factor. -/
theorem partialSnd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set (ℝ × V)}
    (hW : IsOpen W) {F : ℕ → ℝ × V → Y} (hF : EventuallyUniformlySmoothOnVec W F) :
    EventuallyUniformlySmoothOnVec W
      (fun n q => (fderiv ℝ (F n) q).comp (ContinuousLinearMap.inr ℝ ℝ V)) :=
  clm_comp hW ((ContinuousLinearMap.compL ℝ V (ℝ × V) Y).flip (ContinuousLinearMap.inr ℝ ℝ V))
    (fderiv_family hW hF)

theorem congr {W : Set X} (hW : IsOpen W) {F G : ℕ → X → Y}
    (hF : EventuallyUniformlySmoothOnVec W F) (h : ∀ᶠ n in atTop, EqOn (G n) (F n) W) :
    EventuallyUniformlySmoothOnVec W G := by
  refine ⟨(hF.1.and h).mono fun n hn => hn.1.congr hn.2, fun Q hQ hQW m => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 Q hQ hQW m
  refine ⟨C, ?_⟩
  filter_upwards [h, hC] with n hn hCn x hx
  have hev : G n =ᶠ[𝓝 x] F n := Filter.eventuallyEq_of_mem (hW.mem_nhds (hQW hx)) hn
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hCn x hx

end EventuallyUniformlySmoothOnVec

/-- The derivative of a slice `z ↦ P (σ, z)`. -/
theorem fderiv_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : ℝ × V → Y}
    {σ : ℝ} {z : V} (hP : DifferentiableAt ℝ P (σ, z)) :
    fderiv ℝ (fun z' => P (σ, z')) z =
      (fderiv ℝ P (σ, z)).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
  (hP.hasFDerivAt.comp z (hasFDerivAt_prodMk_right σ z)).fderiv

end Vec

/-! ## The localized scalar child over a pointwise coordinate formula -/

/-- Expansion of a bilinear form on `ℝ^d` in the standard basis. -/
theorem bilin_eq_sum_basisFun {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    B = ∑ a, ∑ c, B (EuclideanSpace.basisFun (Fin d) ℝ a)
        (EuclideanSpace.basisFun (Fin d) ℝ c) •
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
  ext v w
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv : v = ∑ a, v a • b a := (b.sum_repr v).symm
  have hw : w = ∑ c, w c • b c := (b.sum_repr w).symm
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- Spaces of continuous linear maps between finite-dimensional spaces are proper. -/
theorem properSpace_clm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] :
    ProperSpace (A →L[ℝ] B) :=
  FiniteDimensional.proper_real _

/-- The space of `2`-jets `(G, ∂G, ∂²G)` of a coordinate metric on `ℝ^d`. -/
abbrev MetricJet2 (d : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)

theorem properSpace_metricJet2 (d : ℕ) : ProperSpace (MetricJet2 d) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := inferInstance
  have : ProperSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    properSpace_clm
  have : ProperSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := properSpace_clm
  have : ProperSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := properSpace_clm
  exact inferInstance

/-- **Child (scalar curvature as a function of the coordinate `2`-jet).** For `d = dim M`
there is one function `F` of the `2`-jet `(G, ∂G, ∂²G)` of a coordinate metric, smooth on an
open set `S` containing every jet with `G` positive definite, such that for every smooth
`Φ : ℝ^d → M` immersive at `z`, `R_h(Φ z) = F (j²_z Φ^* h)`. True: near `z`, `Φ` is a
diffeomorphism onto an open set, so `R_h(Φ z)` is the scalar curvature of `Φ^* h` at `z`,
which is the classical expression `G^{jk} (∂_i Γ^i_jk - ∂_k Γ^i_ji + Γ^i_il Γ^l_jk -
Γ^i_kl Γ^l_ji)` with `Γ = ½ G⁻¹ ∂G`, a polynomial in `G⁻¹`, `∂G`, `∂²G`; take
`S = {det G ≠ 0}`. -/
def ChartScalarJetFormulaStatement : Prop :=
  ∀ d : ℕ, d = Module.finrank ℝ E → ∃ (F : MetricJet2 d → ℝ) (S : Set (MetricJet2 d)),
    IsOpen S ∧ ContDiffOn ℝ ∞ F S ∧ (∀ p : MetricJet2 d, (∀ v, v ≠ 0 → 0 < p.1 v v) → p ∈ S) ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (Φ : EuclideanSpace ℝ (Fin d) → M) (z : EuclideanSpace ℝ (Fin d)),
      ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Φ z → Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z) →
      metricScalarAt h (Φ z) = F (pullbackMetricCoefficients h Φ z,
        fderiv ℝ (pullbackMetricCoefficients h Φ) z,
        fderiv ℝ (fderiv ℝ (pullbackMetricCoefficients h Φ)) z)

open EventuallyUniformlySmoothOnVec in
/-- **Scalar curvature through the charts, on relatively compact subsets**, over the
pointwise coordinate formula. -/
theorem chartScalarUniformlySmoothLocal_of_jetFormula
    (hA : ChartScalarJetFormulaStatement.{u} E) :
    ChartScalarUniformlySmoothLocalStatement.{u} E := by
  intro M _ _ _ _ _ g s η d Φ U U' K hd hU hη hU' hK hU'K hKU hΦ hG hell
  obtain ⟨F, S, hS, hFS, hposS, hformula⟩ := hA d hd
  have hWo : IsOpen (Ioo (-η) η ×ˢ U) := isOpen_Ioo.prod hU
  have hW'o : IsOpen (Ioo (-η) η ×ˢ U') := isOpen_Ioo.prod hU'
  have hW'W : Ioo (-η) η ×ˢ U' ⊆ Ioo (-η) η ×ˢ U := prod_mono subset_rfl (hU'K.trans hKU)
  have hΩo : IsOpen (Ioo (-η) η ×ˢ (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))))) := isOpen_Ioo.prod (hU.prod isOpen_univ)
  -- the coefficient family `P i (σ, z) = Φᵢ^* gᵢ(sᵢ + σ)` at `z`
  let P : ℕ → ℝ × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun i q => pullbackMetricCoefficients (g i (s i + q.1)) (Φ i) q.2
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  have hc : ∀ a c : Fin d, EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U)
      (fun i => chartMetricFamily (g i) (s i) (Φ i) ∘
        fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1, q.2, b a, b c)) := by
    intro a c
    have hι : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1, q.2, b a, b c) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    refine comp hWo hΩo hG (const hWo hι.contDiffOn)
      (Eventually.of_forall fun _ q hq => ⟨hq.1, hq.2, mem_univ _⟩) fun Q hQ hQW => ?_
    refine ⟨_, hQ.image hι.continuous, ?_, Eventually.of_forall fun _ x hx =>
      mem_image_of_mem _ hx⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hQW hq).1, (hQW hq).2, mem_univ _⟩
  have hsum := sum hWo Finset.univ fun a _ => sum hWo Finset.univ fun c _ =>
    clm_comp hWo (ContinuousLinearMap.toSpanSingleton ℝ
      ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) (hc a c)
  have hP : EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U) P := by
    convert hsum using 1
    funext i q
    simp only [Finset.sum_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    exact bilin_eq_sum_basisFun (P i q)
  -- the spatial jet `J i (σ, z) = (P, ∂_z P, ∂_z² P)`
  let D1 := fun i q => (fderiv ℝ (P i) q).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hD1 : EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U) D1 := partialSnd hWo hP
  let D2 := fun i q => (fderiv ℝ (D1 i) q).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hD2 : EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U) D2 := partialSnd hWo hD1
  let J : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → MetricJet2 d := fun i q => (P i q, D1 i q, D2 i q)
  have hJ : EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U) J :=
    prodMk hWo hP (prodMk hWo hD1 hD2)
  -- eventually `Φᵢ` is an immersion on `K`
  obtain ⟨lam0, hlam0, hev0⟩ := hell ({0} ×ˢ K) (isCompact_singleton.prod hK) (by
    rintro ⟨σ, z⟩ ⟨hσ, hz⟩
    rw [mem_singleton_iff] at hσ
    subst hσ
    exact ⟨⟨neg_lt_zero.mpr hη, hη⟩, hKU hz⟩)
  have himm : ∀ᶠ i in atTop, ∀ z ∈ K,
      Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z) := by
    filter_upwards [hev0] with i hi z hz
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := hi (0, z) ⟨rfl, hz⟩ v
    simp only [chartMetricFamily, hv, map_zero] at h1
    by_contra hv0
    exact (not_le.mpr (mul_pos hlam0 (pow_pos (norm_pos_iff.mpr hv0) 2))) h1
  have hmap : ∀ᶠ i in atTop, MapsTo (J i) (Ioo (-η) η ×ˢ U') S := by
    filter_upwards [himm] with i hi q hq
    exact hposS _ fun v hv =>
      pullbackMetricCoefficients_pos (g i (s i + q.1)) (hi q.2 (hU'K hq.2)) hv
  have hrange : ∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U' → ∃ Kj, IsCompact Kj ∧ Kj ⊆ S ∧
      ∀ᶠ i in atTop, ∀ x ∈ Q, J i x ∈ Kj := by
    intro Q hQ hQW
    obtain ⟨C, hC⟩ := hJ.2 Q hQ (hQW.trans hW'W) 0
    have : ProperSpace (MetricJet2 d) := properSpace_metricJet2 d
    obtain ⟨lam, hlam, hev⟩ := hell Q hQ (hQW.trans hW'W)
    have hcl : IsClosed {p : MetricJet2 d | ∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const
        ((continuous_fst.clm_apply continuous_const).clm_apply continuous_const)
    refine ⟨Metric.closedBall 0 C ∩ {p | ∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v},
      (isCompact_closedBall 0 C).inter_right hcl, fun p hp => hposS p fun v hv =>
        lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv) 2)) (hp.2 v), ?_⟩
    filter_upwards [hC, hev] with i hCi hevi x hx
    have hx0 := hCi x hx
    rw [norm_iteratedFDeriv_zero] at hx0
    exact ⟨mem_closedBall_zero_iff.mpr hx0, fun v => hevi x hx v⟩
  have hcomp := comp hW'o hS (const hS hFS) (hJ.mono hW'W) hmap hrange
  -- the scalar curvature is `F ∘ J i` on the window over `U'`
  refine congr hW'o hcomp ?_
  filter_upwards [hΦ, himm, hP.1, hD1.1] with i hΦi himmi hPi hD1i q hq
  have hqW := hW'W hq
  have hzU : q.2 ∈ U := hqW.2
  have hdiff : ∀ q' ∈ Ioo (-η) η ×ˢ U, DifferentiableAt ℝ (P i) q' := fun q' hq' =>
    (hPi.contDiffAt (hWo.mem_nhds hq')).differentiableAt (by simp)
  have h1 : fderiv ℝ (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i)) q.2 = D1 i q :=
    fderiv_slice (P := P i) (σ := q.1) (z := q.2) (hdiff q hqW)
  have hnear : ∀ᶠ z' in 𝓝 q.2, (q.1, z') ∈ Ioo (-η) η ×ˢ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hWo.mem_nhds hqW)
  have hev1 : fderiv ℝ (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i)) =ᶠ[𝓝 q.2]
      fun z' => D1 i (q.1, z') := by
    filter_upwards [hnear] with z' hz'
    exact fderiv_slice (P := P i) (σ := q.1) (z := z') (hdiff _ hz')
  have h2 : fderiv ℝ (fderiv ℝ (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i))) q.2 =
      D2 i q := by
    rw [hev1.fderiv_eq]
    exact fderiv_slice (P := D1 i) (σ := q.1) (z := q.2)
      ((hD1i.contDiffAt (hWo.mem_nhds hqW)).differentiableAt (by simp))
  change metricScalarAt (g i (s i + q.1)) (Φ i q.2) = F (J i q)
  rw [hformula (M i) (g i (s i + q.1)) (Φ i) q.2 (hΦi.contMDiffAt (hU.mem_nhds hzU))
    (himmi q.2 (hU'K hq.2)), h1, h2]

/-- **Parabolic interior estimates in charts, conjugate heat equation**, over the Euclidean
interior estimate, the chart Laplacian formula, the chart volume lower bound and the pointwise
coordinate formula for the scalar curvature. -/
theorem parabolicInteriorChartBoundConjugate_of_jetFormula
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (hLap : SliceChartLaplacianFormulaStatement.{u} E)
    (hVol : ChartVolumeLowerStatement.{u} E)
    (hA : ChartScalarJetFormulaStatement.{u} E) :
    ParabolicInteriorChartBoundConjugateStatement.{u} E :=
  parabolicInteriorChartBoundConjugate_of_children' E hEuc hLap hVol
    (chartScalarUniformlySmoothLocal_of_jetFormula E hA)

end RicciFlow.Analysis.Heat.ParabolicInterior
