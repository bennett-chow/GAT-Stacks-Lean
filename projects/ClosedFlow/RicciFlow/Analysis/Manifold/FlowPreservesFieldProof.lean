/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CommutingFlowActionProof

/-! # The flow of `X` preserves a field commuting with `X`

This file proves `FlowPreservesFieldStatement` (Lee, *Introduction to Smooth Manifolds*, 2nd ed.,
Prop. 9.41 and Thm. 9.42), and hence `CommutingFlowActionStatement` unconditionally.

* `hasDerivAt_fderiv_flow_apply`: in a normed space, for a `C²` local flow `F` of `X`,
  `d/ds|₀ (D F_{-s})_{F_s a} (Y (F_s a)) = [X, Y] a` (the Lie derivative is the Lie bracket).
  The proof uses the symmetry of the second derivative of `F`.
* `hasDerivAt_pullback_field`: the manifold version at `s = 0`, in the chart at the base point.
* `flowPreservesField`: `W t := (dφ_{-t}) (Y (φ_t x))` has derivative
  `(dφ_{-t}) (d/ds|₀ …) = 0` at every `t` by the group law, so `W t = W 0 = Y x`; applying
  `dφ_t` gives `dφ_t (Y x) = Y (φ_t x)`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

universe u

namespace FlowPreservesFieldProof

section Euclidean

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Lie derivative along a flow is the Lie bracket**, in a normed space. If `F` is `C²` near
`(a, 0)`, `F z 0 = z` near `a`, and `t ↦ F z t` has derivative `X (F z 0)` at `0` for `z` near
`a`, then `s ↦ (D F_{-s})_{F_s a} (Y (F_s a))` has derivative `[X, Y] a = DY (X a) - DX (Y a)`
at `s = 0`. -/
theorem hasDerivAt_fderiv_flow_apply {F : E → ℝ → E} {X Y : E → E} {a : E}
    (hF : ContDiffAt ℝ 2 (fun q : E × ℝ => F q.1 q.2) (a, 0))
    (h0 : ∀ᶠ z in 𝓝 a, F z 0 = z)
    (hflow : ∀ᶠ z in 𝓝 a, HasDerivAt (F z) (X (F z 0)) 0)
    (hX : DifferentiableAt ℝ X a) (hY : DifferentiableAt ℝ Y a) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fun z => F z (-s)) (F a s) (Y (F a s)))
      (VectorField.lieBracket ℝ X Y a) 0 := by
  set G : E × ℝ → E := fun q => F q.1 q.2 with hGdef
  set D : E × ℝ → E × ℝ →L[ℝ] E := fderiv ℝ G with hDdef
  have hGev : ∀ᶠ q in 𝓝 (a, (0 : ℝ)), ContDiffAt ℝ 2 G q := hF.eventually (by simp)
  have hDdiff : DifferentiableAt ℝ D (a, 0) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ G (a, 0) := hF.isSymmSndFDerivAt (by simp)
  have ha0 : F a 0 = a := h0.self_of_nhds
  -- spatial slices
  have hslice : ∀ q : E × ℝ, ContDiffAt ℝ 2 G q →
      fderiv ℝ (fun z => F z q.2) q.1 = (D q).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    intro q hq
    have h1 : HasFDerivAt G (D q) (q.1, q.2) := (hq.differentiableAt (by norm_num)).hasFDerivAt
    exact (h1.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).fderiv
  -- time slices
  have htime : ∀ z : E, ContDiffAt ℝ 2 G (z, 0) → HasDerivAt (F z) (X (F z 0)) 0 →
      D (z, 0) (0, 1) = X (F z 0) := by
    intro z hz hd
    have h1 : HasFDerivAt G (D (z, 0)) (z, 0) := (hz.differentiableAt (by norm_num)).hasFDerivAt
    have h2 := (h1.comp (0 : ℝ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0 : ℝ))).hasDerivAt
    have h3 := h2.unique hd
    simpa using h3
  have hcz : Tendsto (fun z : E => (z, (0 : ℝ))) (𝓝 a) (𝓝 (a, 0)) :=
    ((continuous_id.prodMk continuous_const).tendsto a)
  have hinl : ∀ᶠ z in 𝓝 a, ∀ u : E, D (z, 0) (u, 0) = u := by
    filter_upwards [hcz.eventually hGev, h0.eventually_nhds] with z hz hz0 u
    have h1 := hslice (z, 0) hz
    have h2 : fderiv ℝ (fun y => F y 0) z = ContinuousLinearMap.id ℝ E := by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun y => y) hz0, fderiv_fun_id]
    have h3 := congrArg (fun L : E →L[ℝ] E => L u) (h1.symm.trans h2)
    simpa using h3
  have hinr : ∀ᶠ z in 𝓝 a, D (z, 0) (0, 1) = X z := by
    filter_upwards [hcz.eventually hGev, hflow, h0] with z hz hd hz0
    rw [htime z hz hd, hz0]
  -- the derivative of `z ↦ D (z, 0) w`
  have hDz : ∀ w : E × ℝ, HasFDerivAt (fun z : E => D (z, 0) w)
      ((ContinuousLinearMap.apply ℝ E w).comp
        ((fderiv ℝ D (a, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ))) a := by
    intro w
    exact (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp a
      (hDdiff.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a (0 : ℝ)))
  have hDD0 : ∀ v u : E, fderiv ℝ D (a, 0) (v, 0) (u, 0) = 0 := by
    intro v u
    have h1 : HasFDerivAt (fun z : E => D (z, 0) (u, 0)) (0 : E →L[ℝ] E) a :=
      (hasFDerivAt_const u a).congr_of_eventuallyEq (by
        filter_upwards [hinl] with z hz
        exact hz u)
    have h2 := congrArg (fun L : E →L[ℝ] E => L v) ((hDz (u, 0)).unique h1)
    simpa using h2
  have hDDX : ∀ v : E, fderiv ℝ D (a, 0) (v, 0) (0, 1) = fderiv ℝ X a v := by
    intro v
    have h1 : HasFDerivAt (fun z : E => D (z, 0) (0, 1)) (fderiv ℝ X a) a :=
      hX.hasFDerivAt.congr_of_eventuallyEq hinr
    have h2 := congrArg (fun L : E →L[ℝ] E => L v) ((hDz (0, 1)).unique h1)
    simpa using h2
  -- the curve `s ↦ (F a s, -s)` and the composite
  have hca : HasDerivAt (F a) (X a) 0 := by
    have := hflow.self_of_nhds
    rwa [ha0] at this
  have hc : HasDerivAt (fun s : ℝ => (F a s, -s)) (X a, -1) 0 :=
    hca.prodMk (hasDerivAt_neg 0)
  have hc0 : (a, (0 : ℝ)) = (F a 0, -(0 : ℝ)) := by simp [ha0]
  have hK : HasDerivAt (fun s : ℝ => D (F a s, -s)) (fderiv ℝ D (a, 0) (X a, -1)) 0 :=
    hDdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0
  have hu : HasDerivAt (fun s : ℝ => ((Y (F a s), (0 : ℝ)) : E × ℝ))
      (fderiv ℝ Y a (X a), 0) 0 :=
    (hY.hasFDerivAt.comp_hasDerivAt_of_eq 0 hca ha0.symm).prodMk (hasDerivAt_const 0 0)
  have hmain := hK.clm_apply hu
  have hval : fderiv ℝ D (a, 0) (X a, -1) (Y (F a 0), 0) + D (F a 0, -0) (fderiv ℝ Y a (X a), 0)
      = VectorField.lieBracket ℝ X Y a := by
    have hsplit : ((X a, -1) : E × ℝ) = (X a, 0) - (0, 1) := by ext <;> simp
    rw [ha0, neg_zero, hsplit, map_sub, sub_apply, hDD0, hsymm (0, 1),
      hDDX, (hinl.self_of_nhds) _]
    change _ = fderiv ℝ Y a (X a) - fderiv ℝ X a (Y a)
    abel
  refine (hmain.congr_deriv hval).congr_of_eventuallyEq ?_
  have hcs : Tendsto (fun s : ℝ => (F a s, -s)) (𝓝 0) (𝓝 (a, 0)) := by
    have := hc.continuousAt.tendsto
    rwa [← hc0] at this
  filter_upwards [hcs.eventually hGev] with s hs
  have := hslice (F a s, -s) hs
  simp only at this
  rw [this]
  rfl

theorem hasDerivAt_of_hasMFDerivAt_real {f : ℝ → E} {t : ℝ} {L : ℝ →L[ℝ] E}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t L) : HasDerivAt f (L 1) t := by
  have h2 : HasFDerivWithinAt f L (range 𝓘(ℝ, ℝ)) t := h.2
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2
  exact h2.hasDerivAt

theorem clm_comp_smulRight_one_apply (A : E →L[ℝ] E) (v : E) :
    (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 1 = A v := by
  simp

theorem eq_zero_of_inverse_apply_eq_zero {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁]
    [TopologicalSpace F₁] [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    {A : F₁ →L[ℝ] F₂} (hA : A.IsInvertible) {v : F₂} (h : A.inverse v = 0) : v = 0 := by
  rw [← hA.self_apply_inverse v, h, map_zero]

theorem hasDerivAt_of_isInvertible_comp {G : ℝ → E} {A : E →L[ℝ] E} (hA : A.IsInvertible)
    {t : ℝ} (h : HasDerivAt (fun s => A (G s)) 0 t) : HasDerivAt G 0 t := by
  have h1 := A.inverse.hasFDerivAt.comp_hasDerivAt t h
  rw [map_zero] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (hA.inverse_apply_self _).symm

theorem hasDerivAt_clm_shift {G : ℝ → E} (L : E →L[ℝ] E) (τ : ℝ) (h : HasDerivAt G 0 0) :
    HasDerivAt (fun σ => L (G (σ - τ))) 0 τ := by
  have hshift : HasDerivAt (fun σ : ℝ => σ - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
  have h' : HasDerivAt G 0 ((fun σ : ℝ => σ - τ) τ) := by simpa using h
  have h1 := L.hasFDerivAt.comp_hasDerivAt τ (h'.scomp (h := fun σ : ℝ => σ - τ) τ hshift)
  simpa [Function.comp_def] using h1

end Euclidean

section Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {X Y : (x : M) → TangentSpace I x} {U : Set M} {φ : M → ℝ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- A continuous linear map between tangent spaces, viewed as a map `E →L[ℝ] E`. -/
def toE {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {x : M} {y : M'}
    (L : TangentSpace I x →L[ℝ] TangentSpace I' y) : E →L[ℝ] E :=
  L

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem isInvertible_toE {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {x : M} {y : M'}
    {L : TangentSpace I x →L[ℝ] TangentSpace I' y} (h : L.IsInvertible) :
    (toE L).IsInvertible :=
  h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- `mfderiv` applied to a vector depends only on the germ of the map. -/
theorem mfderiv_apply_eq_of_eventuallyEq {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {f₁ f : M → M'} {x : M}
    (hL : f₁ =ᶠ[𝓝 x] f)
    (v : TangentSpace I x) : (mfderiv I I' f₁ x v : E') = mfderiv I I' f x v := by
  rw [hL.mfderiv_eq]
  rfl

variable (I) in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The flow written in the chart at `p`. -/
def chartFlow (p : M) (φ : M → ℝ → M) (z : E) (t : ℝ) : E :=
  extChartAt I p (φ ((extChartAt I p).symm z) t)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- A vector field written in the chart at `p`. -/
def chartField (p : M) (V : (x : M) → TangentSpace I x) (w : E) : E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm w) (V ((extChartAt I p).symm w))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem contMDiffAt_flow (hUo : IsOpen U)
    (hsm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (U ×ˢ univ))
    {y : M} (hy : y ∈ U) (t : ℝ) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (y, t) :=
  hsm.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hy, mem_univ t⟩)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem mdifferentiableAt_flow_slice (hUo : IsOpen U)
    (hsm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (U ×ˢ univ))
    {y : M} (hy : y ∈ U) (t : ℝ) :
    MDifferentiableAt I I (fun y => φ y t) y :=
  (CommutingFlowActionProof.contMDiffAt_slice (contMDiffAt_flow hUo hsm hy t)).mdifferentiableAt
    (by simp)

omit [FiniteDimensional ℝ E] in
/-- **Group law** for a global flow on `U`. -/
theorem flow_add (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (h0 : ∀ x ∈ U, φ x 0 = x) (hc : ∀ x ∈ U, IsMIntegralCurve (φ x) X)
    (hmem : ∀ x ∈ U, ∀ t, φ x t ∈ U) {y : M} (hy : y ∈ U) (s t : ℝ) :
    φ (φ y s) t = φ y (s + t) := by
  have h1 := hc _ (hmem y hy s)
  have h2 : IsMIntegralCurve (φ y ∘ (· + s)) X := (hc y hy).comp_add s
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by simp))
    h1 h2 (by simp [h0 _ (hmem y hy s)])
  simpa [add_comm] using congrFun h t

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- In the chart at `p`, the pulled-back field agrees with `chartField` near `p`. -/
theorem mpullbackWithin_eventuallyEq_chartField (p : M) (V : (x : M) → TangentSpace I x) :
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm V (range I)
      =ᶠ[𝓝 (extChartAt I p p)] chartField p V := by
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with w hw
  rw [VectorField.mpullbackWithin_apply]
  have hB := isInvertible_mfderivWithin_extChartAt_symm hw
  have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hw
  have h1 : (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) w)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm w)
        (V ((extChartAt I p).symm w))) = V ((extChartAt I p).symm w) := by
    exact congrArg (fun L => L (V ((extChartAt I p).symm w))) hBA
  exact (congrArg (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) w).inverse
    h1.symm).trans (hB.inverse_apply_self _)

omit [T2Space M] in
theorem differentiableAt_chartField (p : M) {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M))) :
    DifferentiableAt ℝ (chartField p V) (extChartAt I p p) := by
  have h1 := MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_vectorField
    (s := univ) ((hV p).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hs : (extChartAt I p).symm ⁻¹' univ ∩ range I = univ := by simp [I.range_eq_univ]
  rw [hs] at h1
  exact (differentiableWithinAt_univ.mp h1).congr_of_eventuallyEq
    (mpullbackWithin_eventuallyEq_chartField p V).symm

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem lieBracket_chartField_eq_zero (p : M) {V W : (x : M) → TangentSpace I x}
    (h : VectorField.mlieBracket I V W p = 0) :
    VectorField.lieBracket ℝ (chartField p V) (chartField p W) (extChartAt I p p) = 0 := by
  have hs : (extChartAt I p).symm ⁻¹' univ ∩ range I = univ := by simp [I.range_eq_univ]
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply, hs] at h
  have hA := isInvertible_mfderiv_extChartAt (I := I) (x := p) (mem_extChartAt_source p)
  have h2 := eq_zero_of_inverse_apply_eq_zero hA h
  exact ((mpullbackWithin_eventuallyEq_chartField p V).symm.lieBracket_vectorField_eq
    (mpullbackWithin_eventuallyEq_chartField p W).symm).trans
    ((congrFun VectorField.lieBracketWithin_univ _).symm.trans h2)

/-- **The Lie derivative of `Y` along the flow vanishes**: in `T_p M`,
`d/ds|₀ (dφ_{-s}) (Y (φ_s p)) = [X, Y] p = 0`. -/
theorem hasDerivAt_pullback_field (hUo : IsOpen U)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)))
    (hbr : ∀ x ∈ U, VectorField.mlieBracket I X Y x = 0)
    (h0 : ∀ x ∈ U, φ x 0 = x) (hc : ∀ x ∈ U, IsMIntegralCurve (φ x) X)
    (hmem : ∀ x ∈ U, ∀ t, φ x t ∈ U)
    (hsm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (U ×ˢ univ))
    {p : M} (hp : p ∈ U) :
    HasDerivAt (fun s : ℝ => (mfderiv I I (fun y => φ y (-s)) (φ p s) (Y (φ p s)) : E))
      0 0 := by
  have hpe : (extChartAt I p).symm (extChartAt I p p) = p := extChartAt_to_inv p
  have hsrc : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have htgt : extChartAt I p p ∈ (extChartAt I p).target := mem_extChartAt_target p
  have htgto : IsOpen (extChartAt I p).target := isOpen_extChartAt_target p
  have hsrco : IsOpen (extChartAt I p).source := isOpen_extChartAt_source p
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (extChartAt I p p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (htgto.mem_nhds htgt)
  have hzU : ∀ᶠ z in 𝓝 (extChartAt I p p),
      (extChartAt I p).symm z ∈ U ∧ z ∈ (extChartAt I p).target := by
    have hU : U ∈ 𝓝 ((extChartAt I p).symm (extChartAt I p p)) := by
      rw [hpe]; exact hUo.mem_nhds hp
    exact Filter.Eventually.and (hsymm.continuousAt.preimage_mem_nhds hU) (htgto.mem_nhds htgt)
  -- the flow equation, read in the chart
  have hode : ∀ y ∈ U, ∀ t, φ y t ∈ (extChartAt I p).source →
      HasDerivAt (fun t => extChartAt I p (φ y t))
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (φ y t) (X (φ y t))) t := by
    intro y hy t ht
    have hed : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (φ y t) :=
      mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using ht)
    have h2 := hasDerivAt_of_hasMFDerivAt_real (hed.hasMFDerivAt.comp t (hc y hy t))
    exact h2.congr_deriv (clm_comp_smulRight_one_apply _ _)
  have hF0 : ∀ᶠ z in 𝓝 (extChartAt I p p), chartFlow I p φ z 0 = z := by
    filter_upwards [hzU] with z hz
    change extChartAt I p (φ ((extChartAt I p).symm z) 0) = z
    rw [h0 _ hz.1, (extChartAt I p).right_inv hz.2]
  have hflow : ∀ᶠ z in 𝓝 (extChartAt I p p),
      HasDerivAt (chartFlow I p φ z) (chartField p X (chartFlow I p φ z 0)) 0 := by
    filter_upwards [hzU] with z hz
    have hs : φ ((extChartAt I p).symm z) 0 ∈ (extChartAt I p).source := by
      rw [h0 _ hz.1]; exact (extChartAt I p).map_target hz.2
    have h1 := hode _ hz.1 0 hs
    change HasDerivAt (fun t => extChartAt I p (φ ((extChartAt I p).symm z) t))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p)
        ((extChartAt I p).symm (extChartAt I p (φ ((extChartAt I p).symm z) 0)))
        (X ((extChartAt I p).symm (extChartAt I p (φ ((extChartAt I p).symm z) 0))))) 0
    rw [(extChartAt I p).left_inv hs]
    exact h1
  -- joint smoothness in the chart
  have hpair : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : E × ℝ => ((extChartAt I p).symm q.1, q.2)) (extChartAt I p p, 0) :=
    (hsymm.comp (extChartAt I p p, (0 : ℝ)) contMDiffAt_fst).prodMk contMDiffAt_snd
  have hΦ : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : E × ℝ => φ ((extChartAt I p).symm q.1) q.2) (extChartAt I p p, 0) :=
    (contMDiffAt_flow hUo hsm hp 0).comp_of_eq hpair (by simp)
  have hFs' : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun q : E × ℝ => chartFlow I p φ q.1 q.2) (extChartAt I p p, 0) :=
    (contMDiffAt_extChartAt (I := I) (x := p)).comp_of_eq hΦ (by simp [h0 p hp])
  have hFs : ContDiffAt ℝ 2 (fun q : E × ℝ => chartFlow I p φ q.1 q.2)
      (extChartAt I p p, 0) := by
    have h : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞
        (fun q : E × ℝ => chartFlow I p φ q.1 q.2) (extChartAt I p p, 0) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hFs'
    exact (contMDiffAt_iff_contDiffAt.mp h).of_le (by simp)
  have hE := FlowPreservesFieldProof.hasDerivAt_fderiv_flow_apply hFs hF0 hflow
    (differentiableAt_chartField p hX) (differentiableAt_chartField p hY)
  rw [lieBracket_chartField_eq_zero p (hbr p hp)] at hE
  -- identify the chart expression with the manifold one, for small `s`
  have hFp : ∀ s, chartFlow I p φ (extChartAt I p p) s = extChartAt I p (φ p s) := by
    intro s
    change extChartAt I p (φ ((extChartAt I p).symm (extChartAt I p p)) s) = _
    rw [hpe]
  have hcont : ContinuousAt (φ p) 0 := (hc p hp).continuous.continuousAt
  have hsrc0 : ∀ᶠ s in 𝓝 (0 : ℝ), φ p s ∈ (extChartAt I p).source := by
    have : (extChartAt I p).source ∈ 𝓝 (φ p 0) := by
      rw [h0 p hp]; exact hsrco.mem_nhds hsrc
    exact hcont.preimage_mem_nhds this
  have hGev : ∀ᶠ q in 𝓝 (extChartAt I p p, (0 : ℝ)),
      ContDiffAt ℝ 2 (fun q : E × ℝ => chartFlow I p φ q.1 q.2) q := hFs.eventually (by simp)
  have hcs : Tendsto (fun s : ℝ => (chartFlow I p φ (extChartAt I p p) s, -s)) (𝓝 0)
      (𝓝 (extChartAt I p p, 0)) := by
    have h1 : ContinuousAt (fun s : ℝ => (chartFlow I p φ (extChartAt I p p) s, -s)) 0 :=
      (hflow.self_of_nhds.continuousAt).prodMk continuousAt_neg
    have h2 := h1.tendsto
    rwa [hF0.self_of_nhds, neg_zero] at h2
  have hA := isInvertible_mfderiv_extChartAt (I := I) (x := p) hsrc
  have hAG : HasDerivAt (fun s : ℝ => toE (mfderiv I 𝓘(ℝ, E) (extChartAt I p) p)
      (mfderiv I I (fun y => φ y (-s)) (φ p s) (Y (φ p s)))) 0 0 := by
    refine hE.congr_of_eventuallyEq ?_
    filter_upwards [hsrc0, hcs.eventually hGev] with s hs hGs
    change (mfderiv I 𝓘(ℝ, E) (extChartAt I p) p
      (mfderiv I I (fun y => φ y (-s)) (φ p s) (Y (φ p s))) : E) = _
    have hq : φ p s ∈ U := hmem p hp s
    have hback : φ (φ p s) (-s) = p := by
      rw [flow_add hX h0 hc hmem hp, add_neg_cancel, h0 p hp]
    have hed : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) p :=
      mdifferentiableAt_extChartAt (mem_chart_source H p)
    have hedq : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (φ p s) :=
      mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hs)
    have hFd0 := (hGs.differentiableAt (by norm_num)).hasFDerivAt
    have hFd1 := hFd0.comp (chartFlow I p φ (extChartAt I p p) s)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (chartFlow I p φ (extChartAt I p p) s) (-s))
    have hFd : DifferentiableAt ℝ (fun z => chartFlow I p φ z (-s))
        (chartFlow I p φ (extChartAt I p p) s) :=
      hFd1.differentiableAt
    rw [hFp] at hFd ⊢
    have hev : (extChartAt I p ∘ fun y => φ y (-s)) =ᶠ[𝓝 (φ p s)]
        ((fun z => chartFlow I p φ z (-s)) ∘ extChartAt I p) := by
      filter_upwards [hsrco.mem_nhds hs] with y hy
      change extChartAt I p (φ y (-s)) =
        extChartAt I p (φ ((extChartAt I p).symm (extChartAt I p y)) (-s))
      rw [(extChartAt I p).left_inv hy]
    rw [← mfderiv_comp_apply_of_eq _ hed (mdifferentiableAt_flow_slice hUo hsm hq (-s)) hback,
      mfderiv_apply_eq_of_eventuallyEq hev,
      mfderiv_comp_apply_of_eq _ (mdifferentiableAt_iff_differentiableAt.mpr hFd) hedq rfl,
      mfderiv_eq_fderiv]
    change _ = fderiv ℝ (fun z => chartFlow I p φ z (-s)) (extChartAt I p (φ p s))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm (extChartAt I p (φ p s)))
        (Y ((extChartAt I p).symm (extChartAt I p (φ p s)))))
    rw [(extChartAt I p).left_inv hs]
    rfl
  exact hasDerivAt_of_isInvertible_comp (isInvertible_toE hA) hAG

/-- **The flow of `X` preserves `Y`** (Lee, Thm. 9.42): `dφ_t (Y x) = Y (φ_t x)`. -/
theorem flowPreservesField_apply (hUo : IsOpen U)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)))
    (hbr : ∀ x ∈ U, VectorField.mlieBracket I X Y x = 0)
    (h0 : ∀ x ∈ U, φ x 0 = x) (hc : ∀ x ∈ U, IsMIntegralCurve (φ x) X)
    (hmem : ∀ x ∈ U, ∀ t, φ x t ∈ U)
    (hsm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (U ×ˢ univ))
    {x : M} (hx : x ∈ U) (t : ℝ) :
    mfderiv I I (fun y => φ y t) x (Y x) = Y (φ x t) := by
  have hadd : ∀ {y : M}, y ∈ U → ∀ s t : ℝ, φ (φ y s) t = φ y (s + t) :=
    fun hy s t => flow_add hX h0 hc hmem hy s t
  have hsl : ∀ {y : M}, y ∈ U → ∀ t : ℝ, MDifferentiableAt I I (fun y => φ y t) y :=
    fun hy t => mdifferentiableAt_flow_slice hUo hsm hy t
  set W : ℝ → E := fun τ => (mfderiv I I (fun y => φ y (-τ)) (φ x τ) (Y (φ x τ)) : E)
    with hWdef
  have hW : ∀ τ, HasDerivAt W 0 τ := by
    intro τ
    have hp := hmem x hx τ
    have hG := hasDerivAt_pullback_field hUo hX hY hbr h0 hc hmem hsm hp
    have h1 := hasDerivAt_clm_shift (toE (mfderiv I I (fun y => φ y (-τ)) (φ x τ))) τ hG
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
    have hq : φ x σ = φ (φ x τ) (σ - τ) := by
      rw [hadd hx]; congr 1; ring
    have hqU : φ (φ x τ) (σ - τ) ∈ U := hmem _ hp _
    have hev : (fun y => φ y (-σ)) =ᶠ[𝓝 (φ (φ x τ) (σ - τ))]
        ((fun y => φ y (-τ)) ∘ fun y => φ y (-(σ - τ))) := by
      filter_upwards [hUo.mem_nhds hqU] with y hy
      change φ y (-σ) = φ (φ y (-(σ - τ))) (-τ)
      rw [hadd hy]; congr 1; ring
    have hback : φ (φ (φ x τ) (σ - τ)) (-(σ - τ)) = φ x τ := by
      rw [hadd hp, add_neg_cancel, h0 _ hp]
    change (mfderiv I I (fun y => φ y (-σ)) (φ x σ) (Y (φ x σ)) : E) = _
    rw [hq, mfderiv_apply_eq_of_eventuallyEq hev,
      mfderiv_comp_apply_of_eq _ (hsl hp (-τ)) (hsl hqU _) hback]
    rfl
  have hWt : W t = W 0 :=
    is_const_of_deriv_eq_zero (fun τ => (hW τ).differentiableAt) (fun τ => (hW τ).deriv) t 0
  have hW0 : W 0 = Y x := by
    change (mfderiv I I (fun y => φ y (-0)) (φ x 0) (Y (φ x 0)) : E) = Y x
    have hev : (fun y => φ y (-0)) =ᶠ[𝓝 x] id := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      rw [neg_zero]; exact h0 y hy
    rw [h0 x hx, mfderiv_apply_eq_of_eventuallyEq hev, mfderiv_id]
    rfl
  have hxt : φ x t ∈ U := hmem x hx t
  have hback : φ (φ x t) (-t) = x := by rw [hadd hx, add_neg_cancel, h0 x hx]
  have hev : ((fun y => φ y t) ∘ fun y => φ y (-t)) =ᶠ[𝓝 (φ x t)] id := by
    filter_upwards [hUo.mem_nhds hxt] with y hy
    change φ (φ y (-t)) t = y
    rw [hadd hy, neg_add_cancel, h0 y hy]
  have key : (mfderiv I I (fun y => φ y t) x (W t) : E) = Y (φ x t) := by
    change (mfderiv I I (fun y => φ y t) x
      (mfderiv I I (fun y => φ y (-t)) (φ x t) (Y (φ x t))) : E) = _
    rw [← mfderiv_comp_apply_of_eq _ (hsl hx t) (hsl hxt (-t)) hback,
      mfderiv_apply_eq_of_eventuallyEq hev, mfderiv_id]
    rfl
  rw [hWt, hW0] at key
  exact key

end Manifold

/-- **`FlowPreservesFieldStatement` holds** (Lee, *Introduction to Smooth Manifolds*, 2nd ed.,
Prop. 9.41 and Thm. 9.42). -/
theorem flowPreservesField : FlowPreservesFieldStatement.{u} := by
  intro E _ _ _ H _ I _ M _ _ _ _ X Y U φ hUo hX hY hbr h0 hc hmem hsm x hx t
  exact flowPreservesField_apply hUo hX hY hbr h0 hc hmem hsm hx t

/-- **Commuting complete vector fields generate a smooth action**, unconditionally. -/
theorem commutingFlowAction : CommutingFlowActionStatement.{u} :=
  CommutingFlowActionProof.commutingFlowAction flowPreservesField

/-- The frozen statement at universe `0`, unconditionally. -/
theorem commutingFlowAction₀ : CommutingFlowActionStatement.{0} :=
  CommutingFlowActionProof.commutingFlowAction₀ flowPreservesField

end FlowPreservesFieldProof

end RicciFlow.Analysis.Manifold
