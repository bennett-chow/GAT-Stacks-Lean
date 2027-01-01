import IndexTheory.Integration.ProductVolume4

/-!
# Differential forms on a product collar

For a manifold `Y` and the product `Y × ℝ`: restriction of forms to slices `Y × {t}` and pullback
from `Y`, compatible with addition, scaling, wedge products and the exterior derivative; the time
function and `dt`; interior products with smooth vector fields; the field `∂_t` and normal parts
`ι_{∂_t} ω`; and the pointwise splitting `ω = π*α + dt ∧ β`, so that a form is determined by its
slices and the slices of its normal part.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section CollarSlices
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

omit [IsManifold I ∞ Y] in
theorem contMDiff_slice (t : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun y : Y => (y, t)) :=
  contMDiff_id.prodMk contMDiff_const

/-- Restriction of a form on the product `Y × ℝ` to the slice `Y × {t}` (pullback along
`y ↦ (y, t)`): the tangential part at time `t`. -/
def slice (t : ℝ) {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    DifferentialForm I Y k :=
  DifferentialForm.pullback (fun y : Y => (y, t)) (contMDiff_slice t) w

/-- Pullback of a form on `Y` to the product along the projection. -/
def lift {k : ℕ} (α : DifferentialForm I Y k) : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k :=
  DifferentialForm.pullback Prod.fst contMDiff_fst α

theorem slice_add (t : ℝ) {k : ℕ} (w v₂ : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    slice t (w + v₂) = slice t w + slice t v₂ :=
  DifferentialForm.pullback_add _ _ w v₂

theorem slice_smul (t c : ℝ) {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    slice t (c • w) = c • slice t w :=
  DifferentialForm.pullback_smul c _ _ w

/-- The slice of a lifted form is the form itself. -/
theorem slice_lift (t : ℝ) {k : ℕ} (α : DifferentialForm I Y k) : slice t (lift α) = α := by
  unfold slice lift
  rw [← DifferentialForm.pullback_comp]
  exact DifferentialForm.pullback_id α

/-- Slices commute with wedge products. -/
theorem slice_wedge (t : ℝ) {k l : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
    (v₂ : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) l) :
    slice t (DifferentialForm.wedge w v₂) = DifferentialForm.wedge (slice t w) (slice t v₂) :=
  DifferentialForm.pullback_wedge _ _ w v₂

/-- The time function `t` on the product as a zero-form. -/
def timeFunction : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 :=
  DifferentialForm.ofFunction Prod.snd contMDiff_snd

theorem slice_timeFunction (t : ℝ) :
    slice t (timeFunction (I := I) (Y := Y)) =
      DifferentialForm.ofFunction (fun _ : Y => t) contMDiff_const := by
  apply ContMDiffSection.ext
  intro y
  ext v
  simp only [slice, timeFunction, DifferentialForm.pullback_apply]
  rfl

variable [I.Boundaryless]

/-- Slices commute with the exterior derivative: the tangential part of `dw` is `d_Y` of the
tangential part of `w`. -/
theorem slice_exteriorDerivative (t : ℝ) {k : ℕ}
    (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    slice t (DifferentialForm.exteriorDerivative w) =
      DifferentialForm.exteriorDerivative (slice t w) :=
  DifferentialForm.exteriorDerivative_pullback _ _ w

/-- The one-form `dt` on the product. -/
def dt : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 :=
  DifferentialForm.exteriorDerivative (timeFunction (I := I) (Y := Y))

/-- The tangential part of `dt` vanishes on every slice. -/
theorem slice_dt (t : ℝ) : slice t (dt (I := I) (Y := Y)) = 0 := by
  rw [dt, slice_exteriorDerivative, slice_timeFunction]
  apply ContMDiffSection.ext
  intro y
  ext v
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  change (DifferentialForm.exteriorDerivative
    (DifferentialForm.ofFunction (IM := I) (fun _ : Y => t) contMDiff_const) y).toFun
      (fun _ : Fin 1 => v 0) = 0
  rw [DifferentialForm.exteriorDerivative_ofFunction_apply]
  simp [mvfderiv]

/-- The tangential part of `dt ∧ v₂` vanishes: forms divisible by `dt` are purely normal. -/
theorem slice_dt_wedge (t : ℝ) {l : ℕ}
    (v₂ : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) l) :
    slice t (DifferentialForm.wedge (dt (I := I) (Y := Y)) v₂) = 0 := by
  rw [slice_wedge, slice_dt,
    show (0 : DifferentialForm I Y 1) = (0 : ℝ) • (0 : DifferentialForm I Y 1) from
      (zero_smul ℝ _).symm, DifferentialForm.smul_wedge, zero_smul]

end Collar

end CollarSlices

section InteriorProduct
open Set Filter
open scoped Manifold ContDiff Topology

namespace Collar

private theorem contDiff_curryLeft {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    (k : ℕ) : ContDiff ℝ ∞ (fun f : EM [⋀^Fin (k + 1)]→L[ℝ] ℝ => f.curryLeft) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (F := EM →L[ℝ] EM [⋀^Fin k]→L[ℝ] ℝ) (n := ∞)
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := EM) (F := ℝ) (n := k)).toContinuousLinearMap

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
  DifferentialGeometry.normedAddCommGroupTangentSpace DifferentialGeometry.normedSpaceTangentSpace

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- **Interior product** `ι_X ω` of a differential form with a smooth vector field:
`(ι_X ω)(x)(v₁, …, v_k) = ω(x)(X x, v₁, …, v_k)`. -/
def interior {k : ℕ} (X : ∀ x : M, TangentSpace IM x)
    (hX : ContMDiff IM IM.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle IM M)))
    (w : DifferentialForm IM M (k + 1)) : DifferentialForm IM M k :=
  ⟨fun x => (w x).curryLeft (X x), by
    intro x₀
    let T := trivializationAt EM (TangentSpace IM) x₀
    refine (Bundle.Trivialization.contMDiffAt_section_iff (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
        (Bundle.Trivial M ℝ)) x₀)
      (mem_baseSet_trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀)).mpr ?_
    have hw : ContMDiffAt IM 𝓘(ℝ, EM [⋀^Fin (k + 1)]→L[ℝ] ℝ) ∞
        (fun x : M => (trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x₀ ⟨x, w x⟩).2) x₀ :=
      (Bundle.Trivialization.contMDiffAt_section_iff
        (trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x₀)
        (mem_baseSet_trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x₀)).mp (w.contMDiff_toFun x₀)
    have hXl : ContMDiffAt IM 𝓘(ℝ, EM) ∞ (fun x : M => (T ⟨x, X x⟩).2) x₀ :=
      (Bundle.Trivialization.contMDiffAt_section_iff T
        (mem_baseSet_trivializationAt EM (TangentSpace IM) x₀)).mp (hX x₀)
    have hcur : ContMDiffAt IM 𝓘(ℝ, EM →L[ℝ] EM [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun x : M => ContinuousAlternatingMap.curryLeft
          ((trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
            (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
              (Bundle.Trivial M ℝ)) x₀ ⟨x, w x⟩).2)) x₀ := by
      exact (contDiff_curryLeft (EM := EM) k).contMDiff.contMDiffAt.comp x₀ hw
    refine (hcur.clm_apply hXl).congr_of_eventuallyEq ?_
    filter_upwards [T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EM (TangentSpace IM) x₀)]
      with x hx
    change (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀ ⟨x, (w x).curryLeft (X x)⟩).2 =
      ((trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀ ⟨x, w x⟩).2).curryLeft ((T ⟨x, X x⟩).2)
    erw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply,
      DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
    have hS : (Bundle.Trivialization.symmL ℝ T x) ((T ⟨x, X x⟩).2) = X x := by
      rw [Bundle.Trivialization.symmL_apply T hx, Bundle.Trivialization.symm_apply_apply_mk T hx]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    refine congrArg (fun u => (w x) u) (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
      exact hS.symm
    · simp⟩

@[simp] theorem interior_apply {k : ℕ} (X : ∀ x : M, TangentSpace IM x)
    (hX : ContMDiff IM IM.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle IM M)))
    (w : DifferentialForm IM M (k + 1)) (x : M) :
    interior X hX w x = (w x).curryLeft (X x) := rfl

/-- Contracting twice with the same vector field gives zero. -/
theorem interior_interior {k : ℕ} (X : ∀ x : M, TangentSpace IM x)
    (hX : ContMDiff IM IM.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle IM M)))
    (w : DifferentialForm IM M (k + 2)) :
    interior X hX (interior X hX w) = 0 := by
  apply ContMDiffSection.ext
  intro x
  exact ContinuousAlternatingMap.curryLeft_same (w x) (X x)

end Collar

end InteriorProduct

section TimeField
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- The coordinate vector field `∂_t` on the product `Y × ℝ`. -/
def dtField (p : Y × ℝ) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p := ((0 : E), (1 : ℝ))

theorem contMDiff_dtField :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun p : Y × ℝ => (⟨p, dtField p⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ))) := by
  have : IsManifold I 1 Y := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have h1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun p : Y × ℝ => (⟨p.1, (0 : E)⟩ : TangentBundle I Y)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : Y → Type _)).comp contMDiff_fst
  have hR : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro t₀
    refine (Bundle.Trivialization.contMDiffAt_section_iff
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀)
      (mem_baseSet_trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀)).mpr ?_
    have h : (fun t : ℝ => (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀
        ⟨t, (1 : ℝ)⟩).2) = fun _ => (1 : ℝ) := by
      funext t
      rw [trivializationAt_model_space_apply]
    rw [h]
    exact contMDiffAt_const
  have h2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : Y × ℝ => (⟨p.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    hR.comp contMDiff_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := I) (M := Y) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).comp (h1.prodMk h2)

/-- The normal part `ι_{∂_t} ω` of a form on the product. -/
def normal {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) :
    DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k :=
  interior dtField contMDiff_dtField w

theorem normal_apply {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1))
    (p : Y × ℝ) : normal w p = (w p).curryLeft ((0 : E), (1 : ℝ)) := rfl

theorem normal_normal {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 2)) :
    normal (normal w) = 0 :=
  interior_interior _ _ w

end Collar

end TimeField

section CollarSplitting
open Set
open scoped Manifold ContDiff Topology

namespace Collar

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tangential projection `(a, s) ↦ (a, 0)` of `E × ℝ`. -/
def tangentialProj : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod 0

/-- The time covector `(a, s) ↦ s`. -/
def timeCovector : E × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ

@[simp] theorem tangentialProj_apply (v : E × ℝ) : tangentialProj v = (v.1, 0) := rfl

@[simp] theorem timeCovector_apply (v : E × ℝ) : timeCovector v = v.2 := rfl

/-- **Splitting criterion.** Two alternating forms on `E × ℝ` agree if they agree on tangential
tuples and on tuples whose first vector is `(0, 1)` and whose others are tangential. -/
theorem alternating_eq_of_split [FiniteDimensional ℝ E] {k : ℕ}
    (w₁ w₂ : (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (h1 : ∀ x : Fin (k + 1) → E, w₁ (fun i => (x i, 0)) = w₂ (fun i => (x i, 0)))
    (h2 : ∀ u : Fin k → E, w₁ (Fin.cons ((0 : E), (1 : ℝ)) (fun i => (u i, 0))) =
      w₂ (Fin.cons ((0 : E), (1 : ℝ)) (fun i => (u i, 0)))) :
    w₁ = w₂ := by
  classical
  let b₀ := Module.finBasis ℝ E
  let b := b₀.prod (Module.Basis.singleton Unit ℝ)
  have hbl : ∀ i, b (Sum.inl i) = (b₀ i, 0) := fun i => by
    ext <;> simp [b, Module.Basis.prod_apply]
  have hbr : ∀ u, b (Sum.inr u) = ((0 : E), (1 : ℝ)) := fun u => by
    ext <;> simp [b, Module.Basis.prod_apply]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro v hv
  change w₁ (fun i => b (v i)) = w₂ (fun i => b (v i))
  by_cases hex : ∃ p, ∃ u, v p = Sum.inr u
  · obtain ⟨p, u, hp⟩ := hex
    have hother : ∀ j, ∃ i, v (p.succAbove j) = Sum.inl i := by
      intro j
      rcases hvj : v (p.succAbove j) with i | u'
      · exact ⟨i, rfl⟩
      · exfalso
        have : v (p.succAbove j) = v p := by rw [hvj, hp, Subsingleton.elim u' u]
        exact Fin.succAbove_ne p j (hv this)
    choose f hf using hother
    let x : Fin (k + 1) → E × ℝ := fun i => b (v i)
    have hcons : Fin.cons (x p) (p.removeNth x) = x ∘ p.cycleRange.symm :=
      Fin.cons_removeNth_eq_comp_cycleRange_symm x p
    have hxp : x p = ((0 : E), (1 : ℝ)) := by simp only [x, hp, hbr]
    have hrem : p.removeNth x = fun j => (b₀ (f j), (0 : ℝ)) := by
      funext j
      simp only [Fin.removeNth, x, hf, hbl]
    have key : ∀ w : (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        w (x ∘ p.cycleRange.symm) = Equiv.Perm.sign p.cycleRange.symm • w x :=
      fun w => w.toAlternatingMap.map_perm x p.cycleRange.symm
    have e1 := key w₁
    have e2 := key w₂
    rw [← hcons, hxp, hrem] at e1 e2
    have h := h2 (fun j => b₀ (f j))
    rw [e1, e2] at h
    have hs := congrArg (fun z : ℝ => Equiv.Perm.sign p.cycleRange.symm • z) h
    simp only [smul_smul, Int.units_mul_self, one_smul] at hs
    exact hs
  · push Not at hex
    have hin : ∀ i, ∃ j, v i = Sum.inl j := by
      intro i
      rcases hvi : v i with j | u
      · exact ⟨j, rfl⟩
      · exact absurd hvi (hex i u)
    choose f hf using hin
    have hx : (fun i => b (v i)) = fun i => (b₀ (f i), (0 : ℝ)) := by
      funext i
      rw [hf, hbl]
    rw [hx]
    exact h1 _

/-- **Pointwise splitting** of an alternating form on `E × ℝ`:
`w = w ∘ P + dt ∧ ι_{∂_t} w` with `P(a, s) = (a, 0)`, written with `uncurryFin`. -/
theorem alternating_split [FiniteDimensional ℝ E] {k : ℕ} (w : (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    w = w.compContinuousLinearMap tangentialProj +
      ContinuousAlternatingMap.uncurryFin
        (timeCovector.smulRight (w.curryLeft ((0 : E), (1 : ℝ)))) := by
  apply alternating_eq_of_split
  · intro x
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.uncurryFin_apply]
    simp
    rfl
  · intro u
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.uncurryFin_apply, Fin.sum_univ_succ]
    have hz : w (tangentialProj ∘ Fin.cons ((0 : E), (1 : ℝ)) (fun i => (u i, (0 : ℝ)))) = 0 := by
      apply w.map_coord_zero 0
      simp
    rw [hz]
    simp [Fin.removeNth_zero]
    rfl

end Algebra

section Forms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Y] in
theorem mfderiv_sliceMap (t : ℝ) (y : Y) (v : TangentSpace I y) :
    mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : Y => (y, t)) y v = ((v : E), (0 : ℝ)) := by
  have h := (hasMFDerivAt_id (I := I) y).prodMk (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) t y)
  show mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : Y => (id y, t)) y v = _
  rw [h.mfderiv]
  rfl

omit [FiniteDimensional ℝ E] in
theorem slice_apply_apply (t : ℝ) {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
    (y : Y) (x : Fin k → TangentSpace I y) :
    slice t w y x = w (y, t) (fun i => ((x i : E), (0 : ℝ))) := by
  simp only [slice, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact mfderiv_sliceMap t y (x i)

/-- **A form on the product is determined by the slices of itself and of its normal part.** -/
theorem eq_of_slice_normal {k : ℕ} (w₁ w₂ : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1))
    (h1 : ∀ t, slice t w₁ = slice t w₂) (h2 : ∀ t, slice t (normal w₁) = slice t (normal w₂)) :
    w₁ = w₂ := by
  apply ContMDiffSection.ext
  rintro ⟨y, t⟩
  refine alternating_eq_of_split (E := E) (w₁ (y, t)) (w₂ (y, t)) (fun x => ?_) (fun u => ?_)
  · have h : slice t w₁ y (fun i => (x i : TangentSpace I y)) =
        slice t w₂ y (fun i => (x i : TangentSpace I y)) := by rw [h1 t]
    exact (slice_apply_apply t w₁ y _).symm.trans (h.trans (slice_apply_apply t w₂ y _))
  · have h : slice t (normal w₁) y (fun i => (u i : TangentSpace I y)) =
        slice t (normal w₂) y (fun i => (u i : TangentSpace I y)) := by rw [h2 t]
    exact (slice_apply_apply t (normal w₁) y _).symm.trans
      (h.trans (slice_apply_apply t (normal w₂) y _))

end Forms

end Collar

end CollarSplitting

end IndexTheory
