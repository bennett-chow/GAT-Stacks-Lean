import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import DifferentialGeometry.Analysis.Calculus.Derivative.ParametricIntervalIntegral

/-! # The Poincaré lemma for model differential forms on star-shaped open sets

A model differential `n`-form on a real normed space `E` is a map
`ω : E → E [⋀^Fin n]→L[ℝ] ℝ`, with exterior derivative Mathlib's `extDeriv`.

For an apex `c` we define the cone (homotopy) operator
`(coneOp c ω)(x)(v₁, …, vₙ) = ∫₀¹ tⁿ ω(c + t (x - c))(x - c, v₁, …, vₙ) dt`
and prove, on an open set `U` star-shaped with respect to `c`:

* `contDiffOn_coneOp`: `coneOp c ω` is smooth on `U` when `ω` is;
* `extDeriv_coneOp_add_coneOp_extDeriv`: the homotopy formula
  `d (K ω) + K (d ω) = ω` on `U`, for `ω` of class `C¹` and of positive degree;
* `exists_extDeriv_eq_of_starConvex`: a closed smooth form of positive degree is exact on `U`,
  with a smooth primitive (Poincaré lemma); `exists_extDeriv_eq_of_convex` is the convex case.

Smoothness of the parametric integral is proved in general
(`contDiffOn_intervalIntegral_of_tube`), using the tube lemma and
`DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt`.
No finite-dimensionality of `E` is needed.
-/

noncomputable section

open Set ContinuousAlternatingMap

namespace IndexTheory.DeRham

section Algebra

/-- Removing entry `i + 1` from `u :: v` gives `u :: (v with entry i removed)`. -/
theorem removeNth_succ_vecCons {E : Type*} {n : ℕ} (u : E) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    Fin.removeNth i.succ (Matrix.vecCons u v) = Matrix.vecCons u (Fin.removeNth i v) :=
  Fin.cons_comp_succ_succAbove u v i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear map `A ↦ A.curryLeft`. -/
noncomputable abbrev curryLeftCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  (curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := n)).toContinuousLinearMap

/-- Interior product with `u`: insert `u` as the first argument of an alternating form,
`A ↦ (v ↦ A (u, v₁, …, vₙ))`, as a continuous linear map. -/
def insertLeftCLM (u : E) (n : ℕ) :
    (E [⋀^Fin (n + 1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin n]→L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ (E [⋀^Fin n]→L[ℝ] ℝ) u).comp (curryLeftCLM E n)

@[simp]
theorem insertLeftCLM_apply (u : E) (n : ℕ) (A : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    insertLeftCLM u n A = A.curryLeft u :=
  rfl

/-- Cartan-type identity at the level of linear algebra: for `D : E →L (alternating (n+1)-forms)`
(think of `D` as the derivative of a form) and a vector `u`,
`alt (ι_u ∘ D) + ι_u (alt D) = D u`. -/
theorem alternatizeUncurryFin_insertLeft_comp_add {n : ℕ}
    (D : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (u : E) :
    alternatizeUncurryFin ((insertLeftCLM u n).comp D) +
      (alternatizeUncurryFin D).curryLeft u = D u := by
  ext v
  rw [ContinuousAlternatingMap.add_apply, alternatizeUncurryFin_apply, curryLeft_apply_apply,
    alternatizeUncurryFin_apply, Fin.sum_univ_succ (n := n + 1)]
  simp [removeNth_succ_vecCons, pow_succ]

/-- The pointwise identity behind `d K + K d = id`. -/
theorem cone_integrand_identity {n : ℕ} (A : E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (D : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (u : E) (t : ℝ) :
    alternatizeUncurryFin (t ^ n • (A.curryLeft + t • (insertLeftCLM u n).comp D)) +
        t ^ (n + 1) • (alternatizeUncurryFin D).curryLeft u =
      ((n + 1 : ℝ) * t ^ n) • A + t ^ (n + 1) • D u := by
  rw [alternatizeUncurryFin_smul, alternatizeUncurryFin_add, alternatizeUncurryFin_smul,
    alternatizeUncurryFin_curryLeft, ← alternatizeUncurryFin_insertLeft_comp_add D u,
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  module

end Algebra

section ParamIntegral

universe u

/-- The partial derivative in the first variable of a map on `E × ℝ`. -/
theorem fderiv_partial_fst_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F} {p : E × ℝ}
    (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun y => g (y, p.2)) p.1 = (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
  (hg.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv

/-- The first-variable partial derivative of a smooth map on an open set is smooth. -/
theorem contDiffOn_fderiv_partial_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F} {W : Set (E × ℝ)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ => fderiv ℝ (fun y => g (y, p.2)) p.1) W := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E ℝ)) W :=
    (hg.fderiv_of_isOpen hW ENat.coe_top_add_one.le).clm_comp contDiffOn_const
  exact h1.congr fun p hp =>
    fderiv_partial_fst_eq ((hg.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp))

/-- The first-variable partial derivative of a `C¹` map on an open set is continuous. -/
theorem continuousOn_fderiv_partial_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F} {W : Set (E × ℝ)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ 1 g W) :
    ContinuousOn (fun p : E × ℝ => fderiv ℝ (fun y => g (y, p.2)) p.1) W := by
  have h1 : ContinuousOn (fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E ℝ)) W :=
    (hg.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const
  exact h1.congr fun p hp =>
    fderiv_partial_fst_eq ((hg.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero)

/-- If `{x₀} × [0,1]` lies in the open set where `g` is `C¹`, the partial derivative
`t ↦ ∂ₓ g (x₀, t)` is integrable on `[0,1]`. -/
theorem intervalIntegrable_fderiv_partial_of_tube {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F}
    {W : Set (E × ℝ)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ 1 g W) {x₀ : E} (hx₀ : ∀ t ∈ Icc (0 : ℝ) 1, (x₀, t) ∈ W) :
    IntervalIntegrable (fun t => fderiv ℝ (fun y => g (y, t)) x₀) MeasureTheory.volume 0 1 :=
  ((continuousOn_fderiv_partial_fst hW hg).comp
    (continuous_const.prodMk continuous_id).continuousOn
    fun t ht => hx₀ t ht).intervalIntegrable_of_Icc zero_le_one

/-- Differentiation under the integral sign: if `g` is `C¹` on an open set containing
`{x₀} × [0,1]`, then `x ↦ ∫₀¹ g (x, t) dt` has derivative `∫₀¹ ∂ₓ g (x₀, t) dt` at `x₀`. -/
theorem hasFDerivAt_intervalIntegral_of_tube {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F}
    {W : Set (E × ℝ)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ 1 g W) {x₀ : E} (hx₀ : ∀ t ∈ Icc (0 : ℝ) 1, (x₀, t) ∈ W) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, g (x, t))
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => g (y, t)) x₀) x₀ := by
  obtain ⟨V, S, hV, hS, hxV, hIS, hVS⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW
      (by
        rintro ⟨y, t⟩ ⟨hy, ht⟩
        rw [mem_singleton_iff] at hy
        subst hy
        exact hx₀ t ht)
  exact DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt (fun x t => g (x, t)) V hV
    0 1 S hS (by rwa [uIcc_of_le zero_le_one]) x₀ (hxV (mem_singleton x₀)) (hg.mono hVS)

/-- Finite-order step for `contDiffOn_intervalIntegral_of_tube` (induction on the order,
for all target spaces in the universe of `E`). -/
theorem contDiffOn_intervalIntegral_of_tube_nat {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set (E × ℝ)} (hW : IsOpen W) {U : Set E} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (m : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E × ℝ → F),
      ContDiffOn ℝ (⊤ : ℕ∞) g W → ContDiffOn ℝ m (fun x => ∫ t in (0 : ℝ)..1, g (x, t)) U := by
  induction m with
  | zero =>
    intro F _ _ g hg
    refine contDiffOn_zero.mpr fun x hx => ?_
    exact (hasFDerivAt_intervalIntegral_of_tube hW (hg.of_le (by simp))
      (hUW x hx)).continuousAt.continuousWithinAt
  | succ m ih =>
    intro F _ _ g hg
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hasFDerivAt_intervalIntegral_of_tube hW (hg.of_le (by simp))
      (hUW x hx)).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (fun p : E × ℝ => fderiv ℝ (fun y => g (y, p.2)) p.1)
      (contDiffOn_fderiv_partial_fst hW hg)).congr
      fun x hx => (hasFDerivAt_intervalIntegral_of_tube hW (hg.of_le (by simp)) (hUW x hx)).fderiv

/-- If `g` is smooth on an open set `W ⊆ E × ℝ` containing `U × [0,1]`, then
`x ↦ ∫₀¹ g (x, t) dt` is smooth on the open set `U`. -/
theorem contDiffOn_intervalIntegral_of_tube {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F}
    {W : Set (E × ℝ)} (hW : IsOpen W) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W) {U : Set E}
    (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, g (x, t)) U :=
  contDiffOn_infty.mpr fun m => contDiffOn_intervalIntegral_of_tube_nat hW hU hUW m g hg

end ParamIntegral

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integrand of the cone operator, as a function of `(x, t)`. -/
def coneIntegrand {n : ℕ} (c : E) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (p : E × ℝ) :
    E [⋀^Fin n]→L[ℝ] ℝ :=
  p.2 ^ n • (ω (c + p.2 • (p.1 - c))).curryLeft (p.1 - c)

/-- The cone (homotopy) operator with apex `c`:
`(K ω)(x)(v₁, …, vₙ) = ∫₀¹ tⁿ ω(c + t (x - c))(x - c, v₁, …, vₙ) dt`. -/
def coneOp {n : ℕ} (c : E) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (x : E) :
    E [⋀^Fin n]→L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, coneIntegrand c ω (x, t)

/-- Unfolded form of the cone operator. -/
theorem coneOp_apply {n : ℕ} (c : E) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (x : E) :
    coneOp c ω x = ∫ t in (0 : ℝ)..1, t ^ n • (ω (c + t • (x - c))).curryLeft (x - c) :=
  rfl

/-- The map `(x, t) ↦ c + t (x - c)` is smooth. -/
theorem contDiff_coneLine (c : E) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : E × ℝ => c + p.2 • (p.1 - c)) :=
  contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))

/-- The cone integrand is as smooth as the form, on the open set where `c + t (x - c) ∈ U`. -/
theorem contDiffOn_coneIntegrand {n : ℕ} {r : WithTop ℕ∞} {c : E} {U : Set E}
    {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ r ω U) :
    ContDiffOn ℝ r (coneIntegrand c ω) ((fun p : E × ℝ => c + p.2 • (p.1 - c)) ⁻¹' U) := by
  have h1 : ContDiffOn ℝ r (fun p : E × ℝ => ω (c + p.2 • (p.1 - c)))
      ((fun p : E × ℝ => c + p.2 • (p.1 - c)) ⁻¹' U) :=
    hω.comp (contDiff_coneLine c).contDiffOn fun _ hp => hp
  have h2 := ((curryLeftCLM E n).contDiff.comp_contDiffOn h1).clm_apply
    ((contDiff_fst.sub (contDiff_const (c := c))).contDiffOn
      (s := (fun p : E × ℝ => c + p.2 • (p.1 - c)) ⁻¹' U))
  exact (contDiff_snd.pow n).contDiffOn.smul h2

/-- The cone operator of a smooth form on a star-shaped open set is smooth. -/
theorem contDiffOn_coneOp {n : ℕ} {U : Set E} (hU : IsOpen U) {c : E} (hc : StarConvex ℝ c U)
    {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coneOp c ω) U :=
  contDiffOn_intervalIntegral_of_tube (hU.preimage (contDiff_coneLine c (r := 0)).continuous)
    (contDiffOn_coneIntegrand hω) hU fun _ hx _ ht => hc.add_smul_sub_mem hx ht.1 ht.2

/-- Derivative in `x` of the cone integrand at a fixed time `t`. -/
theorem hasFDerivAt_coneIntegrand {n : ℕ} {c x : E} {t : ℝ}
    {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hω : DifferentiableAt ℝ ω (c + t • (x - c))) :
    HasFDerivAt (fun y => coneIntegrand c ω (y, t))
      (t ^ n • ((ω (c + t • (x - c))).curryLeft +
        t • (insertLeftCLM (x - c) n).comp (fderiv ℝ ω (c + t • (x - c))))) x := by
  have hin : HasFDerivAt (fun y : E => c + t • (y - c)) (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const c).const_smul t).const_add c
  have hL : HasFDerivAt (curryLeftCLM E n) (curryLeftCLM E n) (ω (c + t • (x - c))) :=
    (curryLeftCLM E n).hasFDerivAt
  have h0 : HasFDerivAt (fun y => ω (c + t • (y - c)))
      ((fderiv ℝ ω (c + t • (x - c))).comp (t • ContinuousLinearMap.id ℝ E)) x :=
    hω.hasFDerivAt.comp x hin
  have h1 : HasFDerivAt (fun y => curryLeftCLM E n (ω (c + t • (y - c))))
      ((curryLeftCLM E n).comp
        ((fderiv ℝ ω (c + t • (x - c))).comp (t • ContinuousLinearMap.id ℝ E))) x :=
    HasFDerivAt.comp (g := curryLeftCLM E n) (f := fun y => ω (c + t • (y - c))) x hL h0
  have h2 := (h1.clm_apply ((hasFDerivAt_id x).sub_const c)).const_smul (t ^ n)
  show HasFDerivAt (fun y => t ^ n • (ω (c + t • (y - c))).curryLeft (y - c)) _ x
  refine h2.congr_fderiv ?_
  ext v w
  simp

/-- The derivative of the cone integrand, for times in `[0,1]`. -/
theorem fderiv_coneIntegrand_eqOn {n : ℕ} {U : Set E} (hU : IsOpen U) {c : E}
    (hc : StarConvex ℝ c U) {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω U)
    {x : E} (hx : x ∈ U) :
    EqOn (fun t => fderiv ℝ (fun y => coneIntegrand c ω (y, t)) x)
      (fun t => t ^ n • ((ω (c + t • (x - c))).curryLeft +
        t • (insertLeftCLM (x - c) n).comp (fderiv ℝ ω (c + t • (x - c))))) (uIcc 0 1) := by
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact (hasFDerivAt_coneIntegrand ((hω.contDiffAt (hU.mem_nhds
    (hc.add_smul_sub_mem hx ht.1 ht.2))).differentiableAt one_ne_zero)).fderiv

/-- Derivative of the cone operator of a `C¹` form on a star-shaped open set. -/
theorem hasFDerivAt_coneOp {n : ℕ} {U : Set E} (hU : IsOpen U) {c : E} (hc : StarConvex ℝ c U)
    {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω U) {x : E} (hx : x ∈ U) :
    HasFDerivAt (coneOp c ω)
      (∫ t in (0 : ℝ)..1, t ^ n • ((ω (c + t • (x - c))).curryLeft +
        t • (insertLeftCLM (x - c) n).comp (fderiv ℝ ω (c + t • (x - c))))) x := by
  have h := hasFDerivAt_intervalIntegral_of_tube
    (hU.preimage (contDiff_coneLine c (r := 0)).continuous)
    (contDiffOn_coneIntegrand (c := c) hω) (x₀ := x)
    fun t ht => hc.add_smul_sub_mem hx ht.1 ht.2
  rw [intervalIntegral.integral_congr (fderiv_coneIntegrand_eqOn hU hc hω hx)] at h
  exact h

/-- `d/dt [t^(n+1) ω(c + t (x - c))] = (n+1) tⁿ ω(…) + t^(n+1) Dω(…)(x - c)`. -/
theorem hasDerivAt_conePath {n : ℕ} {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} {c x : E} {t : ℝ}
    (hω : DifferentiableAt ℝ ω (c + t • (x - c))) :
    HasDerivAt (fun s : ℝ => s ^ (n + 1) • ω (c + s • (x - c)))
      (((n + 1 : ℝ) * t ^ n) • ω (c + t • (x - c)) +
        t ^ (n + 1) • fderiv ℝ ω (c + t • (x - c)) (x - c)) t := by
  have hin : HasDerivAt (fun s : ℝ => c + s • (x - c)) (x - c) t := by
    simpa using ((hasDerivAt_id t).smul_const (x - c)).const_add c
  have hω' : HasDerivAt (fun s : ℝ => ω (c + s • (x - c)))
      (fderiv ℝ ω (c + t • (x - c)) (x - c)) t :=
    hω.hasFDerivAt.comp_hasDerivAt t hin
  have h := (hasDerivAt_pow (n + 1) t).smul hω'
  refine h.congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  module

/-- The homotopy formula `d (K ω) + K (d ω) = ω` on a star-shaped open set, for a `C¹` form
of positive degree. -/
theorem extDeriv_coneOp_add_coneOp_extDeriv {n : ℕ} {U : Set E} (hU : IsOpen U) {c : E}
    (hc : StarConvex ℝ c U) {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω U)
    {x : E} (hx : x ∈ U) :
    extDeriv (coneOp c ω) x + coneOp c (extDeriv ω) x = ω x := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (x - c) ∈ U :=
    fun t ht => hc.add_smul_sub_mem hx ht.1 ht.2
  have hline : Continuous fun t : ℝ => c + t • (x - c) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hA : ContinuousOn (fun t : ℝ => ω (c + t • (x - c))) (Icc 0 1) :=
    hω.continuousOn.comp hline.continuousOn hseg
  have hD : ContinuousOn (fun t : ℝ => fderiv ℝ ω (c + t • (x - c))) (Icc 0 1) :=
    (hω.continuousOn_fderiv_of_isOpen hU le_rfl).comp hline.continuousOn hseg
  have hcurry : ContinuousOn (fun t : ℝ => (ω (c + t • (x - c))).curryLeft) (Icc 0 1) :=
    Continuous.comp_continuousOn (g := curryLeftCLM E n)
      (f := fun t : ℝ => ω (c + t • (x - c))) (curryLeftCLM E n).continuous hA
  have hG : ContinuousOn (fun t : ℝ => t ^ n • ((ω (c + t • (x - c))).curryLeft +
      t • (insertLeftCLM (x - c) n).comp (fderiv ℝ ω (c + t • (x - c))))) (Icc 0 1) :=
    (continuousOn_id.pow n).smul
      (hcurry.add (continuousOn_id.smul (continuousOn_const.clm_comp hD)))
  have hint1 : IntervalIntegrable (fun t : ℝ => alternatizeUncurryFin (t ^ n •
      ((ω (c + t • (x - c))).curryLeft +
        t • (insertLeftCLM (x - c) n).comp (fderiv ℝ ω (c + t • (x - c)))))) MeasureTheory.volume
      0 1 :=
    (Continuous.comp_continuousOn (g := alternatizeUncurryFinCLM ℝ E ℝ)
      (alternatizeUncurryFinCLM ℝ E ℝ).continuous hG).intervalIntegrable_of_Icc zero_le_one
  have hdD : ContinuousOn (fun t : ℝ => alternatizeUncurryFin (fderiv ℝ ω (c + t • (x - c))))
      (Icc 0 1) :=
    Continuous.comp_continuousOn (g := alternatizeUncurryFinCLM ℝ E ℝ)
      (f := fun t : ℝ => fderiv ℝ ω (c + t • (x - c)))
      (alternatizeUncurryFinCLM ℝ E ℝ).continuous hD
  have hint2 : IntervalIntegrable (fun t : ℝ => t ^ (n + 1) •
      (alternatizeUncurryFin (fderiv ℝ ω (c + t • (x - c)))).curryLeft (x - c))
      MeasureTheory.volume 0 1 :=
    ((continuousOn_id.pow (n + 1)).smul
      ((insertLeftCLM (x - c) (n + 1)).continuous.comp_continuousOn hdD)).intervalIntegrable_of_Icc
      zero_le_one
  have hext : extDeriv (coneOp c ω) x = ∫ t in (0 : ℝ)..1, alternatizeUncurryFin (t ^ n •
      ((ω (c + t • (x - c))).curryLeft +
        t • (insertLeftCLM (x - c) n).comp (fderiv ℝ ω (c + t • (x - c))))) := by
    have hW := hU.preimage (contDiff_coneLine c (r := 0)).continuous
    have hgc := contDiffOn_coneIntegrand (c := c) hω
    have hx0 : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ (fun p : E × ℝ => c + p.2 • (p.1 - c)) ⁻¹' U :=
      fun t ht => hseg t ht
    have hF : HasFDerivAt (coneOp c ω)
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => coneIntegrand c ω (y, t)) x) x :=
      hasFDerivAt_intervalIntegral_of_tube hW hgc hx0
    rw [extDeriv, hF.fderiv]
    refine (ContinuousLinearMap.intervalIntegral_comp_comm (alternatizeUncurryFinCLM ℝ E ℝ)
      (intervalIntegrable_fderiv_partial_of_tube hW hgc hx0)).symm.trans ?_
    exact intervalIntegral.integral_congr fun t ht =>
      congrArg (alternatizeUncurryFinCLM ℝ E ℝ) (fderiv_coneIntegrand_eqOn hU hc hω hx ht)
  have hK : coneOp c (extDeriv ω) x = ∫ t in (0 : ℝ)..1, t ^ (n + 1) •
      (alternatizeUncurryFin (fderiv ℝ ω (c + t • (x - c)))).curryLeft (x - c) :=
    rfl
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ (n + 1) • ω (c + s • (x - c)))
        (alternatizeUncurryFin (t ^ n • ((ω (c + t • (x - c))).curryLeft +
          t • (insertLeftCLM (x - c) n).comp (fderiv ℝ ω (c + t • (x - c))))) +
          t ^ (n + 1) • (alternatizeUncurryFin (fderiv ℝ ω (c + t • (x - c)))).curryLeft
            (x - c)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [cone_integrand_identity]
    exact hasDerivAt_conePath
      ((hω.contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt one_ne_zero)
  rw [hext, hK, ← intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)]
  simp

end Cone

section Main

/-- **Poincaré lemma** for model differential forms of positive degree on a star-shaped open
subset of a real normed space: a closed smooth `(k+1)`-form is exact, with a smooth primitive. -/
theorem exists_extDeriv_eq_of_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {c : E} (hc : StarConvex ℝ c U) {k : ℕ}
    (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv ω x = 0) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ (⊤ : ℕ∞) η U ∧ ∀ x ∈ U, extDeriv η x = ω x := by
  refine ⟨coneOp c ω, contDiffOn_coneOp hU hc hω, fun x hx => ?_⟩
  have h := extDeriv_coneOp_add_coneOp_extDeriv hU hc (hω.of_le (by simp)) hx
  have h0 : coneOp c (extDeriv ω) x = 0 := by
    rw [coneOp_apply]
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at ht
    simp [hclosed _ (hc.add_smul_sub_mem hx ht.1 ht.2)]
  rwa [h0, add_zero] at h

/-- **Poincaré lemma** on a convex open set (for instance a ball). -/
theorem exists_extDeriv_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) {k : ℕ}
    (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv ω x = 0) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ (⊤ : ℕ∞) η U ∧ ∀ x ∈ U, extDeriv η x = ω x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact exists_extDeriv_eq_of_starConvex hU (starConvex_empty 0) ω hω hclosed
  · exact exists_extDeriv_eq_of_starConvex hU (hconv.starConvex hc) ω hω hclosed

end Main

end IndexTheory.DeRham
