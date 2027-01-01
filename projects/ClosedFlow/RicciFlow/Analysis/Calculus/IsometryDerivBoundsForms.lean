/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.IsometryDerivBoundsJets
import RicciFlow.Analysis.Calculus.IsometryDerivBoundsChristoffel
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.Compact

/-! # Symmetric form-valued maps from coordinate metrics

A coordinate metric is a function `φ : E × E × E → ℝ`, bilinear in the last two slots. Using a
basis `b` of `E`, `symCoordForm b φ y` is the symmetric continuous bilinear form with entries
`½ (φ (y, b i, b j) + φ (y, b j, b i))`; for bilinear `φ (y, ·, ·)` it is the symmetrization
`(v, w) ↦ ½ (φ (y, v, w) + φ (y, w, v))` (`symCoordForm_apply`).

* `norm_iteratedFDeriv_slice_le`: derivatives of a slice `y ↦ h (y, c, d)` are bounded by the
  joint derivatives of `h`;
* `eventualJetBound_symCoordForm`, `symCoordForm_uniform`: `C^∞` convergence of coordinate
  metrics on `K × B₁ × B₁` gives jet bounds and uniform convergence of the forms;
* `exists_coercive_of_pos`, `exists_equiv_of_pos`: positivity on a compact set gives uniform
  coercivity, and a positive form is an isomorphism `E ≃L E*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric ContinuousLinearMap DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

section Slice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of a slice `y ↦ h (y, c, d)` are bounded by the joint derivatives of `h`. -/
theorem norm_iteratedFDeriv_slice_le {h : E × E × E → F} {y : E} (c d : E) {i : ℕ}
    (hh : ContDiffAt ℝ i h (y, c, d)) :
    ‖iteratedFDeriv ℝ i (fun y' => h (y', c, d)) y‖ ≤ ‖iteratedFDeriv ℝ i h (y, c, d)‖ := by
  have hfun : (fun y' => h (y', c, d)) =
      (fun p => h (p + ((0 : E), c, d))) ∘ ContinuousLinearMap.inl ℝ E (E × E) := by
    funext y'
    simp
  have hpt : ContinuousLinearMap.inl ℝ E (E × E) y + ((0 : E), c, d) = (y, c, d) := by simp
  have hh₁ : ContDiffAt ℝ i h (ContinuousLinearMap.inl ℝ E (E × E) y + ((0 : E), c, d)) := by
    rw [hpt]
    exact hh
  have hh' : ContDiffAt ℝ i (fun p => h (p + ((0 : E), c, d)))
      (ContinuousLinearMap.inl ℝ E (E × E) y) :=
    ContDiffAt.comp (f := fun p => p + ((0 : E), c, d)) _ hh₁
      (contDiffAt_id.add contDiffAt_const)
  obtain ⟨u, hu, hcu⟩ := hh'.contDiffOn le_rfl (by simp)
  have hys : ContinuousLinearMap.inl ℝ E (E × E) y ∈ interior u :=
    mem_interior_iff_mem_nhds.2 hu
  have hpre : IsOpen (ContinuousLinearMap.inl ℝ E (E × E) ⁻¹' interior u) :=
    isOpen_interior.preimage (ContinuousLinearMap.inl ℝ E (E × E)).continuous
  have hys' : y ∈ ContinuousLinearMap.inl ℝ E (E × E) ⁻¹' interior u := hys
  rw [hfun, ← iteratedFDerivWithin_of_isOpen i hpre hys',
    (ContinuousLinearMap.inl ℝ E (E × E)).iteratedFDerivWithin_comp_right
      (hcu.mono interior_subset) isOpen_interior.uniqueDiffOn hpre.uniqueDiffOn hys le_rfl,
    iteratedFDerivWithin_of_isOpen i isOpen_interior hys, iteratedFDeriv_comp_add_right, hpt]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc _ ≤ ‖iteratedFDeriv ℝ i h (y, c, d)‖ * 1 := by
        gcongr
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (norm_inl_le_one ℝ E (E × E))
    _ = _ := mul_one _

end Slice

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)

/-- The entries `B (b i) (b j)` of a bilinear form in the basis `b`. -/
def formEntries : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (ι × ι → ℝ) where
  toFun B p := B (b p.1) (b p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
/-- A bilinear form is determined by its entries. -/
theorem formEntries_injective : Function.Injective (formEntries b) := by
  intro A A' heq
  have hlin : A.toLinearMap = A'.toLinearMap := by
    apply b.ext
    intro i
    have hinner : (A (b i)).toLinearMap = (A' (b i)).toLinearMap := by
      apply b.ext
      intro j
      exact congrFun heq (i, j)
    exact DFunLike.ext _ _ (fun v => congrArg (fun f : E →ₗ[ℝ] ℝ => f v) hinner)
  exact DFunLike.ext _ _ (fun v => congrArg (fun f : E →ₗ[ℝ] E →L[ℝ] ℝ => f v) hlin)

/-- A continuous left inverse of `formEntries b`. -/
def formInv : (ι × ι → ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (formEntries b).leftInverse.toContinuousLinearMap

/-- `formInv b` inverts `formEntries b`. -/
theorem formInv_formEntries (B : E →L[ℝ] E →L[ℝ] ℝ) : formInv b (formEntries b B) = B :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (formEntries_injective b)) B

/-- Symmetrization of bilinear forms, `B ↦ ½ (B + Bᵀ)`. -/
def symFormL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + isoFlipForm)

/-- The symmetrization evaluates as `½ (B v w + B w v)`. -/
theorem symFormL_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    symFormL B v w = (B v w + B w v) / 2 := by
  simp [symFormL, isoFlipForm]
  ring

/-- The symmetric form with prescribed entries. -/
def formSymInv : (ι × ι → ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := symFormL.comp (formInv b)

/-- The basis entries `φ (y, b i, b j)` of a coordinate metric. -/
def coordEntries (φ : E × E × E → ℝ) (y : E) : ι × ι → ℝ :=
  fun p => φ (y, b p.1, b p.2)

/-- **The symmetric form of a coordinate metric** at `y`, built from its basis entries. -/
def symCoordForm (φ : E × E × E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  formSymInv b (coordEntries b φ y)

/-- For `φ (y, ·, ·)` bilinear, `symCoordForm b φ y` is its symmetrization. -/
theorem symCoordForm_apply {φ : E × E × E → ℝ} {y : E}
    (hB : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ v w, φ (y, v, w) = B v w) (v w : E) :
    symCoordForm b φ y v w = (φ (y, v, w) + φ (y, w, v)) / 2 := by
  obtain ⟨B, hB⟩ := hB
  have he : coordEntries b φ y = formEntries b B := by
    funext p
    exact hB _ _
  rw [symCoordForm, he, formSymInv, comp_apply, formInv_formEntries, symFormL_apply, hB, hB]

/-- `symCoordForm b φ y` is symmetric. -/
theorem symCoordForm_symm (φ : E × E × E → ℝ) (y v w : E) :
    symCoordForm b φ y v w = symCoordForm b φ y w v := by
  simp only [symCoordForm, formSymInv, comp_apply, symFormL_apply]
  ring

/-- `symCoordForm b φ` is smooth where `φ` is. -/
theorem contDiffAt_symCoordForm {φ : E × E × E → ℝ} {y : E} {n : WithTop ℕ∞}
    (h : ∀ v w, ContDiffAt ℝ n φ (y, v, w)) : ContDiffAt ℝ n (symCoordForm b φ) y := by
  have he : ContDiffAt ℝ n (coordEntries b φ) y :=
    contDiffAt_pi.2 fun p => (h (b p.1) (b p.2)).comp y (contDiffAt_id.prodMk contDiffAt_const)
  exact (formSymInv b).contDiff.contDiffAt.comp y he

/-- Derivative bound for `symCoordForm b h` from the derivatives of `h` at the basis points. -/
theorem norm_iteratedFDeriv_symCoordForm_le {h : E × E × E → ℝ} {y : E} {i : ℕ} {ε : ℝ}
    (hh : ∀ p : ι × ι, ContDiffAt ℝ i h (y, b p.1, b p.2))
    (hε : ∀ p : ι × ι, ‖iteratedFDeriv ℝ i h (y, b p.1, b p.2)‖ ≤ ε) (hε0 : 0 ≤ ε) :
    ‖iteratedFDeriv ℝ i (symCoordForm b h) y‖ ≤ ‖formSymInv b‖ * ε := by
  have he : ∀ p : ι × ι, ContDiffAt ℝ i (fun y' => h (y', b p.1, b p.2)) y := fun p =>
    (hh p).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hE : ContDiffAt ℝ i (coordEntries b h) y := contDiffAt_pi.2 he
  have hfun : symCoordForm b h = formSymInv b ∘ coordEntries b h := rfl
  rw [hfun]
  refine ((formSymInv b).norm_iteratedFDeriv_comp_left hE le_rfl).trans ?_
  gcongr
  change ‖iteratedFDeriv ℝ i (fun y' (p : ι × ι) => h (y', b p.1, b p.2)) y‖ ≤ ε
  rw [DifferentialGeometry.iteratedFDeriv_pi he le_rfl, ContinuousMultilinearMap.opNorm_pi,
    pi_norm_le_iff_of_nonneg hε0]
  intro p
  exact (norm_iteratedFDeriv_slice_le _ _ (hh p)).trans (hε p)

/-- The forms of a difference are the difference of the forms. -/
theorem symCoordForm_sub (φ ψ : E × E × E → ℝ) :
    symCoordForm b (fun x => φ x - ψ x) = fun y => symCoordForm b φ y - symCoordForm b ψ y := by
  funext y
  rw [symCoordForm, symCoordForm, symCoordForm, ← map_sub]
  rfl

/-- **Jet bounds of the forms.** If `φ k → φl` in `C^∞` on `closure t × B₁ × B₁`, `φ k` is
eventually smooth there, `φl` is smooth on `O × E × E ⊇ closure t × E × E` and `‖b i‖ ≤ 1`, then
the forms `symCoordForm b (φ k)` have jet bounds of every order on `t`. -/
theorem eventualJetBound_symCoordForm {t O : Set E} (hO : IsOpen O)
    (htc : IsCompact (closure t)) (htO : closure t ⊆ O) (hb1 : ∀ i, ‖b i‖ ≤ 1)
    {φ : ℕ → E × E × E → ℝ} {φl : E × E × E → ℝ} (hφl : ContDiffOn ℝ ∞ φl (O ×ˢ univ))
    (hconv : ∀ p : ℕ,
      MapCPConvergenceOn (closure t ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p φ φl)
    (hsm : ∀ᶠ k in atTop, ∀ z ∈ closure t, ∀ v w, ContDiffAt ℝ ∞ (φ k) (z, v, w)) (r : ℕ) :
    EventualJetBound t (fun k => symCoordForm b (φ k)) r := by
  have hlimAt : ∀ y ∈ O, ∀ v w, ContDiffAt ℝ ∞ φl (y, v, w) := fun y hy v w =>
    hφl.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  have hlim : ContDiffOn ℝ ∞ (symCoordForm b φl) O := fun y hy =>
    (contDiffAt_symCoordForm b (hlimAt y hy)).contDiffWithinAt
  obtain ⟨C, hC⟩ := EventualJetBound.const (s := t) hO hlim htc htO r
  obtain ⟨_, hC⟩ := hC.exists
  obtain ⟨k0, hk0⟩ := hconv r 1 one_pos
  refine ⟨‖formSymInv b‖ * 1 + C, ?_⟩
  filter_upwards [hsm, eventually_ge_atTop k0] with k hk hkk
  have hyO : ∀ y ∈ t, y ∈ O := fun y hy => htO (subset_closure hy)
  have hsmk : ∀ y ∈ t, ContDiffAt ℝ ∞ (symCoordForm b (φ k)) y := fun y hy =>
    contDiffAt_symCoordForm b (hk y (subset_closure hy))
  refine ⟨fun y hy => (hsmk y hy).contDiffWithinAt, fun y hy i hi => ?_⟩
  have hdiff : ∀ v w, ContDiffAt ℝ ∞ (fun x => φ k x - φl x) (y, v, w) := fun v w =>
    (hk y (subset_closure hy) v w).sub (hlimAt y (hyO y hy) v w)
  have hsplit : symCoordForm b (φ k) =
      symCoordForm b (fun x => φ k x - φl x) + symCoordForm b φl := by
    rw [symCoordForm_sub]
    funext y'
    simp
  rw [hsplit, iteratedFDeriv_add_apply
    ((contDiffAt_symCoordForm b hdiff).of_le (mod_cast le_top))
    ((contDiffAt_symCoordForm b (hlimAt y (hyO y hy))).of_le (mod_cast le_top))]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hC.2 y hy i hi))
  refine norm_iteratedFDeriv_symCoordForm_le b (fun p => (hdiff _ _).of_le (mod_cast le_top))
    (fun p => ?_) zero_le_one
  exact hk0 k hkk i hi (y, b p.1, b p.2)
    ⟨subset_closure hy, mem_closedBall_zero_iff.2 (hb1 _), mem_closedBall_zero_iff.2 (hb1 _)⟩

/-- **Uniform convergence of the forms** on `Q` from `C⁰` convergence on `Q × B₁ × B₁`. -/
theorem symCoordForm_uniform {Q : Set E} (hb1 : ∀ i, ‖b i‖ ≤ 1)
    {φ : ℕ → E × E × E → ℝ} {φl : E × E × E → ℝ}
    (hconv : MapCPConvergenceOn (Q ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) 0 φ φl)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y ∈ Q, ‖symCoordForm b (φ k) y - symCoordForm b φl y‖ ≤ ε := by
  have hL : 0 < ‖formSymInv b‖ + 1 := by positivity
  obtain ⟨k0, hk0⟩ := hconv (ε / (‖formSymInv b‖ + 1)) (div_pos hε hL)
  filter_upwards [eventually_ge_atTop k0] with k hk y hy
  have hent : ‖coordEntries b (fun x => φ k x - φl x) y‖ ≤ ε / (‖formSymInv b‖ + 1) := by
    refine (pi_norm_le_iff_of_nonneg (div_pos hε hL).le).2 fun p => ?_
    have h0 := hk0 k hk 0 le_rfl (y, b p.1, b p.2)
      ⟨hy, mem_closedBall_zero_iff.2 (hb1 _), mem_closedBall_zero_iff.2 (hb1 _)⟩
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, coordEntries] using h0
  have hsub : symCoordForm b (φ k) y - symCoordForm b φl y =
      symCoordForm b (fun x => φ k x - φl x) y := by
    rw [symCoordForm_sub]
  rw [hsub]
  calc ‖symCoordForm b (fun x => φ k x - φl x) y‖
      ≤ ‖formSymInv b‖ * ‖coordEntries b (fun x => φ k x - φl x) y‖ :=
        le_opNorm (formSymInv b) _
    _ ≤ (‖formSymInv b‖ + 1) * (ε / (‖formSymInv b‖ + 1)) := by
        gcongr
        linarith
    _ = ε := mul_div_cancel₀ ε hL.ne'

end Forms

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform coercivity on compacta.** A continuous family of bilinear forms that is positive
definite at each point of a compact set is uniformly coercive there. -/
theorem exists_coercive_of_pos {Q : Set E} (hQ : IsCompact Q)
    {M : E → E →L[ℝ] E →L[ℝ] ℝ} (hM : ContinuousOn M Q)
    (hpos : ∀ y ∈ Q, ∀ x : E, x ≠ 0 → 0 < M y x x) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Q, ∀ x : E, c * ‖x‖ ^ 2 ≤ M y x x := by
  set S : Set (E × E) := Q ×ˢ sphere (0 : E) 1
  have hS : IsCompact S := hQ.prod (isCompact_sphere 0 1)
  have hcont : ContinuousOn (fun p : E × E => M p.1 p.2 p.2) S :=
    ((hM.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  have hunit : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hcont
    have hp₀ne : p₀.2 ≠ 0 := by
      intro h0
      have := hp₀.2
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    refine ⟨M p₀.1 p₀.2 p₀.2, hpos _ hp₀.1 _ hp₀ne, fun y hy x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hmin' := isMinOn_iff.mp hmin (y, ‖x‖⁻¹ • x) ⟨hy, hunit x hx⟩
    have hxx : M y (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * M y x x := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    simp only [hxx] at hmin'
    have hxne : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    calc M p₀.1 p₀.2 p₀.2 * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * M y x x * ‖x‖ ^ 2 := by gcongr
      _ = M y x x := by field_simp
  · refine ⟨1, one_pos, fun y hy x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    exact (hne ⟨(y, ‖x‖⁻¹ • x), hy, hunit x hx⟩).elim

/-- A positive definite continuous bilinear form is a continuous linear isomorphism `E ≃L E*`. -/
theorem exists_equiv_of_pos {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ x : E, x ≠ 0 → 0 < B x x) :
    ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : E →L[ℝ] E →L[ℝ] ℝ) = B := by
  have hinj : Function.Injective B := by
    intro x y hxy
    by_contra hne
    have h := hB (x - y) (sub_ne_zero.2 hne)
    have h2 : B (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [h2, zero_apply] at h
    exact lt_irrefl 0 h
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq
  exact ⟨((B : E →ₗ[ℝ] E →L[ℝ] ℝ).linearEquivOfInjective hinj hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x => rfl⟩

end Positivity

end RicciFlow.Analysis
