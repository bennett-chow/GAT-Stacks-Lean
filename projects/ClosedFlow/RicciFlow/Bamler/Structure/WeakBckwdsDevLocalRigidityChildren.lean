/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevGlue

/-! # Local `1`-jet rigidity of developments: split and filled

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7297. The open child
`WeakBckwdsDevLocalRigidityStatement` (`WeakBckwdsDevGlue.lean`) is split into two children:

* (R-E) `WeakBckwdsDevLocalRigidityEuclidStatement`: two `C²` maps `f, f'` of a connected open
  `Ω ⊆ ℝⁿ` into `ℝⁿ`, with `Df` injective and `Df, Df'` inducing the same Gram form at every
  point, agree on `Ω` if their `1`-jets agree at one point. With `f = id` this is the rigidity
  of maps with orthogonal differential (`weakBckwdsDevLocalRigidity_isometry_eqOn_id`).
* (R-R) `WeakBckwdsDevLocalRigidityChartStatement`: in a chart ball around `p`, the two
  developments become such a pair `G ∘ ψ, G' ∘ ψ`.

The closing theorem `weakBckwdsDevLocalRigidity_of_children` assembles them. Both children are
proved here (`weakBckwdsDevLocalRigidityEuclid`, `weakBckwdsDevLocalRigidityChart`), so
`weakBckwdsDevLocalRigidity` proves the original child.

*Route for (R-E), no inverse function theorem.* Write `B = D²f`, `B' = D²f'`. Differentiating
`⟪Df u, Df v⟫ = ⟪Df' u, Df' v⟫` shows that `T(w,u,v) = ⟪B w u, Df v⟫ - ⟪B' w u, Df' v⟫` is
antisymmetric in `(u, v)`; it is symmetric in `(w, u)`, hence zero. With `Df` invertible this
gives `B' w = Df' ∘ Df⁻¹ ∘ B w`, so `A = Df' ∘ Df⁻¹` has zero derivative. Hence `A ≡ A(q) = 1`,
`Df' = Df` on `Ω`, and `f' = f`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (R-E): Euclidean `1`-jet rigidity for pairs with the same Gram form.** -/
def WeakBckwdsDevLocalRigidityEuclidStatement : Prop :=
  ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    IsOpen Ω → IsPreconnected Ω → ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 f' Ω →
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ f x)) →
    (∀ x ∈ Ω, ∀ v w, ⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℝ =
      ⟪fderiv ℝ f' x v, fderiv ℝ f' x w⟫_ℝ) →
    ∀ q ∈ Ω, f q = f' q → fderiv ℝ f q = fderiv ℝ f' q → EqOn f f' Ω

/-- **Child (R-R): chart reduction.** Near `p`, a chart inverse `ψ` defined on a connected open
`Ω` turns two developments `G, G'` into a pair `G ∘ ψ, G' ∘ ψ` as in (R-E), and turns equal
differentials at `q` into equal differentials at `φ q`. -/
def WeakBckwdsDevLocalRigidityChartStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M), IsOpen V →
  ∀ G G' : M → EuclideanSpace ℝ (Fin n), WeakBckwdsDevIsFlatChartOn g V G →
    WeakBckwdsDevIsFlatChartOn g V G' → ∀ p ∈ V, ∃ U ∈ 𝓝 p,
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : M → EuclideanSpace ℝ (Fin n))
      (ψ : EuclideanSpace ℝ (Fin n) → M),
      IsOpen Ω ∧ IsPreconnected Ω ∧ (∀ x ∈ U, φ x ∈ Ω ∧ ψ (φ x) = x) ∧
      ContDiffOn ℝ 2 (G ∘ ψ) Ω ∧ ContDiffOn ℝ 2 (G' ∘ ψ) Ω ∧
      (∀ y ∈ Ω, Function.Injective (fderiv ℝ (G ∘ ψ) y)) ∧
      (∀ y ∈ Ω, ∀ v w, ⟪fderiv ℝ (G ∘ ψ) y v, fderiv ℝ (G ∘ ψ) y w⟫_ℝ =
        ⟪fderiv ℝ (G' ∘ ψ) y v, fderiv ℝ (G' ∘ ψ) y w⟫_ℝ) ∧
      ∀ q ∈ U, @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G q)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G' q) →
        fderiv ℝ (G ∘ ψ) (φ q) = fderiv ℝ (G' ∘ ψ) (φ q)

/-- **Closing theorem.** Local rigidity from the Euclidean child and the chart reduction. -/
theorem weakBckwdsDevLocalRigidity_of_children (hE : WeakBckwdsDevLocalRigidityEuclidStatement)
    (hR : WeakBckwdsDevLocalRigidityChartStatement.{u}) :
    WeakBckwdsDevLocalRigidityStatement.{u} := by
  intro n M _ _ _ g V hV G G' hG hG' p hp
  obtain ⟨U, hU, Ω, φ, ψ, hΩ, hΩc, hφ, hf, hf', hinj, hgram, hjet⟩ :=
    hR n M g V hV G G' hG hG' p hp
  refine ⟨U, hU, fun q hq h0 h1 x hx => ?_⟩
  have hq0 : (G ∘ ψ) (φ q) = (G' ∘ ψ) (φ q) := by
    simp only [Function.comp_apply, (hφ q hq).2, h0]
  have hEq := hE n Ω (G ∘ ψ) (G' ∘ ψ) hΩ hΩc hf hf' hinj hgram (φ q) (hφ q hq).1 hq0
    (hjet q hq h1) (hφ x hx).1
  simpa only [Function.comp_apply, (hφ x hx).2] using hEq

section Euclid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A real trilinear expression symmetric in its first two slots and antisymmetric in its last
two vanishes. -/
theorem weakBckwdsDevLocalRigidity_trilinear_eq_zero (T : E → E → E → ℝ)
    (hs : ∀ w u v, T w u v = T u w v) (ha : ∀ w u v, T w u v + T w v u = 0) (w u v : E) :
    T w u v = 0 := by
  linarith [ha w u v, hs w v u, ha v w u, hs v u w, ha u v w, hs u w v]

omit [FiniteDimensional ℝ E] in
/-- The derivative of `Df` on an open set where `f` is `C²`. -/
theorem weakBckwdsDevLocalRigidity_hasFDerivAt_fderiv {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt one_ne_zero).hasFDerivAt

omit [FiniteDimensional ℝ E] in
/-- **The second fundamental forms agree.** If `Df` and `Df'` have the same Gram form on an open
set, then `⟪D²f(w, u), Df v⟫ = ⟪D²f'(w, u), Df' v⟫` there. -/
theorem weakBckwdsDevLocalRigidity_second_inner_eq {f f' : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hf' : ContDiffOn ℝ 2 f' Ω)
    (hg : ∀ x ∈ Ω, ∀ v w, ⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℝ =
      ⟪fderiv ℝ f' x v, fderiv ℝ f' x w⟫_ℝ) {x : E} (hx : x ∈ Ω) (w u v : E) :
    ⟪fderiv ℝ (fderiv ℝ f) x w u, fderiv ℝ f x v⟫_ℝ =
      ⟪fderiv ℝ (fderiv ℝ f') x w u, fderiv ℝ f' x v⟫_ℝ := by
  have hB := weakBckwdsDevLocalRigidity_hasFDerivAt_fderiv hΩ hf hx
  have hB' := weakBckwdsDevLocalRigidity_hasFDerivAt_fderiv hΩ hf' hx
  have hsym : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hsym' : IsSymmSndFDerivAt ℝ f' x :=
    (hf'.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hgram : ∀ w u v : E,
      ⟪fderiv ℝ (fderiv ℝ f) x w u, fderiv ℝ f x v⟫_ℝ +
        ⟪fderiv ℝ f x u, fderiv ℝ (fderiv ℝ f) x w v⟫_ℝ =
      ⟪fderiv ℝ (fderiv ℝ f') x w u, fderiv ℝ f' x v⟫_ℝ +
        ⟪fderiv ℝ f' x u, fderiv ℝ (fderiv ℝ f') x w v⟫_ℝ := by
    intro w u v
    have h1 := (hB.clm_apply (hasFDerivAt_const u x)).inner ℝ
      (hB.clm_apply (hasFDerivAt_const v x))
    have h2 := (hB'.clm_apply (hasFDerivAt_const u x)).inner ℝ
      (hB'.clm_apply (hasFDerivAt_const v x))
    have h0 : HasFDerivAt (fun y => ⟪fderiv ℝ f y u, fderiv ℝ f y v⟫_ℝ -
        ⟪fderiv ℝ f' y u, fderiv ℝ f' y v⟫_ℝ) (0 : E →L[ℝ] ℝ) x := by
      refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [hΩ.mem_nhds hx] with y hy
      simp only [hg y hy u v, sub_self]
    have h := congrArg (fun L : E →L[ℝ] ℝ => L w) ((h1.sub h2).unique h0)
    simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.comp_zero,
      zero_apply, ContinuousLinearMap.flip_apply, zero_add] at h
    linarith
  have hT := weakBckwdsDevLocalRigidity_trilinear_eq_zero
    (fun w u v => ⟪fderiv ℝ (fderiv ℝ f) x w u, fderiv ℝ f x v⟫_ℝ -
      ⟪fderiv ℝ (fderiv ℝ f') x w u, fderiv ℝ f' x v⟫_ℝ)
    (fun w u v => by rw [hsym w u, hsym' w u])
    (fun w u v => by
      linarith [hgram w u v, real_inner_comm (fderiv ℝ f x u) (fderiv ℝ (fderiv ℝ f) x w v),
        real_inner_comm (fderiv ℝ f' x u) (fderiv ℝ (fderiv ℝ f') x w v)]) w u v
  exact sub_eq_zero.1 hT

/-- `Df' x` is injective, hence surjective, when `Df x` is injective with the same Gram form. -/
theorem weakBckwdsDevLocalRigidity_surjective {P P' : E →L[ℝ] E}
    (hinj : Function.Injective P) (hg : ∀ v w, ⟪P v, P w⟫_ℝ = ⟪P' v, P' w⟫_ℝ) :
    Function.Surjective P' := by
  have hinj' : Function.Injective P' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply hinj
    rw [map_zero]
    have h := hg v v
    rw [hv, inner_zero_left] at h
    exact inner_self_eq_zero.1 h
  exact LinearMap.injective_iff_surjective.1 hinj'

/-- An injective endomorphism of `E` is a unit of `E →L[ℝ] E`. -/
theorem weakBckwdsDevLocalRigidity_isUnit {P : E →L[ℝ] E} (hinj : Function.Injective P) :
    IsUnit P := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **`D²f' = A ∘ D²f`** with `A = Df' ∘ Df⁻¹`. -/
theorem weakBckwdsDevLocalRigidity_second_eq {f f' : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hf' : ContDiffOn ℝ 2 f' Ω)
    (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ f x))
    (hg : ∀ x ∈ Ω, ∀ v w, ⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℝ =
      ⟪fderiv ℝ f' x v, fderiv ℝ f' x w⟫_ℝ) {x : E} (hx : x ∈ Ω) (w u : E) :
    fderiv ℝ (fderiv ℝ f') x w u =
      fderiv ℝ f' x (Ring.inverse (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x w u)) := by
  have hu := weakBckwdsDevLocalRigidity_isUnit (hinj x hx)
  have hs : fderiv ℝ f x (Ring.inverse (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x w u)) =
      fderiv ℝ (fderiv ℝ f) x w u := by
    have h := congrArg (fun L : E →L[ℝ] E => L (fderiv ℝ (fderiv ℝ f) x w u))
      (Ring.mul_inverse_cancel _ hu)
    exact h
  obtain ⟨v, hv⟩ := weakBckwdsDevLocalRigidity_surjective (hinj x hx) (hg x hx)
    (fderiv ℝ (fderiv ℝ f') x w u -
      fderiv ℝ f' x (Ring.inverse (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x w u)))
  have h := weakBckwdsDevLocalRigidity_second_inner_eq hΩ hf hf' hg hx w u v
  have h2 := hg x hx (Ring.inverse (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x w u)) v
  have h3 : ⟪fderiv ℝ (fderiv ℝ f') x w u -
      fderiv ℝ f' x (Ring.inverse (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x w u)),
      fderiv ℝ f' x v⟫_ℝ = 0 := by
    rw [inner_sub_left, ← h, ← h2, hs, sub_self]
  rw [hv] at h3
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-- **The transfer map `Df' ∘ Df⁻¹` has zero derivative.** -/
theorem weakBckwdsDevLocalRigidity_hasFDerivAt_transfer {f f' : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hf' : ContDiffOn ℝ 2 f' Ω)
    (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ f x))
    (hg : ∀ x ∈ Ω, ∀ v w, ⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℝ =
      ⟪fderiv ℝ f' x v, fderiv ℝ f' x w⟫_ℝ) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (𝕜 := ℝ) (fderiv ℝ f' * (Ring.inverse ∘ fderiv ℝ f)) 0 x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨U, hU⟩ := weakBckwdsDevLocalRigidity_isUnit (hinj x hx)
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hinv
  have hUi : ((U⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = Ring.inverse (fderiv ℝ f x) := by
    rw [← hU, Ring.inverse_unit]
  have hd := (weakBckwdsDevLocalRigidity_hasFDerivAt_fderiv hΩ hf' hx).mul'
    (hinv.comp x (weakBckwdsDevLocalRigidity_hasFDerivAt_fderiv hΩ hf hx))
  refine hd.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun z => ?_
  rw [hUi]
  change fderiv ℝ f' x (-(Ring.inverse (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x w
      (Ring.inverse (fderiv ℝ f x) z)))) +
    fderiv ℝ (fderiv ℝ f') x w (Ring.inverse (fderiv ℝ f x) z) = 0
  rw [weakBckwdsDevLocalRigidity_second_eq hΩ hf hf' hinj hg hx w, map_neg, neg_add_cancel]

/-- **Euclidean `1`-jet rigidity** for pairs with the same Gram form (general `E`). -/
theorem weakBckwdsDevLocalRigidity_euclid_eqOn {f f' : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hf' : ContDiffOn ℝ 2 f' Ω) (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ f x))
    (hg : ∀ x ∈ Ω, ∀ v w, ⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℝ =
      ⟪fderiv ℝ f' x v, fderiv ℝ f' x w⟫_ℝ) {q : E} (hq : q ∈ Ω) (h0 : f q = f' q)
    (h1 : fderiv ℝ f q = fderiv ℝ f' q) : EqOn f f' Ω := by
  have : ContinuousAdd (E →L[ℝ] E) :=
    (ContinuousLinearMap.isTopologicalAddGroup (𝕜₁ := ℝ) (𝕜₂ := ℝ)).toContinuousAdd
  have : ContinuousSMul ℝ (E →L[ℝ] E) := IsBoundedSMul.continuousSMul
  have hA := fun y (hy : y ∈ Ω) =>
    weakBckwdsDevLocalRigidity_hasFDerivAt_transfer hΩ hf hf' hinj hg hy
  have hAq : (fderiv ℝ f' * (Ring.inverse ∘ fderiv ℝ f)) q = 1 := by
    change fderiv ℝ f' q * Ring.inverse (fderiv ℝ f q) = 1
    rw [← h1]
    exact Ring.mul_inverse_cancel _ (weakBckwdsDevLocalRigidity_isUnit (hinj q hq))
  have hD : ∀ x ∈ Ω, fderiv ℝ f x = fderiv ℝ f' x := by
    intro x hx
    have hAx : fderiv ℝ f' x * Ring.inverse (fderiv ℝ f x) = 1 :=
      (hΩ.is_const_of_fderiv_eq_zero hΩc
        (fun y hy => (hA y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hA y hy).fderiv) hx hq).trans hAq
    calc fderiv ℝ f x = fderiv ℝ f' x * Ring.inverse (fderiv ℝ f x) * fderiv ℝ f x := by
          rw [hAx, one_mul]
      _ = fderiv ℝ f' x := Ring.inverse_mul_cancel_right _ _
          (weakBckwdsDevLocalRigidity_isUnit (hinj x hx))
  exact hΩ.eqOn_of_fderiv_eq hΩc (hf.differentiableOn two_ne_zero)
    (hf'.differentiableOn two_ne_zero) hD hq h0

/-- **Rigidity of maps with orthogonal differential.** A `C²` map of a connected open set whose
differential preserves inner products, with the identity `1`-jet at one point, is the
identity. -/
theorem weakBckwdsDevLocalRigidity_isometry_eqOn_id {h : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hh : ContDiffOn ℝ 2 h Ω)
    (hiso : ∀ x ∈ Ω, ∀ v w, ⟪fderiv ℝ h x v, fderiv ℝ h x w⟫_ℝ = ⟪v, w⟫_ℝ) {q : E}
    (hq : q ∈ Ω) (h0 : h q = q) (h1 : fderiv ℝ h q = ContinuousLinearMap.id ℝ E) :
    EqOn h id Ω := by
  have hid := weakBckwdsDevLocalRigidity_euclid_eqOn (f := id) (f' := h) hΩ hΩc
    contDiffOn_id hh (fun x _ => by rw [fderiv_id]; exact Function.injective_id)
    (fun x hx v w => by simpa only [fderiv_id, ContinuousLinearMap.id_apply] using
      (hiso x hx v w).symm) hq h0.symm (by rw [fderiv_id, h1])
  exact fun x hx => (hid hx).symm

end Euclid

/-- **Child (R-E), proved.** -/
theorem weakBckwdsDevLocalRigidityEuclid : WeakBckwdsDevLocalRigidityEuclidStatement :=
  fun _ _ _ _ hΩ hΩc hf hf' hinj hg _ hq h0 h1 =>
    weakBckwdsDevLocalRigidity_euclid_eqOn hΩ hΩc hf hf' hinj hg hq h0 h1

/-- **Child (R-R), proved.** Take `ψ` the inverse of the extended chart at `p`, and `Ω` a ball
around `φ p` inside `φ.target ∩ ψ⁻¹ V`. -/
theorem weakBckwdsDevLocalRigidityChart : WeakBckwdsDevLocalRigidityChartStatement.{u} := by
  intro n M _ _ _ g V hV G G' hG hG' p hp
  have hT : IsOpen ((extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' V) :=
    (continuousOn_extChartAt_symm (I := 𝓡 n) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 n) p) hV
  have hpT : extChartAt (𝓡 n) p p ∈
      (extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' V :=
    ⟨mem_extChartAt_target (I := 𝓡 n) p, by
      simpa only [mem_preimage, extChartAt_to_inv] using hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT _ hpT
  -- the derivative of `G ∘ ψ` on the target
  have hder : ∀ (H : M → EuclideanSpace ℝ (Fin n)), WeakBckwdsDevIsFlatChartOn g V H →
      ∀ y ∈ (extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' V,
      fderiv ℝ (H ∘ (extChartAt (𝓡 n) p).symm) y =
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) H ((extChartAt (𝓡 n) p).symm y)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) p).symm y) := by
    intro H hH y hy
    have hHd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) H
        ((extChartAt (𝓡 n) p).symm y) :=
      (hH.1.contMDiffAt (hV.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have hsd := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) (x := p) hy.1
    rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hsd
    have key : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt (H ∘ (extChartAt (𝓡 n) p).symm) L y →
          fderiv ℝ (H ∘ (extChartAt (𝓡 n) p).symm) y = L := fun L hL => hL.fderiv
    exact key _ (hHd.hasMFDerivAt.comp y hsd.hasMFDerivAt).hasFDerivAt
  -- the chart inverse has injective differential
  have hinvert : ∀ y ∈ (extChartAt (𝓡 n) p).target, ∀ v : EuclideanSpace ℝ (Fin n),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) p).symm y v = 0 →
      v = 0 := by
    intro y hy v hv
    have hid := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := p) hy
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
    have h : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) p)
        ((extChartAt (𝓡 n) p).symm y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) p).symm y v) = v :=
      DFunLike.congr_fun hid v
    rw [hv, map_zero] at h
    exact h.symm
  have hsmooth : ∀ (H : M → EuclideanSpace ℝ (Fin n)), WeakBckwdsDevIsFlatChartOn g V H →
      ContDiffOn ℝ 2 (H ∘ (extChartAt (𝓡 n) p).symm)
        (Metric.ball (extChartAt (𝓡 n) p p) r) := by
    intro H hH
    have hc := hH.1.comp ((contMDiffOn_extChartAt_symm (I := 𝓡 n) p).mono
      (hball.trans inter_subset_left)) (hball.trans inter_subset_right)
    exact (contMDiffOn_iff_contDiffOn.1 hc).of_le
      (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  refine ⟨(extChartAt (𝓡 n) p).source ∩
      extChartAt (𝓡 n) p ⁻¹' Metric.ball (extChartAt (𝓡 n) p p) r,
    inter_mem (extChartAt_source_mem_nhds (I := 𝓡 n) p)
      ((continuousAt_extChartAt (I := 𝓡 n) p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
    Metric.ball (extChartAt (𝓡 n) p p) r, extChartAt (𝓡 n) p, (extChartAt (𝓡 n) p).symm,
    Metric.isOpen_ball, (convex_ball _ _).isPreconnected,
    fun x hx => ⟨hx.2, (extChartAt (𝓡 n) p).left_inv hx.1⟩, hsmooth G hG, hsmooth G' hG',
    fun y hy => ?_, fun y hy v w => ?_, fun q hq h1 => ?_⟩
  · refine (injective_iff_map_eq_zero (fderiv ℝ (G ∘ (extChartAt (𝓡 n) p).symm) y)).2
      fun v hv => hinvert y (hball hy).1 v ?_
    rw [hder G hG y (hball hy)] at hv
    have hv' : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G ((extChartAt (𝓡 n) p).symm y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) p).symm y v) = 0 := hv
    by_contra hne
    have hpos := g.pos _ _ hne
    rw [← hG.2 _ (hball hy).2, hv'] at hpos
    have hz : ⟪(0 : EuclideanSpace ℝ (Fin n)), 0⟫_ℝ = 0 := inner_zero_left _
    exact lt_irrefl _ (hpos.trans_eq hz)
  · rw [hder G hG y (hball hy), hder G' hG' y (hball hy)]
    exact (hG.2 _ (hball hy).2 _ _).trans (hG'.2 _ (hball hy).2 _ _).symm
  · have hqT := hball hq.2
    have he : (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q) = q :=
      (extChartAt (𝓡 n) p).left_inv hq.1
    have h1' : @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G
          ((extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q)))
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G'
          ((extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q))) := by
      rw [he]
      exact h1
    rw [hder G hG _ hqT, hder G' hG' _ hqT]
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h1' _

/-- **`WeakBckwdsDevLocalRigidityStatement`, proved** from the two proved children. -/
theorem weakBckwdsDevLocalRigidity : WeakBckwdsDevLocalRigidityStatement.{u} :=
  weakBckwdsDevLocalRigidity_of_children weakBckwdsDevLocalRigidityEuclid
    weakBckwdsDevLocalRigidityChart

end RicciFlow.Bamler.Structure
