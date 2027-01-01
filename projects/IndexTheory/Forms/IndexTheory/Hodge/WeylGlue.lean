import IndexTheory.Hodge.WeylL2Layer

/-!
# Weyl's lemma: gluing and harmonicity (step W3)

* `exteriorDerivative_star_eq_zero_of_weak`: a smooth two-form `u` with `⟨u, dθ⟩ = 0` for all
  compactly supported one-forms `θ` has `d⋆u = 0` (integration by parts and the fundamental lemma
  `eq_zero_of_integral_cutoff`).
* `exists_global_rep`: if `w` is represented near every point by a smooth two-form (against test
  forms supported in a neighbourhood), a partition of unity glues these to one smooth two-form
  representing `w` against every compactly supported test form.
* `weakHarmonicTwoFormsSmooth_of_local`: **Weyl's lemma from local representability.** If every
  weakly closed and coclosed `w` is locally represented, `WeakHarmonicTwoFormsSmooth g o` holds.
-/

noncomputable section

open Manifold DifferentialGeometry Set Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped RealInnerProductSpace

namespace Weyl

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-! ### Cutoffs of forms of any degree and the fundamental lemma -/

section Fundamental

/-- A smooth function times a form. -/
def formCutoff {k : ℕ} (χ : U → ℝ) (hχ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ χ)
    (v : DifferentialForm 𝓘₄ U k) : DifferentialForm 𝓘₄ U k :=
  ⟨fun x => χ x • v x, fun x => (hχ x).smul_section (v.contMDiff x)⟩

omit [T2Space U] [SigmaCompactSpace U] in
theorem formCutoff_apply {k : ℕ} (χ : U → ℝ) (hχ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ χ)
    (v : DifferentialForm 𝓘₄ U k) (x : U) : formCutoff χ hχ v x = χ x • v x := rfl

omit [T2Space U] [SigmaCompactSpace U] in
theorem isCompact_support_formCutoff {k : ℕ} (χ : U → ℝ) (hχ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ χ)
    (hc : IsCompact (tsupport χ)) (v : DifferentialForm 𝓘₄ U k) :
    IsCompact (closure {x | formCutoff χ hχ v x ≠ 0}) :=
  hc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx (by
    rw [formCutoff_apply, show χ x = 0 from h0, zero_smul]))

variable (g : SmoothRiemannianMetric 𝓘₄ U)

/-- **Fundamental lemma.** A smooth form with `∫ χ |γ|² = 0` for every nonnegative compactly
supported smooth cutoff `χ` vanishes. -/
theorem eq_zero_of_integral_cutoff {k : ℕ} (γ : DifferentialForm 𝓘₄ U k)
    (h : ∀ χ : U → ℝ, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ χ → IsCompact (tsupport χ) →
      (∀ x, 0 ≤ χ x) →
        ∫ x, χ x * metricExteriorInnerAt g x (γ x) (γ x)
          ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0) :
    γ = 0 := by
  apply ContMDiffSection.ext
  intro x
  let f : SmoothBumpFunction 𝓘₄ x := Classical.arbitrary _
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘₄) (M := U) g
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘₄) (M := U) g
  have hcont : Continuous (fun y => f y * metricExteriorInnerAt g y (γ y) (γ y)) :=
    f.contMDiff.continuous.mul (contMDiff_metricExteriorInnerAt g γ γ).continuous
  have hnn : ∀ y, 0 ≤ f y * metricExteriorInnerAt g y (γ y) (γ y) := fun y =>
    mul_nonneg f.nonneg (metricExteriorInnerAt_self_nonneg g y (γ y))
  have hint : Integrable (fun y => f y * metricExteriorInnerAt g y (γ y) (γ y))
      (riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) :=
    hcont.integrable_of_hasCompactSupport (f.hasCompactSupport.mul_right)
  have h0 := h f f.contMDiff f.hasCompactSupport.isCompact (fun _ => f.nonneg)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp h0
  have he := hcont.ae_eq_iff_eq (riemannianVolumeMeasure (I := 𝓘₄) (M := U) g)
    continuous_const |>.mp hae
  have hx := congrFun he x
  simp only [f.eq_one, one_mul] at hx
  exact (metricExteriorInnerAt_self_eq_zero g x _).mp hx

theorem integrable_topFormDensity_of_isCompact (o : ManifoldOrientation 𝓘₄ U 4)
    (α : DifferentialForm 𝓘₄ U 4) (hα : IsCompact (closure {x | α x ≠ 0})) :
    Integrable (topFormDensity g o α) (riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) :=
  (integrableOn_topFormDensity_of_isCompact g o α hα).integrable_of_forall_notMem_eq_zero
    fun x hx => topFormDensity_eq_of_eq_smul g o α x 0 (by
      rw [zero_smul]
      by_contra hne
      exact hx (subset_closure hne))

end Fundamental

/-! ### Weak closedness implies `d⋆u = 0` -/

section Harmonic

variable (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4)

/-- **`d⋆u = 0` from weak coclosedness.** -/
theorem exteriorDerivative_star_eq_zero_of_weak (u : DifferentialForm 𝓘₄ U 2)
    (h : ∀ θ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {x | θ x ≠ 0}) →
      metricFormL2Inner g u (DifferentialForm.exteriorDerivative θ) = 0) :
    DifferentialForm.exteriorDerivative (metricHodgeStarTwoForm g o u) = 0 := by
  set η := metricHodgeStarTwoForm g o u
  set γ := DifferentialForm.exteriorDerivative η
  refine eq_zero_of_integral_cutoff g γ fun χ hχ hc _ => ?_
  set θ : DifferentialForm 𝓘₄ U 1 := metricHodgeStarThreeForm g o (formCutoff χ hχ γ)
  have hθc : IsCompact (closure {x | θ x ≠ 0}) :=
    isCompact_support_star3 g o (isCompact_support_formCutoff χ hχ hc γ)
  -- the integrand is the pairing `⟨γ, χγ⟩`
  have hI : ∫ x, χ x * metricExteriorInnerAt g x (γ x) (γ x)
      ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g =
      integralTopForm g o (DifferentialForm.wedge (k := 3) (l := 1) γ θ) := by
    rw [integralTopForm_wedge_metricHodgeStarThreeForm]
    unfold metricFormL2Inner
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show χ x * metricExteriorInnerAt g x (γ x) (γ x) =
      metricExteriorInnerAt g x (γ x) (χ x • γ x)
    rw [metricExteriorInnerAt_symm g x (γ x) (χ x • γ x), metricExteriorInnerAt_smul_left]
  -- Stokes for `η ∧ θ`
  have hwc : IsCompact (closure {x | DifferentialForm.wedge (k := 2) (l := 1) η θ x ≠ 0}) :=
    hθc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_right η θ h0))
  have hst := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o _ hwc
  have hd := DifferentialForm.exteriorDerivative_wedge η θ
  have h₁ : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 2) (p := 1) (n := 1) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, neg_one_sq, one_smul] at hd
  rw [hd] at hst
  have hc1 : IsCompact (closure {x | DifferentialForm.wedge (k := 2 + 1) (l := 1) γ θ x ≠ 0}) :=
    hθc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_right γ θ h0))
  have hc2 : IsCompact (closure {x | DifferentialForm.wedge (k := 2) (l := 2) η
      (DifferentialForm.exteriorDerivative θ) x ≠ 0}) :=
    (isCompact_support_exteriorDerivative hθc).of_isClosed_subset isClosed_closure
      (closure_mono fun x hx h0 => hx (wedge_apply_eq_zero_of_right η _ h0))
  rw [integralTopForm_add g o _ _ (integrable_topFormDensity_of_isCompact g o _ hc1)
    (integrable_topFormDensity_of_isCompact g o _ hc2)] at hst
  -- the second term is `⟨u, dθ⟩ = 0`
  have h2 : integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) η
      (DifferentialForm.exteriorDerivative θ)) = 0 := by
    rw [integralTopForm_wedge_twoForm, ← metricFormL2Inner_hodgeStarTwoForm g o,
      metricHodgeStarTwoForm_apply_twice, metricHodgeStarTwoForm_apply_twice]
    exact h θ hθc
  rw [h2, add_zero] at hst
  rw [hI]
  exact hst

end Harmonic

/-! ### Gluing local representatives -/

section Glue

variable (g : SmoothRiemannianMetric 𝓘₄ U)

/-- `w` is represented near every point by a smooth two-form. -/
def LocallyRepresented (w : L2TwoFormHilbert g) : Prop :=
  ∀ p : U, ∃ V : Set U, IsOpen V ∧ p ∈ V ∧ ∃ v : DifferentialForm 𝓘₄ U 2,
    ∀ ψ : DifferentialForm 𝓘₄ U 2, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ V → ∀ hψ : ψ ∈ l2TwoForms g,
        ⟪w, toL2Hilbert g ψ hψ⟫ = metricFormL2Inner g v ψ

theorem toL2Hilbert_zero (h0 : (0 : DifferentialForm 𝓘₄ U 2) ∈ l2TwoForms g) :
    toL2Hilbert g 0 h0 = 0 := by
  unfold toL2Hilbert
  rw [← UniformSpace.Completion.coe_zero]
  rfl

theorem toL2Hilbert_sum {ι : Type*} (S : Finset ι) (ψ : ι → DifferentialForm 𝓘₄ U 2)
    (hψ : ∀ i, ψ i ∈ l2TwoForms g) (hs : ∑ i ∈ S, ψ i ∈ l2TwoForms g) :
    toL2Hilbert g (∑ i ∈ S, ψ i) hs = ∑ i ∈ S, toL2Hilbert g (ψ i) (hψ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact toL2Hilbert_zero g _
  | insert j S hj ih =>
    have hS : ∑ i ∈ S, ψ i ∈ l2TwoForms g := Submodule.sum_mem _ fun i _ => hψ i
    rw [toL2Hilbert_congr g (Finset.sum_insert hj) hs (add_mem (hψ j) hS),
      toL2Hilbert_add g (hψ j) hS, ih hS, Finset.sum_insert hj]

omit [T2Space U] [SigmaCompactSpace U] in
theorem form_sum_apply {k : ℕ} {ι : Type*} (S : Finset ι) (f : ι → DifferentialForm 𝓘₄ U k)
    (x : U) : (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, DifferentialForm.add_apply, ih]

omit [T2Space U] [SigmaCompactSpace U] in
theorem mei_sum_left {ι : Type*} (S : Finset ι) (x : U)
    (f : ι → TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ) (b : TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (∑ i ∈ S, f i) b = ∑ i ∈ S, metricExteriorInnerAt g x (f i) b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, metricExteriorInnerAt_add_left, ih]

/-- **Gluing.** Local smooth representatives glue to a global one. -/
theorem exists_global_rep {w : L2TwoFormHilbert g} (hloc : LocallyRepresented g w) :
    ∃ v : DifferentialForm 𝓘₄ U 2, ∀ ψ : DifferentialForm 𝓘₄ U 2,
      IsCompact (closure {x | ψ x ≠ 0}) → ∀ hψ : ψ ∈ l2TwoForms g,
        ⟪w, toL2Hilbert g ψ hψ⟫ = metricFormL2Inner g v ψ := by
  choose V hVo hpV v hv using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘₄ isClosed_univ V hVo
    (fun x _ => mem_iUnion.mpr ⟨x, hpV x⟩)
  let t : U → (x : U) → TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ := fun i x => ρ i x • v i x
  have hlf : LocallyFinite fun i => {x : U | t i x ≠ 0} :=
    ρ.locallyFinite.subset fun i x hx h0 => hx (by
      show ρ i x • v i x = 0
      rw [show ρ i x = 0 from h0, zero_smul])
  have hti : ∀ i, ContMDiff 𝓘₄ ((𝓘₄).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x : U => TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ) x (t i x)) :=
    fun i x => ((ρ i).contMDiff x).smul_section ((v i).contMDiff x)
  let vg : DifferentialForm 𝓘₄ U 2 :=
    ⟨fun x => ∑' i, t i x, ContMDiff.sum_section_of_locallyFinite hlf hti⟩
  refine ⟨vg, fun ψ hψc hψ => ?_⟩
  -- the finitely many indices meeting the support of `ψ`
  have hfin := ρ.locallyFinite.closure.finite_nonempty_inter_compact hψc
  set S := hfin.toFinset
  have hzero : ∀ i ∉ S, ∀ x ∈ closure {x | ψ x ≠ 0}, ρ i x = 0 := by
    intro i hi x hx
    by_contra hne
    exact hi (hfin.mem_toFinset.mpr ⟨x, subset_closure hne, hx⟩)
  have hvg : ∀ x ∈ closure {x | ψ x ≠ 0}, vg x = ∑ i ∈ S, ρ i x • v i x := by
    intro x hx
    show ∑' i, t i x = _
    exact tsum_eq_sum fun i hi => by
      show ρ i x • v i x = 0
      rw [hzero i hi x hx, zero_smul]
  have hone : ∀ x ∈ closure {x | ψ x ≠ 0}, ∑ i ∈ S, ρ i x = 1 := by
    intro x hx
    rw [← ρ.sum_eq_one (mem_univ x), finsum_eq_sum_of_support_subset]
    intro i hi
    by_contra hni
    exact hi (hzero i (by simpa using hni) x hx)
  -- the pieces `ρᵢ ψ`
  let ψi : U → DifferentialForm 𝓘₄ U 2 := fun i => formCutoff (ρ i) (ρ i).contMDiff ψ
  have hψic : ∀ i, IsCompact (closure {x | ψi i x ≠ 0}) := fun i =>
    hψc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx (by
      show ρ i x • ψ x = 0
      rw [show ψ x = 0 by simpa using h0, smul_zero]))
  have hψiV : ∀ i, closure {x | ψi i x ≠ 0} ⊆ V i := fun i =>
    (closure_mono (s := {x | ψi i x ≠ 0}) (t := Function.support (ρ i))
      fun x (hx : ψi i x ≠ 0) => Function.mem_support.mpr fun h0 => hx (by
      show ρ i x • ψ x = 0
      rw [h0, zero_smul])).trans (hρ i)
  have hψiL : ∀ i, ψi i ∈ l2TwoForms g := fun i => mem_l2TwoForms_of_isCompact g (hψic i)
  have hsumψ : ∑ i ∈ S, ψi i = ψ := by
    apply ContMDiffSection.ext
    intro x
    rw [form_sum_apply]
    by_cases hx : x ∈ closure {x | ψ x ≠ 0}
    · simp only [ψi, formCutoff_apply]
      rw [← Finset.sum_smul, hone x hx, one_smul]
    · have h0 : ψ x = 0 := by
        by_contra hne
        exact hx (subset_closure hne)
      simp only [ψi, formCutoff_apply, h0, smul_zero, Finset.sum_const_zero]
  have hint : ∀ i, Integrable (fun x => metricExteriorInnerAt g x (v i x) (ψi i x))
      (riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) := fun i => by
    let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘₄) (M := U) g
    refine (contMDiff_metricExteriorInnerAt g (v i) (ψi i)).continuous.integrable_of_hasCompactSupport ?_
    refine (hψic i).of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    show metricExteriorInnerAt g x (v i x) (ψi i x) = 0
    rw [show ψi i x = 0 by simpa using h0, metricExteriorInnerAt_symm,
      metricExteriorInnerAt_zero_left]
  calc ⟪w, toL2Hilbert g ψ hψ⟫
      = ⟪w, toL2Hilbert g (∑ i ∈ S, ψi i) (hsumψ ▸ hψ)⟫ :=
        congrArg _ (toL2Hilbert_congr g hsumψ.symm _ _)
    _ = ∑ i ∈ S, ⟪w, toL2Hilbert g (ψi i) (hψiL i)⟫ := by
        rw [toL2Hilbert_sum g S ψi hψiL, inner_sum]
    _ = ∑ i ∈ S, metricFormL2Inner g (v i) (ψi i) :=
        Finset.sum_congr rfl fun i _ => hv i (ψi i) (hψic i) (hψiV i) (hψiL i)
    _ = metricFormL2Inner g vg ψ := by
        unfold metricFormL2Inner
        rw [← integral_finsetSum S fun i _ => hint i]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ closure {x | ψ x ≠ 0}
        · show ∑ i ∈ S, metricExteriorInnerAt g x (v i x) (ρ i x • ψ x) =
            metricExteriorInnerAt g x (vg x) (ψ x)
          rw [hvg x hx]
          rw [mei_sum_left]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x (v i x) (ρ i x • ψ x),
            metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x (ψ x) (v i x)]
        · have h0 : ψ x = 0 := by
            by_contra hne
            exact hx (subset_closure hne)
          show ∑ i ∈ S, metricExteriorInnerAt g x (v i x) (ρ i x • ψ x) =
            metricExteriorInnerAt g x (vg x) (ψ x)
          simp only [h0, smul_zero]
          rw [metricExteriorInnerAt_symm g x (vg x), metricExteriorInnerAt_zero_left]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_zero_left]

end Glue

/-! ### Assembly -/

section Assembly

variable (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4)

/-- **W3.** A weakly closed and coclosed element that is locally represented by smooth forms is
a smooth `L²` harmonic two-form. -/
theorem exists_l2Harmonic_of_locallyRepresented (w : L2TwoFormHilbert g)
    (hco : ∀ φ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {p | φ p ≠ 0}) →
      ∀ hd : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g, ⟪w, toL2Hilbert g _ hd⟫ = 0)
    (hcl : ∀ θ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {p | θ p ≠ 0}) →
      ∀ hd : metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative θ) ∈ l2TwoForms g,
        ⟪w, toL2Hilbert g _ hd⟫ = 0)
    (hloc : LocallyRepresented g w) :
    ∃ v ∈ l2HarmonicTwoForms g o, ∃ hv : v ∈ l2TwoForms g, toL2Hilbert g v hv = w := by
  obtain ⟨v, hrep⟩ := exists_global_rep g hloc
  obtain ⟨hvL, hvw⟩ := exists_toL2Hilbert_eq_of_pairing g w v hrep
  have hδ : DifferentialForm.exteriorDerivative (metricHodgeStarTwoForm g o v) = 0 :=
    exteriorDerivative_star_eq_zero_of_weak g o v fun θ hθ => by
      have hdc := isCompact_support_exteriorDerivative hθ
      rw [← hrep _ hdc (mem_l2TwoForms_of_isCompact g hdc)]
      exact hco θ hθ _
  have hd : DifferentialForm.exteriorDerivative v = 0 := by
    have h := exteriorDerivative_star_eq_zero_of_weak g o (metricHodgeStarTwoForm g o v)
      fun θ hθ => by
        have hdc := isCompact_support_star2 g o (isCompact_support_exteriorDerivative hθ)
        rw [← metricFormL2Inner_hodgeStarTwoForm g o, metricHodgeStarTwoForm_apply_twice,
          ← hrep _ hdc (mem_l2TwoForms_of_isCompact g hdc)]
        exact hcl θ hθ _
    rwa [metricHodgeStarTwoForm_apply_twice] at h
  exact ⟨v, ⟨hd, hδ, hvL⟩, hvL, hvw⟩

/-- **Weyl's lemma from local representability.** -/
theorem weakHarmonicTwoFormsSmooth_of_local
    (hW2 : ∀ w : L2TwoFormHilbert g,
      (∀ φ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {p | φ p ≠ 0}) →
        ∀ hd : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g,
          ⟪w, toL2Hilbert g _ hd⟫ = 0) →
      (∀ θ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {p | θ p ≠ 0}) →
        ∀ hd : metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative θ) ∈
          l2TwoForms g, ⟪w, toL2Hilbert g _ hd⟫ = 0) →
      LocallyRepresented g w) :
    WeakHarmonicTwoFormsSmooth g o :=
  fun w hco hcl => exists_l2Harmonic_of_locallyRepresented g o w hco hcl (hW2 w hco hcl)

end Assembly

end Weyl

end IndexTheory

end
