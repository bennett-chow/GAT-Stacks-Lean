import IndexTheory.Hodge.CylindricalEndSignature
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The `L²` layer of E6: harmonic representatives modulo regularity

For an oriented Riemannian four-manifold `(U, g, o)` (no end structure needed):

* `l2TwoForms g`, `L2TwoForm g`: smooth square-integrable two-forms with the `L²` inner product
  `⟨v, w⟩ = ∫ ⟨v, w⟩_g dV`; `L2TwoFormHilbert g` is its completion (the `L²` space of two-forms),
  `toL2Hilbert` the inclusion, `inner_toL2Hilbert` its inner product.
* `exactCcClosure g`: the closure of `{dφ : φ a compactly supported one-form}`.
* `exists_weakHarmonic_rep`: for a compactly supported closed two-form `α`, `w = α - Pα`
  (`P` the orthogonal projection onto `exactCcClosure g`) is weakly coclosed (`⟨w, dφ⟩ = 0`),
  weakly closed (`⟨w, ⋆dθ⟩ = 0`), and `⟨w, ⋆ζ⟩ = ∫ α ∧ ζ` for every closed `ζ` with `⋆ζ` in `L²`.
* `WeakHarmonicTwoFormsSmooth g o`: the regularity hypothesis (Weyl's lemma): every weakly closed
  and coclosed element of `L2TwoFormHilbert g` is `toL2Hilbert v` for a smooth `L²` harmonic `v`.
* `hasWeakL2HarmonicReps_of_smooth`: regularity implies `HasWeakL2HarmonicReps g o` (weak E6);
  `CylindricalEnd.boundarySig_eq_of_regular`: hence E7 on `int K` under regularity alone.
-/

noncomputable section

open CategoryTheory
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff _root_.Topology

namespace IndexTheory

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped RealInnerProductSpace

section L2Layer

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)

/-- Smooth square-integrable two-forms. -/
def l2TwoForms : Submodule ℝ (DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2) where
  carrier := {w | Integrable (fun x => metricExteriorInnerAt g x (w x) (w x))
    (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ContMDiffSection.coe_zero, Pi.zero_apply,
      metricExteriorInnerAt_zero_left]
    exact integrable_zero _ _ _
  add_mem' {α β} hα hβ := by
    have hab := integrable_metricExteriorInnerAt_of_sq g hα hβ
    have hba := integrable_metricExteriorInnerAt_of_sq g hβ hα
    refine (((Integrable.add hα hab).add hba).add hβ).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, DifferentialForm.add_apply]
    rw [metricExteriorInnerAt_add_self]
  smul_mem' c α hα := by
    refine (Integrable.const_mul hα (c * c)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [DifferentialForm.smul_apply, metricExteriorInnerAt_smul_left]
    rw [metricExteriorInnerAt_symm g x (α x) (c • α x), metricExteriorInnerAt_smul_left,
      metricExteriorInnerAt_symm g x (α x)]
    ring

/-- Compactly supported two-forms are square integrable. -/
theorem mem_l2TwoForms_of_isCompact {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hα : IsCompact (closure {x | α x ≠ 0})) : α ∈ l2TwoForms g := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine (contMDiff_metricExteriorInnerAt g α α).continuous.integrable_of_hasCompactSupport ?_
  refine hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
  show metricExteriorInnerAt g x (α x) (α x) = 0
  rw [h0, metricExteriorInnerAt_zero_left]

/-- The star preserves square integrability. -/
theorem star_mem_l2TwoForms (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2} (hw : w ∈ l2TwoForms g) :
    metricHodgeStarTwoForm g o w ∈ l2TwoForms g :=
  Integrable.congr hw (Filter.Eventually.of_forall fun x =>
    (metricExteriorInnerAt_hodgeStarTwoForm g o w w x).symm)

theorem metricFormL2Inner_add_left_of_l2 {α β γ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hα : α ∈ l2TwoForms g) (hβ : β ∈ l2TwoForms g) (hγ : γ ∈ l2TwoForms g) :
    metricFormL2Inner g (α + β) γ = metricFormL2Inner g α γ + metricFormL2Inner g β γ := by
  simp only [metricFormL2Inner, DifferentialForm.add_apply, metricExteriorInnerAt_add_left]
  exact integral_add (integrable_metricExteriorInnerAt_of_sq g hα hγ)
    (integrable_metricExteriorInnerAt_of_sq g hβ hγ)

/-- **`L²` two-forms**: smooth square-integrable two-forms with the `L²` inner product
(a type synonym of `l2TwoForms g`). -/
def L2TwoForm : Type := l2TwoForms g

instance : AddCommGroup (L2TwoForm g) := inferInstanceAs (AddCommGroup (l2TwoForms g))

instance : Module ℝ (L2TwoForm g) := inferInstanceAs (Module ℝ (l2TwoForms g))

/-- The underlying form. -/
def L2TwoForm.form (v : L2TwoForm g) : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 :=
  Subtype.val (show l2TwoForms g from v)

theorem L2TwoForm.form_mem (v : L2TwoForm g) : L2TwoForm.form g v ∈ l2TwoForms g :=
  Subtype.property (show l2TwoForms g from v)

instance l2TwoFormCore : InnerProductSpace.Core ℝ (L2TwoForm g) where
  inner v w := metricFormL2Inner g (L2TwoForm.form g v) (L2TwoForm.form g w)
  conj_inner_symm v w := by
    simp only [conj_trivial]
    exact metricFormL2Inner_symm g _ _
  re_inner_nonneg v := metricFormL2Inner_self_nonneg g _
  add_left u v w := metricFormL2Inner_add_left_of_l2 g (L2TwoForm.form_mem g u)
    (L2TwoForm.form_mem g v) (L2TwoForm.form_mem g w)
  smul_left v w r := by
    simp only [conj_trivial]
    exact metricFormL2Inner_smul_left g r _ _
  definite v hv := by
    let _ := riemannianVolumeMeasure_isOpenPosMeasure
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x => metricExteriorInnerAt_self_nonneg g x (L2TwoForm.form g v x))
      (L2TwoForm.form_mem g v)).mp hv
    have he := (contMDiff_metricExteriorInnerAt g (L2TwoForm.form g v)
      (L2TwoForm.form g v)).continuous.ae_eq_iff_eq
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g)
      continuous_const |>.mp hae
    have h0 : L2TwoForm.form g v = 0 := by
      apply ContMDiffSection.ext
      intro x
      exact (metricExteriorInnerAt_self_eq_zero g x _).mp (congrFun he x)
    exact Subtype.ext h0

instance : NormedAddCommGroup (L2TwoForm g) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (L2TwoForm g) := InnerProductSpace.ofCore _

/-- The Hilbert space of `L²` two-forms: the completion of the smooth square-integrable ones. -/
abbrev L2TwoFormHilbert : Type := UniformSpace.Completion (L2TwoForm g)

/-- A square-integrable smooth two-form as an element of `L2TwoForm g`. -/
def L2TwoForm.mk (v : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2)
    (hv : v ∈ l2TwoForms g) : L2TwoForm g :=
  (⟨v, hv⟩ : l2TwoForms g)

/-- A square-integrable smooth two-form as an element of the `L²` Hilbert space. -/
def toL2Hilbert (v : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2)
    (hv : v ∈ l2TwoForms g) : L2TwoFormHilbert g :=
  ((L2TwoForm.mk g v hv : L2TwoForm g) : UniformSpace.Completion (L2TwoForm g))

theorem inner_toL2Hilbert {v w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hv : v ∈ l2TwoForms g) (hw : w ∈ l2TwoForms g) :
    ⟪toL2Hilbert g v hv, toL2Hilbert g w hw⟫ = metricFormL2Inner g v w := by
  unfold toL2Hilbert
  rw [UniformSpace.Completion.inner_coe]
  rfl

/-- The closure of `{dφ : φ compactly supported}` in the `L²` Hilbert space. -/
def exactCcClosure : Submodule ℝ (L2TwoFormHilbert g) :=
  (Submodule.span ℝ {x | ∃ φ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
    IsCompact (closure {p | φ p ≠ 0}) ∧ ∃ hd : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g,
      x = toL2Hilbert g _ hd}).topologicalClosure

instance : (exactCcClosure g).HasOrthogonalProjection := by
  have : CompleteSpace (exactCcClosure g) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

theorem inner_eq_zero_of_mem_exactCcClosure {v : L2TwoFormHilbert g}
    (h : ∀ φ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
      IsCompact (closure {p | φ p ≠ 0}) →
        ∀ hd : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g, ⟪v, toL2Hilbert g _ hd⟫ = 0)
    {e : L2TwoFormHilbert g} (he : e ∈ exactCcClosure g) : ⟪v, e⟫ = 0 := by
  have hle : exactCcClosure g ≤ LinearMap.ker ((innerSL ℝ v : L2TwoFormHilbert g →L[ℝ] ℝ) :
      L2TwoFormHilbert g →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rintro x ⟨φ, hφ, hd, rfl⟩
    show (innerSL ℝ v) (toL2Hilbert g _ hd) = 0
    rw [innerSL_apply_apply]
    exact h φ hφ hd
  have h2 : (innerSL ℝ v) e = 0 := hle he
  rw [innerSL_apply_apply] at h2
  exact h2

variable (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)

/-- `⟨β, ⋆γ⟩_{L²} = ∫ β ∧ γ`. -/
theorem metricFormL2Inner_star_eq (β γ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2) :
    metricFormL2Inner g β (metricHodgeStarTwoForm g o γ) =
      integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) β γ) := by
  have h : integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) β γ) =
      metricFormL2Inner g β (metricHodgeStarTwoForm g o γ) := integralTopForm_wedge_twoForm g o β γ
  exact h.symm

/-- `∫ η ∧ dθ = 0` for a closed two-form `η` and a compactly supported one-form `θ`. -/
theorem integral_closed_wedge_d (η : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2)
    (hη : DifferentialForm.exteriorDerivative η = 0)
    {θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1}
    (hθ : IsCompact (closure {x | θ x ≠ 0})) :
    integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) η
      (DifferentialForm.exteriorDerivative θ)) = 0 := by
  have hc : IsCompact (closure {x | DifferentialForm.wedge (k := 2) (l := 1) η θ x ≠ 0}) :=
    hθ.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_right η θ h0))
  have hst := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o _ hc
  have hz : DifferentialForm.wedge (k := 2 + 1) (l := 1)
      (0 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (2 + 1)) θ = 0 := by
    have h0 := DifferentialForm.smul_wedge (0 : ℝ)
      (0 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (2 + 1)) θ
    rw [zero_smul, zero_smul] at h0
    exact h0
  have hd := DifferentialForm.exteriorDerivative_wedge η θ
  have h₁ : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 2) (p := 1) (n := 1) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, hη, hz, zero_add, neg_one_sq,
    one_smul] at hd
  rw [hd] at hst
  exact hst

/-- `⟨dφ, ⋆ζ⟩_{L²} = 0` for a closed two-form `ζ` and a compactly supported one-form `φ`. -/
theorem metricFormL2Inner_d_star_closed
    {φ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1}
    (hφ : IsCompact (closure {x | φ x ≠ 0}))
    (ζ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2)
    (hζ : DifferentialForm.exteriorDerivative ζ = 0) :
    metricFormL2Inner g (DifferentialForm.exteriorDerivative φ) (metricHodgeStarTwoForm g o ζ) =
      0 := by
  rw [← metricFormL2Inner_hodgeStarTwoForm g o, metricHodgeStarTwoForm_apply_twice,
    metricFormL2Inner_symm, metricFormL2Inner_star_eq]
  exact integral_closed_wedge_d g o ζ hζ hφ

/-- **The regularity hypothesis (Weyl's lemma for `L²` two-forms).** Every element of the `L²`
Hilbert space that is weakly coclosed (`⟨w, dφ⟩ = 0`) and weakly closed (`⟨w, ⋆dθ⟩ = 0`) for all
compactly supported one-forms `φ`, `θ` is represented by a smooth `L²` harmonic two-form. -/
def WeakHarmonicTwoFormsSmooth : Prop :=
  ∀ w : L2TwoFormHilbert g,
    (∀ φ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
      IsCompact (closure {p | φ p ≠ 0}) →
        ∀ hd : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g,
          ⟪w, toL2Hilbert g _ hd⟫ = 0) →
    (∀ θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
      IsCompact (closure {p | θ p ≠ 0}) →
        ∀ hd : metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative θ) ∈ l2TwoForms g,
          ⟪w, toL2Hilbert g _ hd⟫ = 0) →
    ∃ v ∈ l2HarmonicTwoForms g o, ∃ hv : v ∈ l2TwoForms g, toL2Hilbert g v hv = w

/-- **The `L²` representative.** For a compactly supported closed two-form `α`, `w = α - Pα`
(`P` the orthogonal projection onto the closure of `{dφ}`) is weakly closed and coclosed and has
the same pairings as `α` against `⋆ζ` for compactly supported closed `ζ`. -/
theorem exists_weakHarmonic_rep {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hα : DifferentialForm.exteriorDerivative α = 0) (hαc : IsCompact (closure {x | α x ≠ 0})) :
    ∃ w : L2TwoFormHilbert g,
      (∀ φ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
        IsCompact (closure {p | φ p ≠ 0}) →
          ∀ hd : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g,
            ⟪w, toL2Hilbert g _ hd⟫ = 0) ∧
      (∀ θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
        IsCompact (closure {p | θ p ≠ 0}) →
          ∀ hd : metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative θ) ∈ l2TwoForms g,
            ⟪w, toL2Hilbert g _ hd⟫ = 0) ∧
      (∀ ζ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2,
        DifferentialForm.exteriorDerivative ζ = 0 →
          ∀ hζ : metricHodgeStarTwoForm g o ζ ∈ l2TwoForms g,
            ⟪w, toL2Hilbert g _ hζ⟫ =
              integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) α ζ)) := by
  have hαL := mem_l2TwoForms_of_isCompact g hαc
  obtain ⟨y, hyE, hperp⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := exactCcClosure g)
      (toL2Hilbert g α hαL)
  -- `y` is orthogonal to `⋆ζ` for every closed `ζ`
  have hyz : ∀ ζ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2,
      DifferentialForm.exteriorDerivative ζ = 0 →
        ∀ hζ : metricHodgeStarTwoForm g o ζ ∈ l2TwoForms g, ⟪y, toL2Hilbert g _ hζ⟫ = 0 := by
    intro ζ hζ hζL
    rw [real_inner_comm]
    refine inner_eq_zero_of_mem_exactCcClosure g (fun φ hφ hd => ?_) hyE
    rw [inner_toL2Hilbert, metricFormL2Inner_symm]
    exact metricFormL2Inner_d_star_closed g o hφ ζ hζ
  refine ⟨toL2Hilbert g α hαL - y, fun φ hφ hd => ?_, fun θ hθ hd => ?_, fun ζ hζ hζL => ?_⟩
  · rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hperp _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hd, rfl⟩))
  · have hdd : DifferentialForm.exteriorDerivative (DifferentialForm.exteriorDerivative θ) = 0 :=
      DifferentialForm.exteriorDerivative_sq θ
    rw [inner_sub_left, hyz _ hdd hd, sub_zero, inner_toL2Hilbert, metricFormL2Inner_star_eq]
    exact integral_closed_wedge_d g o α hα hθ
  · rw [inner_sub_left, hyz ζ hζ hζL, sub_zero, inner_toL2Hilbert, metricFormL2Inner_star_eq]

/-- **E6 from regularity.** Under `WeakHarmonicTwoFormsSmooth`, every compactly supported closed
two-form has an `L²` harmonic two-form with the same wedge pairings against compactly supported
closed two-forms. -/
theorem hasWeakL2HarmonicReps_of_smooth (hreg : WeakHarmonicTwoFormsSmooth g o) :
    HasWeakL2HarmonicReps g o := by
  intro α hα hαc
  obtain ⟨w, h1, h2, h3⟩ := exists_weakHarmonic_rep g o hα hαc
  obtain ⟨v, hv, hvL, rfl⟩ := hreg w h1 h2
  refine ⟨v, hv, fun ζ hζ hζc => ?_⟩
  have hζL := star_mem_l2TwoForms g o (mem_l2TwoForms_of_isCompact g hζc)
  rw [← h3 ζ hζ hζL, inner_toL2Hilbert, metricFormL2Inner_star_eq]

end L2Layer

end IndexTheory

namespace IndexTheory

section SignatureFromRegularity

open DeRham IndexTheory.Topology

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))}
  {o : ManifoldOrientation (𝓡∂ 4) K 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **E7 given the regularity hypothesis.** If weakly harmonic `L²` two-forms on `int K` are
smooth (`WeakHarmonicTwoFormsSmooth`), the boundary signature of `K` is the signature of the
`L²` wedge pairing on `L²` harmonic two-forms. -/
theorem CylindricalEnd.boundarySig_eq_of_regular
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hreg : WeakHarmonicTwoFormsSmooth g (interiorOrientation o)) :
    boundarySignature o =
      (sigPos (LinearMap.BilinMap.toQuadraticMap
        (l2HarmonicWedgePairing g (interiorOrientation o))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          (l2HarmonicWedgePairing g (interiorOrientation o))) :=
  C.boundarySig_eq_of_weakReps (hasWeakL2HarmonicReps_of_smooth g _ hreg)

end SignatureFromRegularity

end IndexTheory
