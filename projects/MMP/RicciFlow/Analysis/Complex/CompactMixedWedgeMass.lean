/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.KahlerEnergyNormalization

/-!
Native mixed wedges and compactly supported smooth potential mass variations.
All top-form coefficients use the original complex orientation and Euclidean volume.
-/
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Topology
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
namespace DifferentialGeometry.ComplexDifferential.MixedMass

/-- Ordered native mixed wedge. Only the finite degree arithmetic is reindexed. -/
def mixedWedge {d : ℕ} : (k : ℕ) → (Fin k → RealForm d 2) → RealForm d (2 * k)
  | 0, _ => constOfIsEmpty ℝ (Model d) (Fin 0) 1
  | k + 1, α => domDomCongr (finCongr (by omega : 2 + 2 * k = 2 * (k + 1)))
      (α 0 ∧[ℝ] mixedWedge k (fun i => α i.succ))

/-- The actual mixed form field on the original complex Euclidean model. -/
def mixedField {d k : ℕ} (α : Fin k → Model d → RealForm d 2)
    (x : Model d) : RealForm d (2 * k) := mixedWedge k (fun i => α i x)

/-- Simultaneous genuine alternating-Hessian perturbations of the given forms. -/
def perturbed {d k : ℕ} (α : Fin k → Model d → RealForm d 2)
    (u : Fin k → Model d → ℝ) (i : Fin k) (x : Model d) : RealForm d 2 :=
  α i x + ddC (u i) x

/-- Unnormalized native top-form coefficient, in the fixed complex orientation. -/
def mixedMass {n : ℕ} (α : Fin (n + 1) → Model (n + 1) → RealForm (n + 1) 2)
    (x : Model (n + 1)) : ℝ := topCoeff rfl (mixedField α x)

/-- The literal difference; individual background masses need not be integrable. -/
def mixedVariation {n : ℕ}
    (α : Fin (n + 1) → Model (n + 1) → RealForm (n + 1) 2)
    (u : Fin (n + 1) → Model (n + 1) → ℝ) (x : Model (n + 1)) : ℝ :=
  mixedMass (perturbed α u) x - mixedMass α x

/-- Smoothness, closedness and actual J-invariance are produced for the mixed wedge. -/
def MixedFieldContract : Prop :=
  ∀ (d k : ℕ) (Ω : Set (Model d)), IsOpen Ω →
  ∀ (α : Fin k → Model d → RealForm d 2),
    (∀ i, ContDiffOn ℝ ∞ (α i) Ω) →
    (∀ i x, x ∈ Ω → _root_.extDeriv (α i) x = 0) →
    ContDiffOn ℝ ∞ (mixedField α) Ω ∧
    (∀ x, x ∈ Ω → _root_.extDeriv (mixedField α) x = 0) ∧
    ((∀ i x, x ∈ Ω →
      (α i x).compContinuousLinearMap (complexJ d) = α i x) →
      ∀ x, x ∈ Ω →
        (mixedField α x).compContinuousLinearMap (complexJ d) = mixedField α x)

/-- Compact-test transfer of ddC, with the exact factor from native weightedCross.
The C0 estimate has no derivative hypothesis on the potential beyond smoothness.
Its right-hand mixed mass remains an explicit quantity, not a supplied bound. -/
def LocalTransferContract : Prop :=
  ∀ (n : ℕ) (Ω : Set (Model (n + 1))), IsOpen Ω →
  ∀ (α : Fin n → Model (n + 1) → RealForm (n + 1) 2),
    (∀ i, ContDiffOn ℝ ∞ (α i) Ω) →
    (∀ i x, x ∈ Ω → _root_.extDeriv (α i) x = 0) →
    (∀ i x, x ∈ Ω → (α i x).compContinuousLinearMap (complexJ (n + 1)) = α i x) →
  ∀ (φ χ : Model (n + 1) → ℝ),
    ContDiffOn ℝ ∞ φ Ω → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
    let T := mixedField α
    Integrable (fun x => χ x * weightedTrace (T x) (ddC φ x)) ∧
    Integrable (weightedCross T χ φ) ∧
    Integrable (fun x => φ x * weightedTrace (T x) (ddC χ x)) ∧
    Integrable (fun x => |weightedTrace (T x) (ddC χ x)|) ∧
    (∫ x, χ x * weightedTrace (T x) (ddC φ x)) =
      -(1 / 2 : ℝ) * ∫ x, weightedCross T χ φ x ∧
    (∫ x, χ x * weightedTrace (T x) (ddC φ x)) =
      ∫ x, φ x * weightedTrace (T x) (ddC χ x) ∧
    ∀ A : ℝ, 0 ≤ A → (∀ x, x ∈ tsupport χ → |φ x| ≤ A) →
      |∫ x, χ x * weightedTrace (T x) (ddC φ x)| ≤
        A * ∫ x, |weightedTrace (T x) (ddC χ x)|

/-- Compactly supported smooth potential changes preserve the total mixed-mass
DIFFERENCE on the same model. No finite-volume or separate-integrability premise. -/
def CompactVariationContract : Prop :=
  ∀ (n : ℕ) (Ω : Set (Model (n + 1))), IsOpen Ω →
  ∀ (α : Fin (n + 1) → Model (n + 1) → RealForm (n + 1) 2),
    (∀ i, ContDiffOn ℝ ∞ (α i) Ω) →
    (∀ i x, x ∈ Ω → _root_.extDeriv (α i) x = 0) →
  ∀ (u : Fin (n + 1) → Model (n + 1) → ℝ),
    (∀ i, ContDiff ℝ ∞ (u i)) → (∀ i, HasCompactSupport (u i)) →
    (∀ i, tsupport (u i) ⊆ Ω) →
    HasCompactSupport (mixedVariation α u) ∧
    tsupport (mixedVariation α u) ⊆ ⋃ i, tsupport (u i) ∧
    Integrable (mixedVariation α u) ∧
    (∫ x, mixedVariation α u x) = 0

/-- The complete smooth mixed-field, local transfer and compact variation family. -/
def FullContract : Prop :=
  MixedFieldContract ∧ LocalTransferContract ∧ CompactVariationContract

end DifferentialGeometry.ComplexDifferential.MixedMass

namespace DifferentialGeometry.ComplexDifferential.MixedMass

private theorem contDiffOn_finCongr {d m k : ℕ} (h : m = k)
    {Ω : Set (Model d)} {a : Model d → RealForm d m} (ha : ContDiffOn ℝ ∞ a Ω) :
    ContDiffOn ℝ ∞ (fun x => domDomCongr (finCongr h) (a x)) Ω := by
  subst k
  simpa using ha

private theorem extDeriv_finCongr_zero {d m k : ℕ} (h : m = k)
    {a : Model d → RealForm d m} {x : Model d} (ha : _root_.extDeriv a x = 0) :
    _root_.extDeriv (fun y => domDomCongr (finCongr h) (a y)) x = 0 := by
  subst k
  simpa using ha

private theorem domDomCongr_zero_iff {d m k : ℕ} (e : Fin m ≃ Fin k)
    (a : RealForm d m) : domDomCongr e a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext v
    change a v = 0
    have hv := congrArg (fun b : RealForm d k => b (v ∘ e.symm)) h
    change a ((v ∘ e.symm) ∘ e) = 0 at hv
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hv
  · rintro rfl
    ext v
    rfl

/-- Distinct smooth two-form factors produce a smooth native mixed form. -/
theorem contDiffOn_mixedField {d k : ℕ} {Ω : Set (Model d)}
    {α : Fin k → Model d → RealForm d 2}
    (ha : ∀ i, ContDiffOn ℝ ∞ (α i) Ω) : ContDiffOn ℝ ∞ (mixedField α) Ω := by
  induction k with
  | zero => exact contDiffOn_const
  | succ k ih =>
    unfold mixedField
    simp only [mixedWedge]
    apply contDiffOn_finCongr
    exact DifferentialGeometry.DifferentialForm.contDiffOn_wedge_product_infty _ _
      (ha 0) (ih (fun i => ha i.succ))

/-- Pullback by the actual complex structure preserves each mixed factor. -/
theorem mixedWedge_comp_complexJ {d k : ℕ} (α : Fin k → RealForm d 2)
    (ha : ∀ i, (α i).compContinuousLinearMap (complexJ d) = α i) :
    (mixedWedge k α).compContinuousLinearMap (complexJ d) = mixedWedge k α := by
  induction k with
  | zero => exact DifferentialGeometry.DifferentialForm.constOfIsEmpty_compContinuousLinearMap _ _
  | succ k ih =>
    rw [mixedWedge, DifferentialGeometry.DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialGeometry.DifferentialForm.wedge_product_compContinuousLinearMap,
      ha 0, ih _ (fun i => ha i.succ)]

/-- Closedness of all actual factors implies closedness of their mixed wedge. -/
theorem extDeriv_mixedField_eq_zero {d k : ℕ} {Ω : Set (Model d)} (hΩ : IsOpen Ω)
    {α : Fin k → Model d → RealForm d 2}
    (ha : ∀ i, ContDiffOn ℝ ∞ (α i) Ω)
    (hc : ∀ i x, x ∈ Ω → _root_.extDeriv (α i) x = 0)
    {x : Model d} (hx : x ∈ Ω) : _root_.extDeriv (mixedField α) x = 0 := by
  induction k with
  | zero =>
    change alternatizeUncurryFin (fderiv ℝ
      (fun _ : Model d => constOfIsEmpty ℝ (Model d) (Fin 0) (1 : ℝ)) x) = 0
    have hd : fderiv ℝ
        (fun _ : Model d => constOfIsEmpty ℝ (Model d) (Fin 0) (1 : ℝ)) x = 0 :=
      (hasFDerivAt_const _ x).fderiv
    rw [hd]
    exact (alternatizeUncurryFinCLM ℝ (Model d) ℝ).map_zero
  | succ k ih =>
    change _root_.extDeriv (fun y => domDomCongr (finCongr (by omega))
      (α 0 y ∧[ℝ] mixedField (fun i => α i.succ) y)) x = 0
    apply extDeriv_finCongr_zero
    have hw := _root_.DifferentialForm.extDeriv_wedge_at (α 0)
      (mixedField (fun i => α i.succ))
      (((ha 0).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      (((contDiffOn_mixedField (fun i => ha i.succ)).contDiffAt
        (hΩ.mem_nhds hx)).differentiableAt (by simp))
    rw [hc 0 x hx, ih (fun i => ha i.succ) (fun i => hc i.succ)] at hw
    apply (domDomCongr_zero_iff _ _).mp
    rw [hw]
    rw [← wedge_productL_apply, ← wedge_productL_apply]
    simp only [_root_.map_zero, _root_.zero_apply, smul_zero, add_zero]
    ext v
    rfl

/-- Complete native smooth/closed/J-invariant mixed-form constructor law. -/
theorem mixed_field_contract : MixedFieldContract := by
  intro d k Ω hΩ α ha hc
  refine ⟨contDiffOn_mixedField ha, fun x hx => extDeriv_mixedField_eq_zero hΩ ha hc hx, ?_⟩
  intro hJ x hx
  exact mixedWedge_comp_complexJ _ (fun i => hJ i x hx)

private theorem compact_stokes_degree {n k : ℕ} (hk : k + 1 = 2 * (n + 1))
    {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {β : Model (n + 1) → RealForm (n + 1) k}
    (hβ : ContDiffOn ℝ ∞ β Ω) (hc : HasCompactSupport β) (hs : tsupport β ⊆ Ω) :
    Integrable (fun x => topCoeff hk (_root_.extDeriv β x)) ∧
    (∫ x, topCoeff hk (_root_.extDeriv β x)) = 0 := by
  have h : k = 2 * n + 1 := by omega
  subst k
  exact compact_stokes hΩ hβ hc hs

private theorem topCoeff_reindex {n k l : ℕ} (h : k = l)
    (hl : l = 2 * (n + 1)) (α : RealForm (n + 1) k) :
    topCoeff hl (domDomCongr (finCongr h) α) = topCoeff (h.trans hl) α := by
  subst l
  rfl

private theorem wedge_one_apply {n : ℕ} (α β : RealForm n 1) (u v : Model n) :
    (α ∧[ℝ] β) ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] := by
  classical
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply, hp]
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [Finset.sum_insert (by simpa using hn :
    (1 : Equiv.Perm (Fin 2)) ∉
      ({Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2)))), Finset.sum_singleton]
  simp only [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe]
  simp only [Nat.factorial_one, mul_one, Nat.cast_one, inv_one, Nat.reduceAdd,
    Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, one_smul, Fin.isValue,
    Equiv.Perm.sign_swap', zero_ne_one, ↓reduceIte, Units.neg_smul, smul_eq_mul, one_mul]
  change tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) ![u, v] -
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) (![u, v] ∘ Equiv.swap 0 1) = _
  rw [tensorProductMap_apply, tensorProductMap_apply]
  have h0 : ![u, v] ∘ Fin.castAdd 1 = ![u] := by ext i; fin_cases i; rfl
  have h1 : ![u, v] ∘ Fin.natAdd 1 = ![v] := by ext i; fin_cases i; rfl
  have h2 : (![u, v] ∘ Equiv.swap 0 1) ∘ Fin.castAdd 1 = ![v] := by
    ext i; fin_cases i; simp
  have h3 : (![u, v] ∘ Equiv.swap 0 1) ∘ Fin.natAdd 1 = ![u] := by
    ext i; fin_cases i; simp
  rw [h0, h1, h2, h3]
  rfl

private theorem extDeriv_smul_one {n : ℕ} {a : Model n → ℝ}
    {η : Model n → RealForm n 1} {x : Model n}
    (ha : DifferentiableAt ℝ a x) (hη : DifferentiableAt ℝ η x) :
    _root_.extDeriv (fun y => a y • η y) x =
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1)
        (fderiv ℝ a x)) ∧[ℝ] η x) + a x • _root_.extDeriv η x := by
  have hr (p : Model n →L[ℝ] ℝ) (α : RealForm n 1) :
      alternatizeUncurryFin (p.smulRight α) =
      (ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ] α := by
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, alternatizeUncurryFin_apply, wedge_one_apply]
    have he (w : Model n) :
        (ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ![w] = p w := rfl
    rw [he, he]
    have hr1 : Fin.removeNth (1 : Fin 2) ![v 0, v 1] = ![v 0] := by
      ext i; fin_cases i; rfl
    simp [hr1, sub_eq_add_neg]
  rw [_root_.extDeriv, fderiv_fun_smul ha hη, alternatizeUncurryFin_add,
    alternatizeUncurryFin_smul, hr]
  exact add_comm _ _

private theorem closed_wedge_derivative {n : ℕ}
    {η : Model (n + 1) → RealForm (n + 1) 1}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)} {x : Model (n + 1)}
    (hη : DifferentiableAt ℝ η x) (hT : DifferentiableAt ℝ T x)
    (hc : _root_.extDeriv T x = 0) :
    topCoeff (by omega) (_root_.extDeriv (fun y => η y ∧[ℝ] T y) x) =
      weightedTrace (T x) (_root_.extDeriv η x) := by
  have h := _root_.DifferentialForm.extDeriv_wedge_at η T hη hT
  rw [hc] at h
  have hh := congrArg (topCoeff (n := n) (by omega)) h
  simpa only [Fin.finAddFlipAssoc, ← wedge_productL_apply, _root_.map_zero, smul_zero,
    add_zero, topCoeff_reindex, weightedTrace] using hh

private theorem contDiffOn_wedge {n k l : ℕ} {Ω : Set (Model n)}
    {a : Model n → RealForm n k} {b : Model n → RealForm n l}
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x => a x ∧[ℝ] b x) Ω :=
  (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
    |>.comp₂_contDiffOn ha hb

private theorem local_fderiv_contDiff {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {u : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (fderiv ℝ u) Ω := by
  intro x hx
  exact ((hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt

private theorem contDiffOn_weightedTrace {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {α : Model (n + 1) → RealForm (n + 1) 2}
    (hT : ContDiffOn ℝ ∞ T Ω) (hα : ContDiffOn ℝ ∞ α Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedTrace (T x) (α x)) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).contDiff.comp_contDiffOn (contDiffOn_wedge hα hT)

private theorem contDiffOn_weightedPair {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {p q : Model (n + 1) → (Model (n + 1) →L[ℝ] ℝ)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hp : ContDiffOn ℝ ∞ p Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedPair (T x) (p x) (q x)) Ω := by
  apply contDiffOn_const.mul
  apply contDiffOn_weightedTrace hT
  apply contDiffOn_wedge
  · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hp
  · exact (dCMap (n + 1)).contDiff.comp_contDiffOn hq

private theorem local_continuous_of_tsupport {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → ℝ} (hu : ContinuousOn u Ω)
    (hs : tsupport u ⊆ Ω) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (hu x (hs hx)).continuousAt (hΩ.mem_nhds (hs hx))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

private theorem compact_mul_integrable {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {χ u : Model n → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Integrable (fun x => χ x * u x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact local_continuous_of_tsupport hΩ (hχ.continuousOn.mul hu)
      (tsupport_mul_subset_left.trans hs)
  · exact hc.mul_right


private theorem transfer_integrand {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hdT : ∀ x ∈ Ω, _root_.extDeriv T x = 0)
    {a b : Model (n + 1) → ℝ} (ha : ContDiffOn ℝ ∞ a Ω)
    (hb : ContDiffOn ℝ ∞ b Ω) {x : Model (n + 1)} (hx : x ∈ Ω) :
    topCoeff (by omega) (_root_.extDeriv (fun y => (a y • dC b y) ∧[ℝ] T y) x) =
      a x * weightedTrace (T x) (ddC b x) + weightedCross T a b x / 2 := by
  have haA := ha.contDiffAt (hΩ.mem_nhds hx)
  have hbA := hb.contDiffAt (hΩ.mem_nhds hx)
  have hdA := (contDiffOn_dC hΩ hb).contDiffAt (hΩ.mem_nhds hx)
  have hη : DifferentiableAt ℝ (fun y => a y • dC b y) x :=
    (haA.smul hdA).differentiableAt (by simp)
  rw [closed_wedge_derivative hη
      ((hT.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)) (hdT x hx),
    extDeriv_smul_one (haA.differentiableAt (by simp)) (hdA.differentiableAt (by simp)),
    ← ddC_eq_extDeriv hbA, weightedTrace_add, weightedTrace_smul]
  unfold weightedCross weightedPair dC
  ring

private theorem integral_transfer_of_compact_primitive {n : ℕ}
    {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hdT : ∀ x ∈ Ω, _root_.extDeriv T x = 0)
    {a b : Model (n + 1) → ℝ} (ha : ContDiffOn ℝ ∞ a Ω)
    (hb : ContDiffOn ℝ ∞ b Ω)
    (hc : HasCompactSupport (fun y => (a y • dC b y)∧[ℝ]T y))
    (hs : tsupport (fun y => (a y • dC b y)∧[ℝ]T y) ⊆ Ω)
    (hiA : Integrable (fun x => a x * weightedTrace (T x) (ddC b x)))
    (hiC : Integrable (weightedCross T a b))
    (hout : ∀ x, x ∉ Ω →
      a x * weightedTrace (T x) (ddC b x) = 0 ∧ weightedCross T a b x = 0) :
    (∫ x, a x * weightedTrace (T x) (ddC b x)) =
      -(1 / 2 : ℝ) * ∫ x, weightedCross T a b x := by
  let β := fun y => (a y • dC b y) ∧[ℝ] T y
  have hβ : ContDiffOn ℝ ∞ β Ω :=
    contDiffOn_wedge (ha.smul (contDiffOn_dC hΩ hb)) hT
  have hS := compact_stokes_degree (by omega) hΩ hβ hc hs
  have he (x : Model (n + 1)) : topCoeff (by omega) (_root_.extDeriv β x) =
      a x * weightedTrace (T x) (ddC b x) + weightedCross T a b x / 2 := by
    by_cases hx : x ∈ Ω
    · exact transfer_integrand hΩ hT hdT ha hb hx
    · have hxβ : x ∉ tsupport β := fun h => hx (hs h)
      have hz := (notMem_tsupport_iff_eventuallyEq.mp hxβ).extDeriv_eq
      rw [hz, (hout x hx).1, (hout x hx).2]
      have hz0 : alternatizeUncurryFin (0 : Model (n + 1) →L[ℝ]
          RealForm (n + 1) (1 + 2 * n)) = 0 :=
        (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ).map_zero
      simp [_root_.extDeriv, topCoeff, hz0]
  simp_rw [he] at hS
  rw [integral_add hiA (hiC.div_const 2), integral_div] at hS
  linarith [hS.2]


private theorem tsupport_subset_of_vanish {d : ℕ} {F : Type*} [Zero F]
    {u : Model d → F} {χ : Model d → ℝ}
    (hz : ∀ x, x ∉ tsupport χ → u x = 0) : tsupport u ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  intro x hx
  by_contra hn
  exact hx (hz x hn)

private theorem local_compact_integrable {d : ℕ} {Ω : Set (Model d)} (hΩ : IsOpen Ω)
    {u χ : Model d → ℝ} (hu : ContinuousOn u Ω) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) (hz : ∀ x, x ∉ tsupport χ → u x = 0) : Integrable u := by
  have hsub := tsupport_subset_of_vanish hz
  exact (local_continuous_of_tsupport hΩ hu (hsub.trans hs)).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) hsub)

private theorem ddC_zero_off_support {d : ℕ} {χ : Model d → ℝ} {x : Model d}
    (hx : x ∉ tsupport χ) : ddC χ x = 0 := by
  rw [ddC_congr (notMem_tsupport_iff_eventuallyEq.mp hx)]
  simpa [ddC] using (alternatizeUncurryFinCLM (n := 1) ℝ (Model d) ℝ).map_zero

private theorem dC_zero_off_support {d : ℕ} {χ : Model d → ℝ} {x : Model d}
    (hx : x ∉ tsupport χ) : dC χ x = 0 := by
  rw [dC_congr (notMem_tsupport_iff_eventuallyEq.mp hx)]
  simp [dC]

private theorem trace_zero {n : ℕ} (T : RealForm (n + 1) (2 * n)) :
    weightedTrace T 0 = 0 := by
  simp [weightedTrace, topCoeff, ← wedge_productL_apply]

private theorem cross_zero_left {n : ℕ}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)} {a b : Model (n + 1) → ℝ}
    {x : Model (n + 1)} (hx : x ∉ tsupport a) : weightedCross T a b x = 0 := by
  unfold weightedCross weightedPair
  rw [fderiv_of_notMem_tsupport ℝ hx,
    (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ) (0 : Fin 1)).map_zero]
  simp [weightedTrace, topCoeff, ← wedge_productL_apply]

private theorem cross_zero_right {n : ℕ}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)} {a b : Model (n + 1) → ℝ}
    {x : Model (n + 1)} (hx : x ∉ tsupport b) : weightedCross T a b x = 0 := by
  simp [weightedCross, weightedPair, fderiv_of_notMem_tsupport ℝ hx,
    weightedTrace, topCoeff, ← wedge_productL_apply]

/-- Two-function ddC transfer against an actual smooth closed J-invariant weight.
All integrabilities are consequences of the compact support of the test. -/
theorem local_ddC_transfer {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hdT : ∀ x ∈ Ω, _root_.extDeriv T x = 0)
    (hJ : ∀ x ∈ Ω, (T x).compContinuousLinearMap (complexJ (n + 1)) = T x)
    {φ χ : Model (n + 1) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    Integrable (fun x => χ x * weightedTrace (T x) (ddC φ x)) ∧
    Integrable (weightedCross T χ φ) ∧
    Integrable (fun x => φ x * weightedTrace (T x) (ddC χ x)) ∧
    Integrable (fun x => |weightedTrace (T x) (ddC χ x)|) ∧
    (∫ x, χ x * weightedTrace (T x) (ddC φ x)) =
      -(1 / 2 : ℝ) * ∫ x, weightedCross T χ φ x ∧
    (∫ x, χ x * weightedTrace (T x) (ddC φ x)) =
      ∫ x, φ x * weightedTrace (T x) (ddC χ x) := by
  have hddχ := contDiffOn_ddC hΩ hχ.contDiffOn
  have htr := contDiffOn_weightedTrace hT hddχ
  have htz (x : Model (n + 1)) (hx : x ∉ tsupport χ) :
      weightedTrace (T x) (ddC χ x) = 0 := by rw [ddC_zero_off_support hx, trace_zero]
  have hiL := compact_mul_integrable hΩ hχ.continuous hc hs
    (contDiffOn_weightedTrace hT (contDiffOn_ddC hΩ hφ)).continuousOn
  have hiC : Integrable (weightedCross T χ φ) :=
    local_compact_integrable hΩ
      (contDiffOn_weightedPair hT (local_fderiv_contDiff hΩ hχ.contDiffOn)
        (local_fderiv_contDiff hΩ hφ)).continuousOn hc hs
      (fun _ hx => cross_zero_left hx)
  have hiR : Integrable (fun x => φ x * weightedTrace (T x) (ddC χ x)) :=
    local_compact_integrable hΩ (hφ.continuousOn.mul htr.continuousOn) hc hs
      (fun x hx => by rw [htz x hx, mul_zero])
  have hiT : Integrable (fun x => weightedTrace (T x) (ddC χ x)) :=
    local_compact_integrable hΩ htr.continuousOn hc hs htz
  have hiAbs : Integrable (fun x => |weightedTrace (T x) (ddC χ x)|) := by
    simpa only [Real.norm_eq_abs] using hiT.norm
  have hβL : tsupport (fun y => (χ y • dC φ y)∧[ℝ]T y) ⊆ tsupport χ :=
    tsupport_subset_of_vanish (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx, ← wedge_productL_apply])
  have hβR : tsupport (fun y => (φ y • dC χ y)∧[ℝ]T y) ⊆ tsupport χ :=
    tsupport_subset_of_vanish (fun x hx => by
      simp [dC_zero_off_support hx, ← wedge_productL_apply])
  have hL := integral_transfer_of_compact_primitive hΩ hT hdT hχ.contDiffOn hφ
    (hc.of_isClosed_subset (isClosed_tsupport _) hβL) (hβL.trans hs) hiL hiC
    (fun x hx => by
      have hn : x ∉ tsupport χ := fun h => hx (hs h)
      exact ⟨by rw [image_eq_zero_of_notMem_tsupport hn, zero_mul], cross_zero_left hn⟩)
  have hsym : weightedCross T φ χ = weightedCross T χ φ := by
    funext x
    by_cases hx : x ∈ Ω
    · exact weightedPair_symm (hJ x hx) _ _
    · have hn : x ∉ tsupport χ := fun h => hx (hs h)
      rw [cross_zero_right hn, cross_zero_left hn]
  have hiCs : Integrable (weightedCross T φ χ) := by rw [hsym]; exact hiC
  have hR := integral_transfer_of_compact_primitive hΩ hT hdT hφ hχ.contDiffOn
    (hc.of_isClosed_subset (isClosed_tsupport _) hβR) (hβR.trans hs) hiR hiCs
    (fun x hx => by
      have hn : x ∉ tsupport χ := fun h => hx (hs h)
      exact ⟨by rw [htz x hn, mul_zero], cross_zero_right hn⟩)
  rw [hsym] at hR
  exact ⟨hiL, hiC, hiR, hiAbs, hL, hL.trans hR.symm⟩

/-- The full compact-test transfer and C0 estimate for produced native mixed weights. -/
theorem local_transfer_contract : LocalTransferContract := by
  intro n Ω hΩ α ha hc hJ φ χ hφ hχ hχc hχs
  let T := mixedField α
  have hs := local_ddC_transfer hΩ (contDiffOn_mixedField ha)
    (fun x hx => extDeriv_mixedField_eq_zero hΩ ha hc hx)
    (fun x hx => mixedWedge_comp_complexJ _ (fun i => hJ i x hx)) hφ hχ hχc hχs
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, ?_⟩
  intro A _hA hAφ
  rw [hs.2.2.2.2.2]
  have hiNorm : Integrable (fun x => |φ x * weightedTrace (T x) (ddC χ x)|) := by
    simpa only [Real.norm_eq_abs] using hs.2.2.1.norm
  calc
    |∫ x, φ x * weightedTrace (T x) (ddC χ x)| ≤
        ∫ x, |φ x * weightedTrace (T x) (ddC χ x)| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => φ x * weightedTrace (T x) (ddC χ x))
    _ ≤ ∫ x, A * |weightedTrace (T x) (ddC χ x)| := by
      apply integral_mono hiNorm (hs.2.2.2.1.const_mul A)
      intro x
      change |φ x * weightedTrace (T x) (ddC χ x)| ≤
        A * |weightedTrace (T x) (ddC χ x)|
      by_cases hx : x ∈ tsupport χ
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hAφ x hx) (abs_nonneg _)
      · rw [ddC_zero_off_support hx, trace_zero]
        simp
    _ = A * ∫ x, |weightedTrace (T x) (ddC χ x)| := integral_const_mul _ _


@[simp] private theorem domDomCongr_zero {d m k : ℕ} (e : Fin m ≃ Fin k) :
    domDomCongr e (0 : RealForm d m) = 0 := by
  ext v
  rfl

private def castDegree {d k l : ℕ} (h : k = l) (a : RealForm d k) : RealForm d l :=
  domDomCongr (finCongr h) a

private theorem castDegree_trans {d k l m : ℕ} (h : k = l) (h' : l = m)
    (a : RealForm d k) : castDegree h' (castDegree h a) = castDegree (h.trans h') a := by
  subst l
  subst m
  rfl

private theorem extDeriv_castDegree {d k l : ℕ} (h : k = l)
    (a : Model d → RealForm d k) (x : Model d) :
    _root_.extDeriv (fun y => castDegree h (a y)) x =
      castDegree (congrArg Nat.succ h) (_root_.extDeriv a x) := by
  subst l
  rfl

private theorem castDegree_wedge_right {d m k l : ℕ} (h : k = l)
    (a : RealForm d m) (b : RealForm d k) :
    castDegree (congrArg (fun j => m + j) h) (a ∧[ℝ] b) = a ∧[ℝ] castDegree h b := by
  subst l
  rfl

private theorem deriv_wedge_closed_right {d m k : ℕ}
    {a : Model d → RealForm d m} {b : Model d → RealForm d k} {x : Model d}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : _root_.extDeriv b x = 0) :
    castDegree (Nat.add_assoc m k 1) (_root_.extDeriv (fun y => a y ∧[ℝ] b y) x) =
      castDegree (by omega : m + 1 + k = m + (k + 1)) ((_root_.extDeriv a x) ∧[ℝ] b x) := by
  have hh := _root_.DifferentialForm.extDeriv_wedge_at a b ha hb
  rw [hc] at hh
  simpa only [castDegree, Fin.finAddFlipAssoc, ← wedge_productL_apply,
    _root_.map_zero, _root_.zero_apply, smul_zero, add_zero] using hh

private theorem deriv_wedge_closed_two_left {d k : ℕ}
    {a : Model d → RealForm d 2} {b : Model d → RealForm d k} {x : Model d}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : _root_.extDeriv a x = 0) :
    castDegree (Nat.add_assoc 2 k 1) (_root_.extDeriv (fun y => a y ∧[ℝ] b y) x) =
      a x ∧[ℝ] (_root_.extDeriv b x) := by
  have hh := _root_.DifferentialForm.extDeriv_wedge_at a b ha hb
  rw [hc] at hh
  simpa only [castDegree, ← wedge_productL_apply, _root_.map_zero, _root_.zero_apply,
    domDomCongr_zero, zero_add, neg_one_sq, one_smul] using hh

private theorem primitive_exact_head {d k : ℕ} {Ω : Set (Model d)} (hΩ : IsOpen Ω)
    {α : Fin (k + 1) → Model d → RealForm d 2}
    (ha : ∀ i, ContDiffOn ℝ ∞ (α i) Ω)
    (hc : ∀ i x, x ∈ Ω → _root_.extDeriv (α i) x = 0)
    {u : Model d → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (heq : ∀ x, α 0 x = ddC u x) :
    ∃ β : Model d → RealForm d (2 * k + 1),
      ContDiffOn ℝ ∞ β Ω ∧ HasCompactSupport β ∧ tsupport β ⊆ tsupport u ∧
      ∀ x, x ∈ Ω → castDegree (by omega : 2 * k + 1 + 1 = 2 * (k + 1))
        (_root_.extDeriv β x) = mixedField α x := by
  let T := mixedField (fun i => α i.succ)
  have hT : ContDiffOn ℝ ∞ T Ω := contDiffOn_mixedField (fun i => ha i.succ)
  let β : Model d → RealForm d (2 * k + 1) :=
    fun x => castDegree (by omega : 1 + 2 * k = 2 * k + 1) (dC u x ∧[ℝ] T x)
  have hb : ContDiffOn ℝ ∞ β Ω := contDiffOn_finCongr _
    (contDiffOn_wedge (contDiffOn_dC hΩ hu.contDiffOn) hT)
  have hsub : tsupport β ⊆ tsupport u :=
    tsupport_subset_of_vanish (fun x hx => by
      simp [β, castDegree, dC_zero_off_support hx, ← wedge_productL_apply])
  refine ⟨β, hb, huc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub, ?_⟩
  intro x hx
  have hd := deriv_wedge_closed_right
    (((contDiffOn_dC hΩ hu.contDiffOn).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    ((hT.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    (extDeriv_mixedField_eq_zero hΩ (fun i => ha i.succ) (fun i => hc i.succ) hx)
  have hh := congrArg (castDegree (by omega : 1 + (2 * k + 1) = 2 * (k + 1))) hd
  rw [← ddC_eq_extDeriv hu.contDiffAt] at hh
  change castDegree _ (_root_.extDeriv β x) =
    castDegree _ (α 0 x ∧[ℝ] T x)
  rw [heq x]
  simpa only [β, extDeriv_castDegree, castDegree_trans] using hh


private theorem primitive_exact_factor {d k : ℕ} {Ω : Set (Model d)} (hΩ : IsOpen Ω)
    {α : Fin (k + 1) → Model d → RealForm d 2}
    (ha : ∀ i, ContDiffOn ℝ ∞ (α i) Ω)
    (hc : ∀ i x, x ∈ Ω → _root_.extDeriv (α i) x = 0)
    (i : Fin (k + 1)) {u : Model d → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (heq : ∀ x, α i x = ddC u x) :
    ∃ β : Model d → RealForm d (2 * k + 1),
      ContDiffOn ℝ ∞ β Ω ∧ HasCompactSupport β ∧ tsupport β ⊆ tsupport u ∧
      ∀ x, x ∈ Ω → castDegree (by omega : 2 * k + 1 + 1 = 2 * (k + 1))
        (_root_.extDeriv β x) = mixedField α x := by
  induction k with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact primitive_exact_head hΩ ha hc hu huc heq
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact primitive_exact_head hΩ ha hc hu huc heq
    | succ i =>
      obtain ⟨γ, hγ, hγc, hγs, hγd⟩ :=
        ih (fun j => ha j.succ) (fun j => hc j.succ) i heq
      let β : Model d → RealForm d (2 * (k + 1) + 1) :=
        fun x => castDegree (by omega : 2 + (2 * k + 1) = 2 * (k + 1) + 1)
          (α 0 x ∧[ℝ] γ x)
      have hb : ContDiffOn ℝ ∞ β Ω := contDiffOn_finCongr _ (contDiffOn_wedge (ha 0) hγ)
      have hsub : tsupport β ⊆ tsupport u :=
        tsupport_subset_of_vanish (fun x hx => by
          have hn : x ∉ tsupport γ := fun h => hx (hγs h)
          simp [β, castDegree, image_eq_zero_of_notMem_tsupport hn, ← wedge_productL_apply])
      refine ⟨β, hb, huc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub, ?_⟩
      intro x hx
      have hd := deriv_wedge_closed_two_left
        (((ha 0).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
        ((hγ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)) (hc 0 x hx)
      have hh := congrArg (castDegree (by omega : 2 + (2 * k + 1 + 1) = 2 * (k + 1 + 1))) hd
      change castDegree _ (_root_.extDeriv β x) =
        castDegree _ (α 0 x ∧[ℝ] mixedField (fun j => α j.succ) x)
      rw [← hγd x hx, ← castDegree_wedge_right, castDegree_trans]
      simpa only [β, extDeriv_castDegree, castDegree_trans] using hh


private theorem mixedWedge_zero_of_zero {d k : ℕ} (α : Fin k → RealForm d 2)
    (i : Fin k) (hi : α i = 0) : mixedWedge k α = 0 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [mixedWedge, hi, ← wedge_productL_apply]
    | succ i =>
      have hh := ih (fun j => α j.succ) i hi
      simp [mixedWedge, hh, ← wedge_productL_apply]

/-- An actual exact factor supplies a compact primitive, so its mixed mass is
integrable and has zero total integral even when the background masses are infinite. -/
theorem integral_mixed_exact_factor {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {α : Fin (n + 1) → Model (n + 1) → RealForm (n + 1) 2}
    (ha : ∀ i, ContDiffOn ℝ ∞ (α i) Ω)
    (hc : ∀ i x, x ∈ Ω → _root_.extDeriv (α i) x = 0)
    (i : Fin (n + 1)) {u : Model (n + 1) → ℝ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (hus : tsupport u ⊆ Ω)
    (heq : ∀ x, α i x = ddC u x) :
    Integrable (mixedMass α) ∧ (∫ x, mixedMass α x) = 0 := by
  obtain ⟨β, hβ, hβc, hβs, hβd⟩ := primitive_exact_factor hΩ ha hc i hu huc heq
  have hs := compact_stokes hΩ hβ hβc (hβs.trans hus)
  have he (x : Model (n + 1)) : mixedMass α x =
      topCoeff (by omega) (_root_.extDeriv β x) := by
    by_cases hx : x ∈ Ω
    · rw [mixedMass, ← hβd x hx]
      exact topCoeff_reindex _ _ _
    · have hxu : x ∉ tsupport u := fun h => hx (hus h)
      have hxb : x ∉ tsupport β := fun h => hxu (hβs h)
      have hz : mixedField α x = 0 :=
        mixedWedge_zero_of_zero _ i ((heq x).trans (ddC_zero_off_support hxu))
      have hd : _root_.extDeriv β x = 0 := by
        rw [extDeriv, fderiv_of_notMem_tsupport ℝ hxb]
        exact (alternatizeUncurryFinCLM (n := 2 * n + 1) ℝ (Model (n + 1)) ℝ).map_zero
      simp [mixedMass, hz, hd, topCoeff]
  constructor
  · exact hs.1.congr (Filter.Eventually.of_forall (fun x => (he x).symm))
  · simp_rw [he]
    exact hs.2

private def telescope {d k : ℕ} (α δ : Fin k → RealForm d 2) (i j : Fin k) :
    RealForm d 2 := if j < i then α j else if j = i then δ j else α j + δ j

private theorem mixedWedge_add_telescope {d k : ℕ} (α δ : Fin k → RealForm d 2) :
    mixedWedge k (fun i => α i + δ i) =
      mixedWedge k α + ∑ i, mixedWedge k (telescope α δ i) := by
  induction k with
  | zero => simp [mixedWedge]
  | succ k ih =>
    have h0 : telescope α δ 0 = fun j => Fin.cases (δ 0)
        (fun l => α l.succ + δ l.succ) j := by
      funext j
      cases j using Fin.cases <;> simp [telescope]
    have hi (i : Fin k) : telescope α δ i.succ = fun j =>
        Fin.cases (α 0) (telescope (fun l => α l.succ) (fun l => δ l.succ) i) j := by
      funext j
      cases j using Fin.cases <;> simp [telescope]
    rw [Fin.sum_univ_succ]
    simp_rw [h0, hi, mixedWedge, Fin.cases_zero, Fin.cases_succ]
    rw [ih (fun i => α i.succ) (fun i => δ i.succ)]
    simp only [← wedge_productL_apply, _root_.map_add, _root_.add_apply,
      _root_.map_sum, domDomCongr_add, domDomCongr_sum, Finset.sum_add_distrib]
    abel


/-- Simultaneous compact potential changes have compactly supported, integrable
mixed-mass difference with zero integral. No integrability of either background mass
is needed, and neither positivity nor J-invariance is required here. -/
theorem compact_mixed_mass_variation {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {α : Fin (n + 1) → Model (n + 1) → RealForm (n + 1) 2}
    (ha : ∀ i, ContDiffOn ℝ ∞ (α i) Ω)
    (hc : ∀ i x, x ∈ Ω → _root_.extDeriv (α i) x = 0)
    {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (huc : ∀ i, HasCompactSupport (u i))
    (hus : ∀ i, tsupport (u i) ⊆ Ω) :
    HasCompactSupport (mixedVariation α u) ∧
    tsupport (mixedVariation α u) ⊆ ⋃ i, tsupport (u i) ∧
    Integrable (mixedVariation α u) ∧ (∫ x, mixedVariation α u x) = 0 := by
  classical
  let a (i j : Fin (n + 1)) (x : Model (n + 1)) :=
    telescope (fun l => α l x) (fun l => ddC (u l) x) i j
  have had (j) : ContDiffOn ℝ ∞ (ddC (u j)) Ω := contDiffOn_ddC hΩ (hu j).contDiffOn
  have haa (i j) : ContDiffOn ℝ ∞ (a i j) Ω := by
    by_cases hji : j < i
    · simpa [a, telescope, hji] using ha j
    · by_cases he : j = i
      · simpa [a, telescope, hji, he] using had j
      · simpa [a, telescope, hji, he] using (ha j).add (had j)
  have hca (i j) (x) (hx : x ∈ Ω) : _root_.extDeriv (a i j) x = 0 := by
    by_cases hji : j < i
    · simpa [a, telescope, hji] using hc j x hx
    · by_cases he : j = i
      · simpa [a, telescope, hji, he] using extDeriv_ddC hΩ (hu j).contDiffOn hx
      · simp only [a, telescope, ite_eq_right hji, ite_eq_right he]
        rw [_root_.extDeriv_fun_add
          (((ha j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
          (((had j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)),
          hc j x hx, extDeriv_ddC hΩ (hu j).contDiffOn hx, add_zero]
  have hs (i) : Integrable (mixedMass (a i)) ∧ (∫ x, mixedMass (a i) x) = 0 :=
    integral_mixed_exact_factor hΩ (haa i) (hca i) i (hu i) (huc i) (hus i)
      (fun x => by simp [a, telescope])
  have he (x) : mixedVariation α u x = ∑ i, mixedMass (a i) x := by
    have hh := mixedWedge_add_telescope (fun i => α i x) (fun i => ddC (u i) x)
    unfold mixedVariation mixedMass mixedField perturbed
    rw [hh]
    simp [topCoeff, a]
  have hsub : tsupport (mixedVariation α u) ⊆ ⋃ i, tsupport (u i) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite (fun i => isClosed_tsupport (u i)))
    intro x hx
    by_contra hn
    have hnu (i) : x ∉ tsupport (u i) := fun h => hn (mem_iUnion.mpr ⟨i, h⟩)
    have heq : (fun i => perturbed α u i x) = fun i => α i x := by
      funext i
      simp [perturbed, ddC_zero_off_support (hnu i)]
    exact hx (by simp [mixedVariation, mixedMass, mixedField, heq])
  refine ⟨(isCompact_iUnion huc).of_isClosed_subset (isClosed_tsupport _) hsub, hsub, ?_, ?_⟩
  · change Integrable (fun x => mixedVariation α u x)
    simp_rw [he]
    exact integrable_finsetSum _ (fun i _ => (hs i).1)
  · simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => (hs i).1)]
    simp_rw [fun i => (hs i).2]
    simp

/-- The complete compact-variation contract with its original quantifiers. -/
theorem compact_variation_contract : CompactVariationContract := by
  intro n Ω hΩ α ha hc u hu huc hus
  exact compact_mixed_mass_variation hΩ ha hc hu huc hus

/-- The complete three-part native family. -/
theorem full_contract : FullContract :=
  ⟨mixed_field_contract, local_transfer_contract, compact_variation_contract⟩

end DifferentialGeometry.ComplexDifferential.MixedMass
