/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.KahlerEnergyNormalization
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Semipositive ambient Hermitian fields and divisor-avoiding physical energy cutoffs.
The regular locus retains the original open-subtype topology and Borel structure.
-/
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap Manifold Bundle Filter
open scoped ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
namespace DifferentialGeometry.ComplexDifferential.Semipositive

/-- An actual real bilinear field on the original complex model. -/
abbrev Field (n : ℕ) :=
  Model (n + 1) → Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ

/-- The actual alternating fundamental form of a possibly degenerate field. -/
def fieldForm {n : ℕ} (B : Field n) (x : Model (n + 1)) : RealForm (n + 1) 2 :=
  (1 / 2 : ℝ) • alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.comp ((B x).comp (complexJ (n + 1))))

/-- The literal native wedge weight, also at rank-drop points. -/
def fieldWeight {n : ℕ} (B : Field n) (x : Model (n + 1)) :
    RealForm (n + 1) (2 * n) :=
  Kahler.wedgePower (fieldForm B x) n

/-- Smooth semipositive Hermitian geometry; no energy assertion is part of this input. -/
def SemipositiveGeometry {n : ℕ} (Ω : TopologicalSpace.Opens (Model (n + 1)))
    (B : Field n) : Prop :=
  ContDiffOn ℝ ∞ B Ω ∧
  (∀ x ∈ (Ω : Set (Model (n + 1))), ∀ v w, B x v w = B x w v) ∧
  (∀ x ∈ (Ω : Set (Model (n + 1))), ∀ v, 0 ≤ B x v v) ∧
  (∀ x ∈ (Ω : Set (Model (n + 1))), ∀ v w,
    B x (complexJ (n + 1) v) (complexJ (n + 1) w) = B x v w)

/-- The open nonvanishing locus in the original ambient topology. -/
def regularDomain {n : ℕ} (Ω : TopologicalSpace.Opens (Model (n + 1)))
    (f : Model (n + 1) → ℂ) (hf : ContDiffOn ℂ ∞ f Ω) :
    TopologicalSpace.Opens (Model (n + 1)) :=
  ⟨Ω ∩ {x | f x ≠ 0}, hf.continuousOn.isOpen_inter_preimage
    Ω.isOpen isClosed_singleton.isOpen_compl⟩

private def tangentField {n : ℕ} (B : Field n) (x : Model (n + 1)) :
    TangentSpace 𝓘(ℝ, Model (n + 1)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Model (n + 1)) x →L[ℝ] ℝ := by
  exact B x

/-- A smooth positive bilinear field produces the native local Riemannian metric. -/
def metricOfField {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (B : Field n) (hB : ContDiffOn ℝ ∞ B Ω)
    (hs : ∀ x ∈ (Ω : Set (Model (n + 1))), ∀ v w, B x v w = B x w v)
    (hp : ∀ x ∈ (Ω : Set (Model (n + 1))), ∀ v : Model (n + 1),
      v ≠ 0 → 0 < B x v v) : LocalMetric n Ω where
  inner := tangentField B
  symm x hx v w := hs x hx v w
  pos x hx v hv := hp x hx v hv
  contMDiffOn := by
    intro x hx
    rw [contMDiffWithinAt_section]
    have heq : (fun y : Model (n + 1) =>
        ((trivializationAt (Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ)
          (fun y => TangentSpace 𝓘(ℝ, Model (n + 1)) y →L[ℝ]
            TangentSpace 𝓘(ℝ, Model (n + 1)) y →L[ℝ] ℝ) x)
          ⟨y, tangentField B y⟩).2) = B := by
      funext y
      ext v w
      rw [BilinearForm.trivializationAt_apply]
      · simp only [TangentBundle.symmL_model_space]
        rfl
      · exact Set.mem_univ y
    rw [heq]
    exact (hB x hx).contMDiffWithinAt

/-- The constructor preserves the actual ambient bilinear field at every point. -/
@[simp] theorem metricOfField_inner {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} (B : Field n)
    (hB : ContDiffOn ℝ ∞ B Ω)
    (hs : ∀ x ∈ (Ω : Set (Model (n + 1))), ∀ v w, B x v w = B x w v)
    (hp : ∀ x ∈ (Ω : Set (Model (n + 1))), ∀ v : Model (n + 1),
      v ≠ 0 → 0 < B x v v) (x v w : Model (n + 1)) :
    (metricOfField B hB hs hp).inner x v w = B x v w := rfl

/-- Smoothness of the actual ambient fundamental form does not require positivity. -/
theorem contDiffOn_fieldForm {n : ℕ} {Ω : Set (Model (n + 1))}
    {B : Field n} (hB : ContDiffOn ℝ ∞ B Ω) : ContDiffOn ℝ ∞ (fieldForm B) Ω := by
  apply ContDiffOn.const_smul
  exact (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ).contDiff.comp_contDiffOn
    (contDiffOn_const.clm_comp (hB.clm_comp contDiffOn_const))

/-- The wedge weight remains smooth across the rank-drop locus. -/
theorem contDiffOn_fieldWeight {n : ℕ} {Ω : Set (Model (n + 1))}
    {B : Field n} (hB : ContDiffOn ℝ ∞ B Ω) : ContDiffOn ℝ ∞ (fieldWeight B) Ω :=
  contDiffOn_wedgePower (contDiffOn_fieldForm hB) n

/-- Closedness of the ambient two-form gives closedness of its literal wedge power. -/
theorem extDeriv_fieldWeight_eq_zero {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {B : Field n} (hB : ContDiffOn ℝ ∞ B Ω)
    (hc : ∀ x ∈ Ω, _root_.extDeriv (fieldForm B) x = 0)
    {x : Model (n + 1)} (hx : x ∈ Ω) : _root_.extDeriv (fieldWeight B) x = 0 :=
  extDeriv_wedgePower_eq_zero hΩ (contDiffOn_fieldForm hB) hc n hx

/-- Restriction to the nonvanishing locus gives an actual native Hermitian metric. -/
theorem exists_regularMetric {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {B : Field n} (hB : SemipositiveGeometry Ω B)
    (f : Model (n + 1) → ℂ) (hf : ContDiffOn ℂ ∞ f Ω)
    (hp : ∀ x ∈ (regularDomain Ω f hf : Set (Model (n + 1))),
      ∀ v : Model (n + 1), v ≠ 0 → 0 < B x v v) :
    ∃ g : LocalMetric n (regularDomain Ω f hf),
      (∀ x v w : Model (n + 1), g.inner x v w = B x v w) ∧
      Hermitian g ∧ (∀ x, Kahler.weight g x = fieldWeight B x) := by
  let g := metricOfField (Ω := regularDomain Ω f hf) B (hB.1.mono inter_subset_left)
    (fun x hx => hB.2.1 x hx.1) hp
  refine ⟨g, fun _ _ _ => rfl, ?_, fun _ => rfl⟩
  intro x hx v w
  exact hB.2.2.2 x hx.1 v w

private theorem continuous_finCongr {X : Type*} [TopologicalSpace X]
    {d m k : ℕ} (h : m = k) {a : X → RealForm d m} (ha : Continuous a) :
    Continuous (fun x => domDomCongr (finCongr h) (a x)) := by
  subst k
  simpa using ha

private theorem continuous_wedgePower {d : ℕ} (k : ℕ) :
    Continuous (fun a : RealForm d 2 => Kahler.wedgePower a k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    apply continuous_finCongr
    exact ((isBoundedBilinearMap_wedgeProduct
      (ContinuousLinearMap.mul ℝ ℝ)).contDiff (n := ∞)).continuous
      |>.comp (continuous_id.prodMk ih)

private theorem continuous_form {n : ℕ} : Continuous
    (fun B : Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ =>
      fieldForm (fun _ => B) (0 : Model (n + 1))) := by
  have h : Continuous (fun B : Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ =>
      (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ)
        ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
          (0 : Fin 1)).toContinuousLinearMap.comp (B.comp (complexJ (n + 1))))) :=
    (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ).continuous.comp
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  exact h.const_smul (1 / 2 : ℝ)

private theorem continuous_trace {n : ℕ} (α : RealForm (n + 1) 2) :
    Continuous (fun T : RealForm (n + 1) (2 * n) => weightedTrace T α) := by
  have hw : Continuous (fun T : RealForm (n + 1) (2 * n) => α ∧[ℝ] T) := by
    have hfun : (fun T : RealForm (n + 1) (2 * n) => α ∧[ℝ] T) =
        (wedgeProductL (ContinuousLinearMap.mul ℝ ℝ) α) := by
      funext T
      exact (wedge_productL_apply (ContinuousLinearMap.mul ℝ ℝ) α T).symm
    rw [hfun]
    exact (wedgeProductL (ContinuousLinearMap.mul ℝ ℝ) α).continuous
  exact (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).continuous.comp hw

private theorem positiveWeight_limit {n : ℕ} {T : ℕ → RealForm (n + 1) (2 * n)}
    {T₀ : RealForm (n + 1) (2 * n)} (hT : Tendsto T atTop (𝓝 T₀))
    (hp : ∀ k, PositiveWeight (T k)) : PositiveWeight T₀ := by
  refine ⟨?_, ?_⟩
  · exact (isClosed_eq (compContinuousLinearMapCLM (complexJ (n + 1))).continuous
      continuous_id).mem_of_tendsto hT (Eventually.of_forall (fun k => (hp k).1))
  · intro α hα hpos
    exact ge_of_tendsto ((continuous_trace α).tendsto T₀ |>.comp hT)
      (Eventually.of_forall (fun k => (hp k).2 α hα hpos))

private theorem euclidean_hermitian {d : ℕ} (v w : Model d) :
    inner ℝ (complexJ d v) (complexJ d w) = inner ℝ v w := by
  simp [PiLp.inner_apply, Complex.inner, complexJ_apply, Complex.mul_re, Complex.mul_im]

private def regularized {n : ℕ} (B : Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ)
    (δ : ℝ) : Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ :=
  B + δ • (show Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ from innerSL ℝ)

private theorem regularized_apply {n : ℕ}
    (B : Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ) (δ : ℝ)
    (v w : Model (n + 1)) : regularized B δ v w = B v w + δ * inner ℝ v w := rfl

/-- Semipositive Hermitian linear algebra produces the actual positive wedge weight. -/
theorem positiveWeight_field {n : ℕ} {B : Field n} {x : Model (n + 1)}
    (hs : ∀ v w, B x v w = B x w v) (hp : ∀ v, 0 ≤ B x v v)
    (hJ : ∀ v w, B x (complexJ (n + 1) v) (complexJ (n + 1) w) = B x v w) :
    PositiveWeight (fieldWeight B x) := by
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hd (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hsym (k : ℕ) (v w : Model (n + 1)) :
      regularized (B x) (δ k) v w = regularized (B x) (δ k) w v := by
    rw [regularized_apply, regularized_apply, hs v w, real_inner_comm v w]
  have hpos (k : ℕ) (v : Model (n + 1)) (hv : v ≠ 0) :
      0 < regularized (B x) (δ k) v v := by
    rw [regularized_apply]
    exact add_pos_of_nonneg_of_pos (hp v) (mul_pos (hd k) (real_inner_self_pos.mpr hv))
  let g (k : ℕ) : LocalMetric n ⊤ := metricOfField (Ω := ⊤)
    (fun _ => regularized (B x) (δ k)) contDiffOn_const
    (fun _ _ => hsym k) (fun _ _ => hpos k)
  have hg (k : ℕ) : Hermitian (g k) := by
    intro y _ v w
    change regularized (B x) (δ k) (complexJ (n + 1) v) (complexJ (n + 1) w) =
      regularized (B x) (δ k) v w
    rw [regularized_apply, regularized_apply, hJ, euclidean_hermitian]
  have hlim : Tendsto (fun k => regularized (B x) (δ k)) atTop (𝓝 (B x)) := by
    have hdlim : Tendsto δ atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hconst : Tendsto (fun _ : ℕ =>
        (show Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ from innerSL ℝ)) atTop
        (𝓝 (show Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ from innerSL ℝ)) :=
      tendsto_const_nhds
    simpa [regularized] using
      (tendsto_const_nhds (x := B x) (f := atTop)).add (hdlim.smul hconst)
  have hforms : Tendsto (fun k => Kahler.weight (g k) x) atTop (𝓝 (fieldWeight B x)) := by
    exact ((continuous_wedgePower n).tendsto (fieldForm B x)).comp
      ((continuous_form.tendsto (B x)).comp hlim)
  exact positiveWeight_limit hforms (fun k => Kahler.positiveWeight (hg k) (mem_univ x))

/-- Transfer a weighted ambient integrand to the original physical measure on an open locus. -/
theorem physical_integral_of_weighted {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U} (hg : Hermitian g)
    (F : Model (n + 1) → ℝ) (H : U → ℝ) (c : ℝ) (hc : c ≠ 0)
    (he : ∀ x : U, F x = c * density g x * H x)
    (hF : Integrable F (volume.restrict (U : Set (Model (n + 1))))) :
    Integrable H (physicalMeasure g) ∧
    (∫ x : U, H x ∂physicalMeasure g) = (1 / c) * ∫ x in (U : Set (Model (n + 1))), F x := by
  classical
  let H' : Model (n + 1) → ℝ := (Subtype.val : U → Model (n + 1)).extend H 0
  have hH' (x : U) : H' x = H x := Subtype.val_injective.extend_apply H 0 x
  have hv : MeasurableEmbedding (Subtype.val : U → Model (n + 1)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hd : AEMeasurable (fun x => ENNReal.ofReal (density g x))
      (volume.restrict (U : Set (Model (n + 1)))) :=
    (continuousOn_density hg).aemeasurable U.isOpen.measurableSet |>.ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume.restrict (U : Set (Model (n + 1))),
      ENNReal.ofReal (density g x) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have heq : (fun x => (ENNReal.ofReal (density g x)).toReal • H' x)
      =ᵐ[volume.restrict (U : Set (Model (n + 1)))] (fun x => (1 / c) * F x) := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    let y : U := ⟨x, hx⟩
    have hh := hH' y
    have hfe := he y
    change H' x = H y at hh
    change F x = c * density g x * H y at hfe
    rw [ENNReal.toReal_ofReal (density_pos g hx).le, smul_eq_mul, hh, hfe]
    field_simp
  have hi : Integrable H' (Measure.map (Subtype.val : U → Model (n + 1))
      (physicalMeasure g)) := by
    rw [physicalMeasure_map hg]
    apply (integrable_withDensity_iff_integrable_smul₀' hd hfin).mpr
    exact (hF.const_mul (1 / c)).congr heq.symm
  have hiH : Integrable H (physicalMeasure g) := by
    have h := hv.integrable_map_iff.mp hi
    have hh : H' ∘ (Subtype.val : U → Model (n + 1)) = H := funext hH'
    rwa [hh] at h
  refine ⟨hiH, ?_⟩
  have ht : (∫ x : U, H x ∂physicalMeasure g) =
      ∫ x, H' x ∂Measure.map (Subtype.val : U → Model (n + 1)) (physicalMeasure g) :=
    (integral_congr_ae (Eventually.of_forall hH')).symm.trans (hv.integral_map H').symm
  rw [ht, physicalMeasure_map hg, integral_withDensity_eq_integral_toReal_smul₀ hd hfin]
  exact (integral_congr_ae heq).trans (integral_const_mul _ _)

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

private theorem continuous_physicalEnergy {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u : Model (n + 1) → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    Continuous (fun x : U => physicalEnergy g u x) := by
  have hd := local_fderiv_contDiff U.isOpen hu
  have hE : ContinuousOn (weightedEnergy (Kahler.weight g) u) U :=
    (contDiffOn_weightedPair (contDiffOn_weight g) hd hd).continuousOn
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hquot : ContinuousOn
      (fun x => weightedEnergy (Kahler.weight g) u x / ((n.factorial : ℝ) * density g x)) U :=
    hE.div (continuousOn_const.mul (continuousOn_density hg))
      (fun x hx => mul_ne_zero hn (density_pos g hx).ne')
  have hcomp := (continuousOn_iff_continuous_domRestrict.mp hquot)
  apply hcomp.congr
  intro x
  change weightedEnergy (Kahler.weight g) u x / ((n.factorial : ℝ) * density g x) = _
  rw [weightedEnergy_eq_physicalEnergy hg x
    ((hu.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)),
    mul_div_cancel_left₀ _ (mul_ne_zero hn (density_pos g x.property).ne')]

/-- The three ambient masses yield the original logarithm's physical energy on the regular locus. -/
theorem regular_logarithmic_energy {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : SemipositiveGeometry Ω B)
    (hclosed : ∀ x ∈ (Ω : Set (Model (n + 1))), _root_.extDeriv (fieldForm B) x = 0)
    {f : Model (n + 1) → ℂ} {ψ χ : Model (n + 1) → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (g : LocalMetric n (regularDomain Ω f hf)) (hg : Hermitian g)
    (hw : ∀ x, Kahler.weight g x = fieldWeight B x)
    {ε₀ C₁ C₂ C₃ : ℝ} (hε₀ : 0 < ε₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hm : ∀ ε ∈ Ioc 0 ε₀,
      (∫ x, ClosedForm.positiveMass (fieldWeight B) χ f ψ ε x) ≤ C₁ ∧
      (∫ x, ClosedForm.curvatureMass (fieldWeight B) χ f ψ ε x) ≤ C₂ ∧
      (∫ x, ClosedForm.cutoffMass (fieldWeight B) χ f ψ ε x) ≤ C₃) :
    MemLp (fun x : regularDomain Ω f hf =>
      χ x * Real.sqrt (physicalEnergy g (logLimit f ψ) x)) 2 (physicalMeasure g) ∧
    Integrable (fun x : regularDomain Ω f hf =>
      χ x ^ 2 * physicalEnergy g (logLimit f ψ) x) (physicalMeasure g) ∧
    (∫ x : regularDomain Ω f hf, χ x ^ 2 * physicalEnergy g (logLimit f ψ) x
      ∂physicalMeasure g) ≤ 4 / (n.factorial : ℝ) * (C₁ + C₂ + C₃) := by
  have hweighted := ClosedForm.uniform_energy Ω.isOpen (contDiffOn_fieldWeight hB.1)
    (fun x hx => extDeriv_fieldWeight_eq_zero Ω.isOpen hB.1 hclosed hx)
    (fun x hx => positiveWeight_field (hB.2.1 x hx) (hB.2.2.1 x hx) (hB.2.2.2 x hx))
    hf hψ hχ hc hs hε₀ hC₁ hC₂ hC₃ hm
  let U := regularDomain Ω f hf
  have hℓ : ContDiffOn ℝ ∞ (logLimit f ψ) U :=
    (((contDiffOn_weightedNorm hf hψ).mono inter_subset_left).log
      (fun x hx => mt (weightedNorm_eq_zero f ψ x).mp hx.2)).neg
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have ht := physical_integral_of_weighted hg
    (fun x => χ x ^ 2 * weightedEnergy (fieldWeight B) (logLimit f ψ) x)
    (fun x : U => χ x ^ 2 * physicalEnergy g (logLimit f ψ) x) (n.factorial : ℝ) hn
    (fun x => by
      rw [← show Kahler.weight g = fieldWeight B from funext hw,
        weightedEnergy_eq_physicalEnergy hg x
          ((hℓ.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp))]
      ring) hweighted.2.2.1
  have hcont : Continuous (fun x : U => χ x * Real.sqrt (physicalEnergy g (logLimit f ψ) x)) :=
    (hχ.continuous.comp continuous_subtype_val).mul (continuous_physicalEnergy hg hℓ).sqrt
  have hmem : MemLp (fun x : U => χ x * Real.sqrt (physicalEnergy g (logLimit f ψ) x)) 2
      (physicalMeasure g) := by
    apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    apply ht.1.congr
    filter_upwards [] with x
    simp only [Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (physicalEnergy_nonneg g (logLimit f ψ) x)]
  refine ⟨hmem, ht.1, ht.2.trans_le ?_⟩
  calc
    (1 / (n.factorial : ℝ)) * ∫ x in (U : Set (Model (n + 1))),
        χ x ^ 2 * weightedEnergy (fieldWeight B) (logLimit f ψ) x
      ≤ (1 / (n.factorial : ℝ)) * (4 * (C₁ + C₂ + C₃)) :=
        mul_le_mul_of_nonneg_left hweighted.2.2.2 (by positivity)
    _ = _ := by ring

/-- The smooth logarithmic profile is extended by zero on the holomorphic divisor. -/
def divisorProfile {d : ℕ} (f : Model d → ℂ) (ψ : Model d → ℝ) (R : ℝ)
    (x : Model d) : ℝ := by
  classical
  exact if f x = 0 then 0 else Analysis.CutoffProfile.value (logLimit f ψ x / R)

/-- The actual ambient cutoff is a product, with no extension of a completed representative. -/
def divisorCut {d : ℕ} (f : Model d → ℂ) (ψ χ : Model d → ℝ) (k : ℕ) : Model d → ℝ :=
  fun x => χ x * divisorProfile f ψ ((k : ℝ) + 1) x

/-- The divisor profile takes values between zero and one at every ambient point. -/
theorem divisorProfile_mem_Icc {d : ℕ} (f : Model d → ℂ) (ψ : Model d → ℝ)
    (R : ℝ) (x : Model d) : divisorProfile f ψ R x ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hx : f x = 0
  · simp [divisorProfile, hx]
  · simpa [divisorProfile, hx] using Analysis.CutoffProfile.mem_Icc (logLimit f ψ x / R)

private theorem divisorProfile_eq_zero_of_small {d : ℕ} (f : Model d → ℂ)
    (ψ : Model d → ℝ) {R : ℝ} (hR : 0 < R) (x : Model d)
    (hr : weightedNorm f ψ x < Real.exp (-2 * R)) : divisorProfile f ψ R x = 0 := by
  classical
  by_cases hx : f x = 0
  · simp [divisorProfile, hx]
  · rw [divisorProfile, ite_eq_right hx]
    apply Analysis.CutoffProfile.zero_of_two_le
    have hrpos : 0 < weightedNorm f ψ x :=
      lt_of_le_of_ne (weightedNorm_nonneg f ψ x)
        (Ne.symm (mt (weightedNorm_eq_zero f ψ x).mp hx))
    have hlog := (Real.log_lt_iff_lt_exp hrpos).mpr hr
    apply (le_div_iff₀ hR).mpr
    dsimp only [logLimit]
    linarith

private theorem divisorProfile_eventually_zero {d : ℕ} {Ω : Set (Model d)}
    (hΩ : IsOpen Ω) {f : Model d → ℂ} {ψ : Model d → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {R : ℝ} (hR : 0 < R) {x : Model d} (hx : x ∈ Ω) (hz : f x = 0) :
    divisorProfile f ψ R =ᶠ[𝓝 x] 0 := by
  have hr := ((contDiffOn_weightedNorm hf hψ).contDiffAt
    (hΩ.mem_nhds hx)).continuousAt
  have he : weightedNorm f ψ x < Real.exp (-2 * R) := by
    rw [(weightedNorm_eq_zero f ψ x).mpr hz]
    exact Real.exp_pos _
  filter_upwards [hr.eventually (gt_mem_nhds he)] with y hy
  exact divisorProfile_eq_zero_of_small f ψ hR y hy

/-- Zero extension is genuinely smooth near the divisor because the profile vanishes there. -/
theorem contDiffOn_divisorProfile {d : ℕ} {Ω : Set (Model d)} (hΩ : IsOpen Ω)
    {f : Model d → ℂ} {ψ : Model d → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (divisorProfile f ψ R) Ω := by
  classical
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hz : f x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      (divisorProfile_eventually_zero hΩ hf hψ hR hx hz)
  · have hne := ((hf.contDiffAt (hΩ.mem_nhds hx)).continuousAt).eventually_ne hz
    have hℓ : ContDiffAt ℝ ∞ (logLimit f ψ) x :=
      (((contDiffOn_weightedNorm hf hψ).contDiffAt (hΩ.mem_nhds hx)).log
        (mt (weightedNorm_eq_zero f ψ x).mp hz)).neg
    apply (Analysis.CutoffProfile.contDiff.contDiffAt.comp x (hℓ.div_const R)).congr_of_eventuallyEq
    filter_upwards [hne] with y hy
    simp only [divisorProfile, ite_eq_right hy, Function.comp_apply]

/-- The cutoff is smooth globally, including the ambient complement and divisor. -/
theorem contDiff_divisorCut {d : ℕ} {Ω : Set (Model d)} (hΩ : IsOpen Ω)
    {f : Model d → ℂ} {ψ χ : Model d → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ω) (k : ℕ) : ContDiff ℝ ∞ (divisorCut f ψ χ k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul ((contDiffOn_divisorProfile hΩ hf hψ
      (by positivity : 0 < (k : ℝ) + 1)).contDiffAt (hΩ.mem_nhds (hs hx)))
  · apply (show ContDiffAt ℝ ∞ (fun _ : Model d => (0 : ℝ)) x from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [divisorCut, hy, Pi.zero_apply, zero_mul]

/-- Every returned cutoff has compact support avoiding the divisor, even if χ meets it. -/
theorem divisorCut_support {d : ℕ} {Ω : Set (Model d)} (hΩ : IsOpen Ω)
    {f : Model d → ℂ} {ψ χ : Model d → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) (k : ℕ) :
    HasCompactSupport (divisorCut f ψ χ k) ∧
    tsupport (divisorCut f ψ χ k) ⊆ tsupport χ ∩ (Ω ∩ {x | f x ≠ 0}) := by
  have hsub : tsupport (divisorCut f ψ χ k) ⊆ tsupport χ := tsupport_mul_subset_left
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  intro x hx
  refine ⟨hsub hx, hs (hsub hx), ?_⟩
  intro hz
  have he : divisorCut f ψ χ k =ᶠ[𝓝 x] 0 := by
    filter_upwards [divisorProfile_eventually_zero hΩ hf hψ
      (by positivity : 0 < (k : ℝ) + 1) (hs (hsub hx)) hz] with y hy
    simp only [divisorCut, hy, Pi.zero_apply, mul_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

/-- The returned cutoff is bounded by the original nonnegative compact function. -/
theorem divisorCut_bounds {d : ℕ} (f : Model d → ℂ) (ψ χ : Model d → ℝ)
    (hχ : ∀ x, 0 ≤ χ x) (k : ℕ) (x : Model d) :
    0 ≤ divisorCut f ψ χ k x ∧ divisorCut f ψ χ k x ≤ χ x := by
  have h := divisorProfile_mem_Icc f ψ ((k : ℝ) + 1) x
  exact ⟨mul_nonneg (hχ x) h.1, mul_le_of_le_one_right (hχ x) h.2⟩

/-- At every regular point the full cutoff sequence is eventually exactly equal to χ. -/
theorem divisorCut_eventually_eq {d : ℕ} (f : Model d → ℂ) (ψ χ : Model d → ℝ)
    {x : Model d} (hx : f x ≠ 0) : ∀ᶠ k in atTop, divisorCut f ψ χ k x = χ x := by
  obtain ⟨K, hK⟩ := exists_nat_gt (logLimit f ψ x)
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
  have he : logLimit f ψ x / ((k : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  simp only [divisorCut, divisorProfile, ite_eq_right hx,
    Analysis.CutoffProfile.one_of_le_one he, mul_one]

private theorem local_continuous_of_tsupport {d : ℕ} {Ω : Set (Model d)}
    (hΩ : IsOpen Ω) {u : Model d → ℝ} (hu : ContinuousOn u Ω)
    (hs : tsupport u ⊆ Ω) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (hu x (hs hx)).continuousAt (hΩ.mem_nhds (hs hx))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

private theorem weightedEnergy_tsupport_subset {n : ℕ}
    (T : Model (n + 1) → RealForm (n + 1) (2 * n)) (u : Model (n + 1) → ℝ) :
    tsupport (weightedEnergy T u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hd := fderiv_of_notMem_tsupport ℝ hn
  exact hx (by simp [weightedEnergy, hd])

private theorem compact_weighted_energy_integrable {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) {u : Model (n + 1) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    Integrable (weightedEnergy T u) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ u) Ω :=
    (hu.fderiv_right (m := ∞) (by simp)).contDiffOn
  have hcont : ContinuousOn (weightedEnergy T u) Ω :=
    (contDiffOn_weightedPair hT hd hd).continuousOn
  have hsub := weightedEnergy_tsupport_subset T u
  exact (local_continuous_of_tsupport hΩ hcont (hsub.trans hs)).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) hsub)

/-- Ambient compact support suffices for finite physical energy, without compactness in U. -/
theorem compact_regular_energy {n : ℕ}
    {Ω U : TopologicalSpace.Opens (Model (n + 1))}
    {B : Field n} (hB : ContDiffOn ℝ ∞ B Ω) {g : LocalMetric n U} (hg : Hermitian g)
    (hw : ∀ x, Kahler.weight g x = fieldWeight B x)
    {u : Model (n + 1) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    Integrable (fun x : U => physicalEnergy g u x) (physicalMeasure g) := by
  have hF := compact_weighted_energy_integrable Ω.isOpen (contDiffOn_fieldWeight hB) hu hc hs
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact (physical_integral_of_weighted hg (weightedEnergy (fieldWeight B) u)
    (fun x : U => physicalEnergy g u x) (n.factorial : ℝ) hn
    (fun x => by
      rw [← show Kahler.weight g = fieldWeight B from funext hw]
      exact weightedEnergy_eq_physicalEnergy hg x
        (hu.contDiffAt.differentiableAt (by simp)))
    (hF.mono_measure Measure.restrict_le_self)).1

private theorem continuousOn_ambient_density {n : ℕ}
    {Ω U : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : ContDiffOn ℝ ∞ B Ω) {g : LocalMetric n U}
    (hi : ∀ x v w : Model (n + 1), g.inner x v w = B x v w) :
    ContinuousOn (density g) Ω := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hm : Continuous (fun x : Ω => fun i j : Fin (2 * (n + 1)) =>
      B x (realFrame n _ rfl i) (realFrame n _ rfl j)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact ((continuousOn_iff_continuous_domRestrict.mp hB.continuousOn).clm_apply
      continuous_const).clm_apply continuous_const
  apply hm.matrix_det.sqrt.congr
  intro x
  unfold density
  congr 2
  funext i j
  exact (hi x _ _).symm

/-- Compact ambient functions have finite physical L² mass on the regular locus. -/
theorem compact_regular_sq_integrable {n : ℕ}
    {Ω U : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : ContDiffOn ℝ ∞ B Ω) {g : LocalMetric n U} (hg : Hermitian g)
    (hi : ∀ x v w : Model (n + 1), g.inner x v w = B x v w)
    {u : Model (n + 1) → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    Integrable (fun x : U => (u x) ^ 2) (physicalMeasure g) := by
  have hsub : tsupport (fun x => u x ^ 2 * density g x) ⊆ tsupport u :=
    tsupport_mul_subset_left.trans (tsupport_comp_subset (g := fun r : ℝ => r ^ 2) (by simp) u)
  have hF : Integrable (fun x => u x ^ 2 * density g x) :=
    (local_continuous_of_tsupport Ω.isOpen
      ((hu.continuousOn.pow 2).mul (continuousOn_ambient_density hB hi))
      (hsub.trans hs)).integrable_of_hasCompactSupport
        (hc.of_isClosed_subset (isClosed_tsupport _) hsub)
  exact (physical_integral_of_weighted hg (fun x => u x ^ 2 * density g x)
    (fun x : U => u x ^ 2) 1 one_ne_zero (fun x => by ring)
    (hF.mono_measure Measure.restrict_le_self)).1

/-- The actual cutoff values converge in physical L² on the original regular locus. -/
theorem divisorCut_tendsto_L2 {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : ContDiffOn ℝ ∞ B Ω) {f : Model (n + 1) → ℂ}
    {ψ χ : Model (n + 1) → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hχ0 : ∀ x, 0 ≤ χ x)
    {g : LocalMetric n (regularDomain Ω f hf)} (hg : Hermitian g)
    (hi : ∀ x v w : Model (n + 1), g.inner x v w = B x v w) :
    Tendsto (fun k => ∫ x : regularDomain Ω f hf, (divisorCut f ψ χ k x - χ x) ^ 2
      ∂physicalMeasure g) atTop (𝓝 0) := by
  let U := regularDomain Ω f hf
  have hbound := compact_regular_sq_integrable hB hg hi hχ.continuous hc hs
  have hm (k : ℕ) : AEStronglyMeasurable
      (fun x : U => (divisorCut f ψ χ k x - χ x) ^ 2) (physicalMeasure g) :=
    (((contDiff_divisorCut Ω.isOpen hf hψ hχ hs k).continuous.sub hχ.continuous).pow 2
      |>.comp continuous_subtype_val).aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ x : U ∂physicalMeasure g,
      ‖(divisorCut f ψ χ k x - χ x) ^ 2‖ ≤ (χ x) ^ 2 := by
    filter_upwards [] with x
    have h := divisorCut_bounds f ψ χ hχ0 k x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have hl : ∀ᵐ x : U ∂physicalMeasure g,
      Tendsto (fun k => (divisorCut f ψ χ k x - χ x) ^ 2) atTop (𝓝 0) := by
    filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [divisorCut_eventually_eq f ψ χ x.property.2] with k hk
    simp [hk]
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun x : U => (χ x) ^ 2) hm hbound hb hl

private theorem divisorCut_eventually_germ {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {f : Model (n + 1) → ℂ}
    {ψ χ : Model (n + 1) → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (x : regularDomain Ω f hf) :
    ∀ᶠ k in atTop, divisorCut f ψ χ k =ᶠ[𝓝 (x : Model (n + 1))] χ := by
  have hℓ : ContDiffOn ℝ ∞ (logLimit f ψ) (regularDomain Ω f hf) :=
    (((contDiffOn_weightedNorm hf hψ).mono inter_subset_left).log
      (fun y hy => mt (weightedNorm_eq_zero f ψ y).mp hy.2)).neg
  have hcont := (hℓ.contDiffAt ((regularDomain Ω f hf).isOpen.mem_nhds x.property)).continuousAt
  have hne := ((hf.contDiffAt (Ω.isOpen.mem_nhds x.property.1)).continuousAt).eventually_ne
    x.property.2
  obtain ⟨K, hK⟩ := exists_nat_gt (logLimit f ψ x)
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
  have hlt : logLimit f ψ x < (k : ℝ) + 1 := by linarith
  filter_upwards [hcont.eventually (gt_mem_nhds hlt), hne] with y hy hyf
  have he : logLimit f ψ y / ((k : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  simp only [divisorCut, divisorProfile, ite_eq_right hyf,
    Analysis.CutoffProfile.one_of_le_one he, mul_one]

private theorem weightedPair_sum_bound {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p + q) (p + q) ≤ 2 * weightedPair T p p + 2 * weightedPair T q q := by
  have hn := weightedPair_nonneg hT (p + (-1 : ℝ) • q)
  simp only [weightedPair_add_left, weightedPair_add_right,
    weightedPair_smul_left, weightedPair_smul_right] at hn ⊢
  nlinarith

private theorem fderiv_divisorCut_sub {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {f : Model (n + 1) → ℂ}
    {ψ χ : Model (n + 1) → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (k : ℕ) (x : regularDomain Ω f hf) :
    fderiv ℝ (fun y => divisorCut f ψ χ k y - χ y) x =
      (Analysis.CutoffProfile.value (logLimit f ψ x / ((k : ℝ) + 1)) - 1) • fderiv ℝ χ x +
      (χ x * deriv Analysis.CutoffProfile.value (logLimit f ψ x / ((k : ℝ) + 1)) /
        ((k : ℝ) + 1)) • fderiv ℝ (logLimit f ψ) x := by
  let R : ℝ := (k : ℝ) + 1
  have hℓ : ContDiffOn ℝ ∞ (logLimit f ψ) (regularDomain Ω f hf) :=
    (((contDiffOn_weightedNorm hf hψ).mono inter_subset_left).log
      (fun y hy => mt (weightedNorm_eq_zero f ψ y).mp hy.2)).neg
  have hd := ((hℓ.contDiffAt ((regularDomain Ω f hf).isOpen.mem_nhds x.property)).differentiableAt
    (by simp)).hasFDerivAt
  have hdiv : HasFDerivAt (fun y => logLimit f ψ y / R)
      ((1 / R) • fderiv ℝ (logLimit f ψ) x) x := by
    convert hd.const_smul (1 / R) using 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm]
  have hp := (Analysis.CutoffProfile.contDiff.differentiable (by simp)
    (logLimit f ψ x / R)).hasDerivAt.comp_hasFDerivAt (x : Model (n + 1)) hdiv
  have hχd := (hχ.differentiable (by simp) (x : Model (n + 1))).hasFDerivAt
  have hprod := (hχd.mul hp).sub hχd
  have hne := ((hf.contDiffAt (Ω.isOpen.mem_nhds x.property.1)).continuousAt).eventually_ne
    x.property.2
  have he : (fun y => divisorCut f ψ χ k y - χ y) =ᶠ[𝓝 (x : Model (n + 1))]
      (fun y => χ y * Analysis.CutoffProfile.value (logLimit f ψ y / R) - χ y) := by
    filter_upwards [hne] with y hy
    simp only [divisorCut, divisorProfile, ite_eq_right hy, R]
  rw [he.fderiv_eq]
  have hderiv := hprod.fderiv
  change fderiv ℝ (fun y => χ y * Analysis.CutoffProfile.value (logLimit f ψ y / R) - χ y) x = _
    at hderiv
  rw [hderiv]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul,
    Function.comp_apply, R]
  ring

private theorem divisorCut_weighted_error_bound {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {f : Model (n + 1) → ℂ}
    {ψ χ : Model (n + 1) → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ∀ x ∈ (Ω : Set (Model (n + 1))), PositiveWeight (T x))
    (k : ℕ) (x : regularDomain Ω f hf) :
    weightedEnergy T (fun y => divisorCut f ψ χ k y - χ y) x ≤
      2 * weightedEnergy T χ x + 2 * Analysis.CutoffProfile.derivBound ^ 2 *
        (χ x ^ 2 * weightedEnergy T (logLimit f ψ) x) := by
  let a := Analysis.CutoffProfile.value (logLimit f ψ x / ((k : ℝ) + 1)) - 1
  let b := χ x * deriv Analysis.CutoffProfile.value
    (logLimit f ψ x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)
  let D := Analysis.CutoffProfile.derivBound
  have hp := hT x x.property.1
  have ha : a ^ 2 ≤ 1 := by
    have hv := Analysis.CutoffProfile.mem_Icc (logLimit f ψ x / ((k : ℝ) + 1))
    dsimp [a]
    nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  have hq : |deriv Analysis.CutoffProfile.value (logLimit f ψ x / ((k : ℝ) + 1)) /
      ((k : ℝ) + 1)| ≤ D := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
    apply (div_le_iff₀ (by positivity)).mpr
    have hd := Analysis.CutoffProfile.abs_deriv_le_derivBound
      (logLimit f ψ x / ((k : ℝ) + 1))
    have hD := Analysis.CutoffProfile.derivBound_nonneg
    dsimp only [D]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hq2 : (deriv Analysis.CutoffProfile.value (logLimit f ψ x / ((k : ℝ) + 1)) /
      ((k : ℝ) + 1)) ^ 2 ≤ D ^ 2 :=
    sq_le_sq.mpr (by
      simpa only [D, abs_of_nonneg Analysis.CutoffProfile.derivBound_nonneg] using hq)
  have hb : b ^ 2 ≤ D ^ 2 * χ x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hq2 (sq_nonneg (χ x))
    calc
      b ^ 2 = χ x ^ 2 * (deriv Analysis.CutoffProfile.value
          (logLimit f ψ x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) ^ 2 := by dsimp [b]; ring
      _ ≤ χ x ^ 2 * D ^ 2 := h
      _ = D ^ 2 * χ x ^ 2 := mul_comm _ _
  have hsum := weightedPair_sum_bound hp (a • fderiv ℝ χ x)
    (b • fderiv ℝ (logLimit f ψ) x)
  have hEχ := weightedPair_nonneg hp (fderiv ℝ χ x)
  have hEℓ := weightedPair_nonneg hp (fderiv ℝ (logLimit f ψ) x)
  have h1 := mul_le_mul_of_nonneg_right ha hEχ
  have h2 := mul_le_mul_of_nonneg_right hb hEℓ
  change weightedPair (T x) _ _ ≤ _
  rw [fderiv_divisorCut_sub hf hψ hχ k x]
  change weightedPair (T x) (a • fderiv ℝ χ x + b • fderiv ℝ (logLimit f ψ) x)
    (a • fderiv ℝ χ x + b • fderiv ℝ (logLimit f ψ) x) ≤ _
  simp only [weightedPair_smul_left, weightedPair_smul_right] at hsum
  dsimp only [weightedEnergy, D] at *
  nlinarith only [hsum, h1, h2]

private theorem divisorCut_weighted_error_tendsto {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {f : Model (n + 1) → ℂ}
    {ψ χ : Model (n + 1) → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)} (hT : ContDiffOn ℝ ∞ T Ω)
    (hp : ∀ x ∈ (Ω : Set (Model (n + 1))), PositiveWeight (T x))
    (hlog : Integrable (fun x => χ x ^ 2 * weightedEnergy T (logLimit f ψ) x)
      (volume.restrict (regularDomain Ω f hf : Set (Model (n + 1))))) :
    Tendsto (fun k => ∫ x in (regularDomain Ω f hf : Set (Model (n + 1))),
      weightedEnergy T (fun y => divisorCut f ψ χ k y - χ y) x) atTop (𝓝 0) := by
  let U := regularDomain Ω f hf
  let ν := volume.restrict (U : Set (Model (n + 1)))
  have hi (k : ℕ) : Integrable
      (weightedEnergy T (fun y => divisorCut f ψ χ k y - χ y)) ν := by
    have hcut := divisorCut_support Ω.isOpen hf hψ hc hs k
    have hsub : tsupport (fun y => divisorCut f ψ χ k y - χ y) ⊆ tsupport χ := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      by_contra hn
      have hz := image_eq_zero_of_notMem_tsupport hn
      exact hx (by simp [divisorCut, hz])
    have hsu := hsub.trans hs
    exact (compact_weighted_energy_integrable Ω.isOpen hT
      ((contDiff_divisorCut Ω.isOpen hf hψ hχ hs k).sub hχ) (hcut.1.sub hc) hsu).mono_measure
      Measure.restrict_le_self
  have hEχ : Integrable (weightedEnergy T χ) ν :=
    (compact_weighted_energy_integrable Ω.isOpen hT hχ hc hs).mono_measure Measure.restrict_le_self
  let bound : Model (n + 1) → ℝ := fun x => 2 * weightedEnergy T χ x +
    2 * Analysis.CutoffProfile.derivBound ^ 2 * (χ x ^ 2 * weightedEnergy T (logLimit f ψ) x)
  have hbound : Integrable bound ν :=
    (hEχ.const_mul 2).add (hlog.const_mul (2 * Analysis.CutoffProfile.derivBound ^ 2))
  have hb (k : ℕ) : ∀ᵐ x ∂ν,
      ‖weightedEnergy T (fun y => divisorCut f ψ χ k y - χ y) x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have hn : 0 ≤ weightedEnergy T (fun y => divisorCut f ψ χ k y - χ y) x :=
      weightedPair_nonneg (hp x hx.1) _
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact divisorCut_weighted_error_bound hf hψ hχ hp k ⟨x, hx⟩
  have hl : ∀ᵐ x ∂ν, Tendsto
      (fun k => weightedEnergy T (fun y => divisorCut f ψ χ k y - χ y) x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [divisorCut_eventually_germ hf hψ (χ := χ) ⟨x, hx⟩] with k hk
    have he : (fun y => divisorCut f ψ χ k y - χ y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hk] with y hy
      simp [hy]
    have hd : fderiv ℝ (fun y => divisorCut f ψ χ k y - χ y) x = 0 := by
      simpa using he.fderiv_eq (𝕜 := ℝ)
    simp only [weightedEnergy, hd, weightedPair_zero_left]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence bound
    (fun k => (hi k).aestronglyMeasurable) hbound hb hl

/-- Semipositive ambient geometry and the three uniform masses produce actual regular-locus
cutoffs with physical L² and Dirichlet convergence, without compact support inside that locus. -/
theorem exists_divisor_cutoffs : ∀ (n : ℕ)
    (Ω : TopologicalSpace.Opens (Model (n+1))) (B : Field n),
  SemipositiveGeometry Ω B →
  (∀ x ∈ (Ω : Set (Model (n+1))), _root_.extDeriv (fieldForm B) x = 0) →
  ∀ (f : Model (n+1) → ℂ) (hf : ContDiffOn ℂ ∞ f Ω),
  (∀ x ∈ (regularDomain Ω f hf : Set (Model (n+1))),
    ∀ v : Model (n+1), v ≠ 0 → 0 < B x v v) →
  ∃ g : LocalMetric n (regularDomain Ω f hf),
    (∀ x v w : Model (n+1), g.inner x v w = B x v w) ∧ Hermitian g ∧
    ∀ (ψ χ : Model (n+1) → ℝ),
    ContDiffOn ℝ ∞ ψ Ω → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ (Ω : Set (Model (n+1))) →
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
    ∀ ε₀ C₁ C₂ C₃ : ℝ, 0 < ε₀ → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ →
    (∀ ε ∈ Ioc 0 ε₀,
      (∫ x, ClosedForm.positiveMass (fieldWeight B) χ f ψ ε x) ≤ C₁ ∧
      (∫ x, ClosedForm.curvatureMass (fieldWeight B) χ f ψ ε x) ≤ C₂ ∧
      (∫ x, ClosedForm.cutoffMass (fieldWeight B) χ f ψ ε x) ≤ C₃) →
    let U := regularDomain Ω f hf
    let μ := physicalMeasure g
    MemLp (fun x : U => χ x * Real.sqrt (physicalEnergy g (logLimit f ψ) x)) 2 μ ∧
    Integrable (fun x : U => χ x ^ 2 * physicalEnergy g (logLimit f ψ) x) μ ∧
    (∫ x : U, χ x ^ 2 * physicalEnergy g (logLimit f ψ) x ∂μ) ≤
      4 / (n.factorial : ℝ) * (C₁+C₂+C₃) ∧
    Integrable (fun x : U => physicalEnergy g χ x) μ ∧
    ∃ cut : ℕ → Model (n+1) → ℝ,
      (∀ k, ContDiff ℝ ∞ (cut k) ∧ HasCompactSupport (cut k) ∧
        tsupport (cut k) ⊆ tsupport χ ∩ (U : Set (Model (n+1)))) ∧
      (∀ k x, 0 ≤ cut k x ∧ cut k x ≤ χ x) ∧
      (∀ x : U, ∀ᶠ k in Filter.atTop, cut k x = χ x) ∧
      (∀ k, Integrable (fun x : U => (cut k x - χ x)^2) μ ∧
        Integrable (fun x : U => physicalEnergy g (fun y => cut k y - χ y) x) μ ∧
        Integrable (fun x : U => physicalEnergy g (cut k) x) μ) ∧
      Filter.Tendsto (fun k => ∫ x : U, (cut k x - χ x)^2 ∂μ)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k => ∫ x : U,
        physicalEnergy g (fun y => cut k y - χ y) x ∂μ) Filter.atTop (𝓝 0) := by
  intro n Ω B hB hclosed f hf hp
  obtain ⟨g, hi, hg, hw⟩ := exists_regularMetric hB f hf hp
  refine ⟨g, hi, hg, ?_⟩
  intro ψ χ hψ hχ hc hs hχ01 ε₀ C₁ C₂ C₃ hε₀ hC₁ hC₂ hC₃ hm
  let U := regularDomain Ω f hf
  have hlog := regular_logarithmic_energy hB hclosed hf hψ hχ hc hs g hg hw
    hε₀ hC₁ hC₂ hC₃ hm
  have hχE := compact_regular_energy hB.1 hg hw hχ hc hs
  have hcut (k : ℕ) := divisorCut_support Ω.isOpen hf hψ hc hs k
  have hcut_smooth (k : ℕ) := contDiff_divisorCut Ω.isOpen hf hψ hχ hs k
  have hcut_sub (k : ℕ) : tsupport (divisorCut f ψ χ k) ⊆ Ω :=
    (hcut k).2.trans (inter_subset_left.trans hs)
  have herr_sub (k : ℕ) : tsupport (fun y => divisorCut f ψ χ k y - χ y) ⊆ Ω := by
    apply Subset.trans _ hs
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport hn
    exact hx (by simp [divisorCut, hz])
  refine ⟨hlog.1, hlog.2.1, hlog.2.2, hχE, divisorCut f ψ χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨hcut_smooth k, (hcut k).1, (hcut k).2⟩
  · exact divisorCut_bounds f ψ χ (fun x => (hχ01 x).1)
  · intro x
    exact divisorCut_eventually_eq f ψ χ x.property.2
  · intro k
    exact ⟨compact_regular_sq_integrable hB.1 hg hi
        ((hcut_smooth k).continuous.sub hχ.continuous) ((hcut k).1.sub hc) (herr_sub k),
      compact_regular_energy hB.1 hg hw ((hcut_smooth k).sub hχ)
        ((hcut k).1.sub hc) (herr_sub k),
      compact_regular_energy hB.1 hg hw (hcut_smooth k) (hcut k).1 (hcut_sub k)⟩
  · exact divisorCut_tendsto_L2 hB.1 hf hψ hχ hc hs (fun x => (hχ01 x).1) hg hi
  · have hT := contDiffOn_fieldWeight hB.1
    have hpT : ∀ x ∈ (Ω : Set (Model (n + 1))), PositiveWeight (fieldWeight B x) :=
      fun x hx => positiveWeight_field (hB.2.1 x hx) (hB.2.2.1 x hx) (hB.2.2.2 x hx)
    have hweighted := ClosedForm.uniform_energy Ω.isOpen hT
      (fun x hx => extDeriv_fieldWeight_eq_zero Ω.isOpen hB.1 hclosed hx) hpT
      hf hψ hχ hc hs hε₀ hC₁ hC₂ hC₃ hm
    have hlim := divisorCut_weighted_error_tendsto hf hψ hχ hc hs hT hpT hweighted.2.2.1
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have ht (k : ℕ) :
        (∫ x : U, physicalEnergy g (fun y => divisorCut f ψ χ k y - χ y) x ∂physicalMeasure g) =
        (1 / (n.factorial : ℝ)) * ∫ x in (U : Set (Model (n + 1))),
          weightedEnergy (fieldWeight B) (fun y => divisorCut f ψ χ k y - χ y) x := by
      have he := physical_integral_of_weighted hg
        (weightedEnergy (fieldWeight B) (fun y => divisorCut f ψ χ k y - χ y))
        (fun x : U => physicalEnergy g (fun y => divisorCut f ψ χ k y - χ y) x)
        (n.factorial : ℝ) hn (fun x => by
          rw [← show Kahler.weight g = fieldWeight B from funext hw]
          exact weightedEnergy_eq_physicalEnergy hg x
            (((hcut_smooth k).sub hχ).differentiable (by simp) x))
        ((compact_weighted_energy_integrable Ω.isOpen hT ((hcut_smooth k).sub hχ)
          ((hcut k).1.sub hc) (herr_sub k)).mono_measure Measure.restrict_le_self)
      exact he.2
    have hscaled := hlim.const_mul (1 / (n.factorial : ℝ))
    simp only [mul_zero] at hscaled
    exact hscaled.congr' (Eventually.of_forall (fun k => (ht k).symm))

end DifferentialGeometry.ComplexDifferential.Semipositive
