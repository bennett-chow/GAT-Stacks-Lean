/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.RankRegularizationMass
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor

/-!
The normal cofactor of a smooth semipositive Hermitian field and its divisor estimate.
-/
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap Manifold Filter
open scoped ContDiff Topology ENNReal ComplexOrder
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.RankMass

namespace DifferentialGeometry.ComplexDifferential.DivisorNormal

/-- The actual first coordinate, in the original complex Euclidean model. -/
def coordinate (n : ℕ) : Model (n + 2) →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Fin (n + 2) => ℂ) 0

/-- The actual complex-linear tangent inclusion of the coordinate divisor. -/
def tangentInclusion (n : ℕ) : Model (n + 1) →L[ℂ] Model (n + 2) :=
  ∑ i : Fin (n + 1),
    (PiLp.proj 2 (fun _ : Fin (n + 1) => ℂ) i).smulRight
      (basisVector (n + 2) i.succ)

/-- The literal restriction of the ambient bilinear form to the divisor tangent space. -/
def tangentBilinear {n : ℕ} (b : Bilinear (n + 2)) : Bilinear (n + 1) :=
  b.bilinearComp ((tangentInclusion n).restrictScalars ℝ)
    ((tangentInclusion n).restrictScalars ℝ)

/-- The real covector paired with its native complex rotation. -/
def normalCovector (n : ℕ) : Model (n + 2) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((coordinate n).restrictScalars ℝ)

/-- The actual native wedge coefficient; no coefficient estimate is an input. -/
def normalWeight {n : ℕ} (B : Semipositive.Field (n + 1)) (x : Model (n + 2)) : ℝ :=
  weightedPair (fieldWeight B x) (normalCovector n) (normalCovector n)

/-- Evaluation of the coordinate projection. -/
@[simp] theorem coordinate_apply (n : ℕ) (x : Model (n + 2)) :
    coordinate n x = x 0 := rfl

/-- The divisor tangent inclusion has zero normal coordinate. -/
@[simp] theorem tangentInclusion_apply_zero (n : ℕ) (x : Model (n + 1)) :
    tangentInclusion n x 0 = 0 := by
  simp [tangentInclusion, basisVector, PiLp.proj_apply]

/-- The divisor tangent inclusion preserves every tangential coordinate. -/
@[simp] theorem tangentInclusion_apply_succ (n : ℕ) (x : Model (n + 1))
    (i : Fin (n + 1)) : tangentInclusion n x i.succ = x i := by
  simp [tangentInclusion, basisVector, PiLp.proj_apply, Pi.single_apply]

/-- The normal covector is the real part of the first complex coordinate. -/
@[simp] theorem normalCovector_apply (n : ℕ) (x : Model (n + 2)) :
    normalCovector n x = (x 0).re := rfl


private theorem det_normal_row {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (h0 : ∀ j, A 0 j = if j = 0 then 1 else 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  classical
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp [h0]
  · intro j _ hj
    simp [h0, hj]
  · simp

private theorem det_normal_pair {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (h0 : ∀ j, A 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j, A 1 j = if j = 1 then 1 else 0) :
    A.det = (A.submatrix (fun i : Fin k => i.succ.succ)
      (fun i : Fin k => i.succ.succ)).det := by
  rw [det_normal_row A h0]
  rw [det_normal_row (A.submatrix Fin.succ Fin.succ)]
  · rfl
  · intro j
    have he : j.succ = (1 : Fin (k + 2)) ↔ j = 0 := by
      change j.succ = (0 : Fin (k + 1)).succ ↔ j = 0
      exact Fin.succ_inj
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, h1, he]


private theorem wedge_normal_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (B : Module.Basis (Fin (k + 2)) ℝ E)
    (F : E [⋀^Fin k]→L[ℝ] ℝ) :
    ((elementaryCovector B.cDualBasis ![0, 1]) ∧[ℝ] F)
        (B ∘ finCongr (Nat.add_comm 2 k)) =
      F (fun i : Fin k => B i.succ.succ) := by
  classical
  let e : Fin (2 + k) ≃ Fin (k + 2) := finCongr (Nat.add_comm 2 k)
  let α : E [⋀^Fin 2]→L[ℝ] ℝ := elementaryCovector B.cDualBasis ![0, 1]
  let Λ := (ContinuousAlternatingMap.apply ℝ E ℝ (B ∘ e)).comp
    (wedgeProductL (ContinuousLinearMap.mul ℝ ℝ) α)
  let Γ := ContinuousAlternatingMap.apply ℝ E ℝ (fun i : Fin k => B i.succ.succ)
  have he : Λ = Γ := by
    apply ContinuousLinearMap.coe_injective
    apply (elementaryCovectorBasis (k := k) B).ext
    intro I
    change (α ∧[ℝ] (elementaryCovectorBasis B I)) (B ∘ e) =
      (elementaryCovectorBasis B I) (fun i : Fin k => B i.succ.succ)
    rw [elementaryCovectorBasis_apply]
    change ((elementaryCovector B.cDualBasis ![0, 1]) ∧[ℝ]
      elementaryCovector B.cDualBasis (I : Fin k → Fin (k + 2))) (B ∘ e) = _
    rw [elementaryCovector_wedge, elementaryCovector_apply, elementaryCovector_apply]
    let J : Fin (k + 2) → Fin (k + 2) := Fin.cons 0 (Fin.cons 1 I)
    have hJ : Fin.addCases ![0, 1] (I : Fin k → Fin (k + 2)) = J ∘ e := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · fin_cases j <;> rfl
      · simp only [Fin.addCases_right, Function.comp_apply]
        have hj : e (Fin.natAdd 2 j) = j.succ.succ := by
          apply Fin.ext
          simp [e]
        rw [hj]
        rfl
    let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
      fun i j => B.cDualBasis (J i) (B j)
    have hA : (fun i j => B.cDualBasis (Fin.addCases ![0, 1] I i) ((B ∘ e) j)) =
        A.submatrix e e := by
      funext i j
      have hi := congrFun hJ i
      exact congrArg (fun z => B.cDualBasis z (B (e j))) hi
    rw [hA, Matrix.det_submatrix_equiv_self]
    rw [det_normal_pair A]
    · rfl
    · intro j
      simp [A, J, Module.Basis.cDualBasis_apply_self, eq_comm]
    · intro j
      simp [A, J, Module.Basis.cDualBasis_apply_self, eq_comm]
  exact congrArg (fun f => f F) he


private def normalBasis (n : ℕ) :
    Module.Basis (Fin (2 * (n + 1) + 2)) ℝ (Model (n + 2)) :=
  (realBasis (n + 1)).toBasis.reindex (finCongr (by omega))

private theorem normalBasis_apply (n : ℕ) (j : Fin (2 * (n + 1) + 2)) :
    normalBasis n j = realFrame (n + 1) _ (by omega) j := by
  simp only [normalBasis, Module.Basis.reindex_apply, OrthonormalBasis.coe_toBasis,
    realBasis_apply]
  rfl

private theorem normalDual_zero (n : ℕ) (x : Model (n + 2)) :
    (normalBasis n).cDualBasis 0 x = (x 0).re := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  change (normalBasis n).dualBasis 0 x = _
  rw [Module.Basis.dualBasis_apply]
  simp only [normalBasis, Module.Basis.repr_reindex_apply]
  change (realBasis (n + 1)).toBasis.repr x 0 = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    realBasis_apply]
  simp [realFrame, basisVector, PiLp.inner_apply, apply_ite]

private theorem normalDual_one (n : ℕ) (x : Model (n + 2)) :
    (normalBasis n).cDualBasis 1 x = (x 0).im := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  change (normalBasis n).dualBasis 1 x = _
  rw [Module.Basis.dualBasis_apply]
  simp only [normalBasis, Module.Basis.repr_reindex_apply]
  change (realBasis (n + 1)).toBasis.repr x 1 = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    realBasis_apply]
  have hlt : 1 < 2 * (n + 1 + 1) := by omega
  simp [realFrame, basisVector, PiLp.inner_apply, complexJ_apply, apply_ite, Nat.mod_eq_of_lt hlt]

private theorem normal_pair_form (n : ℕ) :
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ) (0 : Fin 1)
      (normalCovector n)) ∧[ℝ] dCMap (n + 2) (normalCovector n)) =
      (1 / 2 : ℝ) • elementaryCovector (normalBasis n).cDualBasis ![0, 1] := by
  have h0 : ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ) (0 : Fin 1)
      (normalCovector n) = elementaryCovector (normalBasis n).cDualBasis (fun _ : Fin 1 => 0) := by
    ext v
    rw [elementaryCovector_apply, Matrix.det_fin_one]
    exact (normalDual_zero n (v 0)).symm
  have h1 : dCMap (n + 2) (normalCovector n) =
      (1 / 2 : ℝ) • elementaryCovector (normalBasis n).cDualBasis (fun _ : Fin 1 => 1) := by
    ext v
    rw [ContinuousAlternatingMap.smul_apply, elementaryCovector_apply, Matrix.det_fin_one]
    simp [dCMap, ofSubsingletonLIE, ContinuousLinearMap.compL, ContinuousLinearMap.flip,
      normalDual_one, normalCovector_apply, complexJ_apply]
  rw [h0, h1, wedge_smul, elementaryCovector_wedge]
  congr 2
  ext i
  fin_cases i <;> rfl

private theorem wedgePower_comp_between {d e : ℕ} (a : RealForm d 2)
    (L : Model e →L[ℝ] Model d) (k : ℕ) :
    (wedgePower a k).compContinuousLinearMap L =
      wedgePower (a.compContinuousLinearMap L) k := by
  induction k with
  | zero => exact DifferentialForm.constOfIsEmpty_compContinuousLinearMap _ _
  | succ k ih =>
    rw [wedgePower, wedgePower, DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialForm.wedge_product_compContinuousLinearMap, ih]


/-- The divisor tangent inclusion sends a coordinate basis vector to its ambient successor. -/
@[simp] theorem tangentInclusion_basis (n : ℕ) (i : Fin (n + 1)) :
    tangentInclusion n (basisVector (n + 1) i) = basisVector (n + 2) i.succ := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [basisVector]
  · simp [basisVector, PiLp.single_apply]

private theorem tangentInclusion_complexJ (n : ℕ) (v : Model (n + 1)) :
    tangentInclusion n (complexJ (n + 1) v) = complexJ (n + 2) (tangentInclusion n v) :=
  (tangentInclusion n).map_smul Complex.I v

private theorem normalBasis_tail (n : ℕ) (i : Fin (2 * (n + 1))) :
    normalBasis n i.succ.succ = tangentInclusion n (realFrame n _ rfl i) := by
  rw [normalBasis_apply]
  have hq : (i.val + 2) / 2 = i.val / 2 + 1 := by omega
  have hr : (i.val + 2) % 2 = i.val % 2 := by omega
  simp only [realFrame, Fin.val_succ, Nat.add_assoc, hq, hr]
  split_ifs with hi
  · rw [tangentInclusion_basis]
    rfl
  · rw [tangentInclusion_complexJ, tangentInclusion_basis]
    rfl

private theorem normalWeight_eq_tangent_wedge {n : ℕ} (b : Bilinear (n + 2)) :
    normalWeight (fun _ => b) 0 =
      (fieldWeight (fun _ => b) (0 : Model (n + 2)))
        ((tangentInclusion n) ∘ realFrame n _ rfl) := by
  rw [normalWeight, weightedPair, normal_pair_form, weightedTrace_smul]
  simp only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, ← mul_assoc, one_mul]
  change ((elementaryCovector (normalBasis n).cDualBasis ![0, 1]) ∧[ℝ]
    fieldWeight (fun _ => b) (0 : Model (n + 2))) (realFrame (n + 1) _ (by omega)) = _
  have hframe : realFrame (n + 1) (2 + 2 * (n + 1)) (by omega) =
      (normalBasis n) ∘ finCongr (Nat.add_comm 2 (2 * (n + 1))) := by
    funext i
    rw [Function.comp_apply, normalBasis_apply]
    rfl
  rw [hframe, wedge_normal_pair]
  congr 1
  funext i
  exact normalBasis_tail n i

private theorem fieldForm_apply_raw {n : ℕ} (b : Bilinear (n + 1)) (v w : Model (n + 1)) :
    fieldForm (fun _ => b) (0 : Model (n + 1)) ![v, w] =
      (b (complexJ (n + 1) v) w - b (complexJ (n + 1) w) v) / 2 := by
  simp only [fieldForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    alternatizeUncurryFinCLM_apply, alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_two]
  norm_num only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  change (1 / 2 : ℝ) * (b (complexJ (n + 1) v) w + -(b (complexJ (n + 1) w) v)) = _
  ring

private theorem fieldForm_comp_tangent {n : ℕ} (b : Bilinear (n + 2)) :
    (fieldForm (fun _ => b) (0 : Model (n + 2))).compContinuousLinearMap
      ((tangentInclusion n).restrictScalars ℝ) =
      fieldForm (fun _ => tangentBilinear b) (0 : Model (n + 1)) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hi : ((tangentInclusion n).restrictScalars ℝ) ∘ ![v 0, v 1] =
      ![tangentInclusion n (v 0), tangentInclusion n (v 1)] := by
    ext i; fin_cases i <;> rfl
  rw [hi, fieldForm_apply_raw, fieldForm_apply_raw]
  change (b (complexJ (n + 2) (tangentInclusion n (v 0))) (tangentInclusion n (v 1)) -
    b (complexJ (n + 2) (tangentInclusion n (v 1))) (tangentInclusion n (v 0))) / 2 =
    (b (tangentInclusion n (complexJ (n + 1) (v 0))) (tangentInclusion n (v 1)) -
    b (tangentInclusion n (complexJ (n + 1) (v 1))) (tangentInclusion n (v 0))) / 2
  rw [tangentInclusion_complexJ, tangentInclusion_complexJ]


private theorem continuous_finCongr {X : Type*} [TopologicalSpace X]
    {d m k : ℕ} (h : m = k) {a : X → RealForm d m} (ha : Continuous a) :
    Continuous (fun x => domDomCongr (finCongr h) (a x)) := by
  subst k
  simpa using ha

private theorem continuous_power {d : ℕ} (k : ℕ) :
    Continuous (fun a : RealForm d 2 => wedgePower a k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    apply continuous_finCongr
    exact ((isBoundedBilinearMap_wedgeProduct
      (ContinuousLinearMap.mul ℝ ℝ)).contDiff (n := ∞)).continuous
      |>.comp (continuous_id.prodMk ih)

private theorem continuous_form {n : ℕ} :
    Continuous (fun b : Bilinear (n + 1) => fieldForm (fun _ => b) (0 : Model (n + 1))) := by
  have hc : Continuous (fun b : Bilinear (n + 1) =>
      (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ)
        ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
          (0 : Fin 1)).toContinuousLinearMap.comp (b.comp (complexJ (n + 1))))) :=
    (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ).continuous.comp
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  exact hc.const_smul (1 / 2 : ℝ)

private theorem euclidean_J {d : ℕ} (v w : Model d) :
    inner ℝ (complexJ d v) (complexJ d w) = inner ℝ v w := by
  simp [PiLp.inner_apply, Complex.inner, complexJ_apply, Complex.mul_re, Complex.mul_im]

private theorem top_wedge_eq_det {n : ℕ} (b : Bilinear (n + 1))
    (hs : ∀ v w, b v w = b w v) (hp : ∀ v, 0 ≤ b v v)
    (hJ : ∀ v w, b (complexJ (n + 1) v) (complexJ (n + 1) w) = b v w) :
    topCoeff (n := n) rfl (wedgePower (fieldForm (fun _ => b) 0) (n + 1)) =
      ((n + 1).factorial : ℝ) * (complexGram b).det.re := by
  let e : Bilinear (n + 1) := innerSL ℝ
  let bδ (δ : ℝ) : Bilinear (n + 1) := b + δ • e
  have hc : Continuous bδ := continuous_const.add (continuous_id.smul continuous_const)
  have hl : Continuous (fun δ : ℝ => topCoeff (n := n) rfl
      (wedgePower (fieldForm (fun _ => bδ δ) 0) (n + 1))) :=
    (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ (realFrame n _ rfl)).continuous.comp
      ((continuous_power (n + 1)).comp (continuous_form.comp hc))
  have hm : Continuous (fun δ : ℝ => complexGram (bδ δ)) := by
    simp only [bδ, complexGram_add_smul]
    fun_prop
  have hr : Continuous (fun δ : ℝ => ((n + 1).factorial : ℝ) * (complexGram (bδ δ)).det.re) :=
    continuous_const.mul (Complex.continuous_re.comp hm.matrix_det)
  have heq (δ : ℝ) (hδ : 0 < δ) :
      topCoeff (n := n) rfl (wedgePower (fieldForm (fun _ => bδ δ) 0) (n + 1)) =
      ((n + 1).factorial : ℝ) * (complexGram (bδ δ)).det.re := by
    have hsδ (v w : Model (n + 1)) : bδ δ v w = bδ δ w v := by
      change b v w + δ * inner ℝ v w = b w v + δ * inner ℝ w v
      rw [hs, real_inner_comm v w]
    have hpδ (v : Model (n + 1)) (hv : v ≠ 0) : 0 < bδ δ v v := by
      change 0 < b v v + δ * inner ℝ v v
      exact add_pos_of_nonneg_of_pos (hp v) (mul_pos hδ (real_inner_self_pos.mpr hv))
    let g : LocalMetric n ⊤ := metricOfField (Ω := ⊤) (fun _ => bδ δ)
      contDiffOn_const (fun _ _ => hsδ) (fun _ _ => hpδ)
    have hg : Hermitian g := by
      intro x _ v w
      change b (complexJ (n + 1) v) (complexJ (n + 1) w) +
        δ * inner ℝ (complexJ (n + 1) v) (complexJ (n + 1) w) =
        b v w + δ * inner ℝ v w
      rw [hJ, euclidean_J]
    change topCoeff (n := n) rfl (wedgePower (fundamentalForm g 0) (n + 1)) = _
    rw [topCoeff_wedgePower hg (Set.mem_univ _), density_eq_complexGram_det hg (Set.mem_univ _)]
    rfl
  have hz := (isClosed_eq hl hr).mem_of_tendsto
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Eventually.of_forall (fun k : ℕ => heq (1 / ((k : ℝ) + 1)) (by positivity)))
  simpa [bδ] using hz

/-- The normal wedge coefficient is the actual tangential Gram cofactor, including rank drop. -/
theorem normalWeight_cofactor {n : ℕ} (b : Bilinear (n + 2))
    (hs : ∀ v w, b v w = b w v) (hp : ∀ v, 0 ≤ b v v)
    (hJ : ∀ v w, b (complexJ (n + 2) v) (complexJ (n + 2) w) = b v w) :
    normalWeight (fun _ => b) 0 =
      ((n + 1).factorial : ℝ) * (complexGram (tangentBilinear b)).det.re := by
  rw [normalWeight_eq_tangent_wedge]
  change topCoeff (n := n) rfl
    ((wedgePower (fieldForm (fun _ => b) 0) (n + 1)).compContinuousLinearMap
      ((tangentInclusion n).restrictScalars ℝ)) = _
  rw [wedgePower_comp_between, fieldForm_comp_tangent]
  apply top_wedge_eq_det
  · intro v w
    exact hs _ _
  · intro v
    exact hp _
  · intro v w
    change b (tangentInclusion n (complexJ (n + 1) v))
      (tangentInclusion n (complexJ (n + 1) w)) = b (tangentInclusion n v) (tangentInclusion n w)
    rw [tangentInclusion_complexJ, tangentInclusion_complexJ, hJ]


/-- Rank on the actual divisor tangent space forces the native normal coefficient to vanish. -/
theorem normalWeight_eq_zero_of_rank {n : ℕ} (b : Bilinear (n + 2))
    (hs : ∀ v w, b v w = b w v) (hp : ∀ v, 0 ≤ b v v)
    (hJ : ∀ v w, b (complexJ (n + 2) v) (complexJ (n + 2) w) = b v w)
    (hr : (complexGram (tangentBilinear b)).rank ≤ n) : normalWeight (fun _ => b) 0 = 0 := by
  rw [normalWeight_cofactor b hs hp hJ]
  have hd : (complexGram (tangentBilinear b)).det = 0 := by
    by_contra hn
    have hh := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at hh
    omega
  simp [hd]

private theorem contDiffOn_normalWeight {n : ℕ} {Ω : Set (Model (n + 2))}
    {B : Semipositive.Field (n + 1)} (hB : ContDiffOn ℝ ∞ B Ω) :
    ContDiffOn ℝ ∞ (normalWeight B) Ω := by
  let α := (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ) (0 : Fin 1)
    (normalCovector n)) ∧[ℝ] dCMap (n + 2) (normalCovector n)
  let Λ := (ContinuousAlternatingMap.apply ℝ (Model (n + 2)) ℝ
    (realFrame (n + 1) (2 + 2 * (n + 1)) (by omega))).comp
      (wedgeProductL (ContinuousLinearMap.mul ℝ ℝ) α)
  exact contDiffOn_const.mul (Λ.contDiff.comp_contDiffOn (contDiffOn_fieldWeight hB))

private theorem compact_quadratic_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 (2 * R))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall (0 : E) R,
      ∀ y ∈ Metric.closedBall (0 : E) R, f y = 0 → fderiv ℝ f y = 0 →
      f x ≤ C * ‖x - y‖ ^ 2 := by
  let K := Metric.closedBall (0 : E) R
  have hs : K ⊆ Metric.ball (0 : E) (2 * R) := by
    intro x hx
    change dist x 0 ≤ R at hx
    change dist x 0 < 2 * R
    linarith
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) (Metric.ball 0 (2 * R)) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hdd := hd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp : 1 ≤ (∞ : ℕ∞ω))
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image (hdd.norm.mono hs)
  let C := |C₀| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (z : E) (hz : z ∈ K) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C :=
    (hC₀ (Set.mem_image_of_mem _ hz)).trans (by dsimp [C]; linarith [le_abs_self C₀])
  have hf' (z : E) (hz : z ∈ K) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hs hz))).differentiableAt (by simp)
  have hd' (z : E) (hz : z ∈ K) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hd.contDiffAt (Metric.isOpen_ball.mem_nhds (hs hz))).differentiableAt (by simp)
  have hLip (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) :
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ :=
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le hd' hbound hy hx
  refine ⟨C, hC, ?_⟩
  intro x hx y hy hfy hdy
  let S := K ∩ Metric.closedBall y ‖x - y‖
  have hxS : x ∈ S := ⟨hx, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
  have hyS : y ∈ S := ⟨hy, by simp⟩
  have hgrad (z : E) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ C * ‖x - y‖ := by
    have hh := hLip z hz.1 y hy
    rw [hdy, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.2) hC.le)
  have hS : Convex ℝ S := (convex_closedBall (0 : E) R).inter (convex_closedBall y ‖x - y‖)
  have hh := hS.norm_image_sub_le_of_norm_fderiv_le (fun z hz => hf' z hz.1) hgrad hyS hxS
  rw [hfy, sub_zero] at hh
  exact (le_abs_self (f x)).trans (by simpa only [Real.norm_eq_abs, pow_two, mul_assoc] using hh)

private def normalProjection {n : ℕ} (x : Model (n + 2)) : Model (n + 2) :=
  WithLp.toLp 2 (fun i => if i = 0 then 0 else x i)

private theorem normalProjection_coordinate {n : ℕ} (x : Model (n + 2)) :
    coordinate n (normalProjection x) = 0 := by simp [normalProjection]

private theorem normalProjection_norm_le {n : ℕ} (x : Model (n + 2)) :
    ‖normalProjection x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = 0
  · simp [normalProjection, hi]
  · simp [normalProjection, hi]

private theorem normalProjection_sub_norm {n : ℕ} (x : Model (n + 2)) :
    ‖x - normalProjection x‖ = ‖coordinate n x‖ := by
  have he : x - normalProjection x = PiLp.single 2 (0 : Fin (n + 2)) (x 0) := by
    ext i
    by_cases hi : i = 0 <;> simp [normalProjection, hi]
  rw [he, PiLp.norm_single]
  rfl

/-- Smooth semipositivity and divisor rank produce a uniform quadratic normal bound. -/
theorem normalWeight_quadratic {n : ℕ} {R : ℝ} (hR : 0 < R)
    {B : Semipositive.Field (n + 1)}
    (hB : SemipositiveGeometry
      ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (hr : ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
      (complexGram (tangentBilinear (B x))).rank ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R,
      0 ≤ normalWeight B x ∧ normalWeight B x ≤ C * ‖coordinate n x‖ ^ 2 := by
  have hp (x : Model (n + 2)) (hx : x ∈ Metric.ball (0 : Model (n + 2)) (2 * R)) :
      0 ≤ normalWeight B x := weightedPair_nonneg
    (positiveWeight_field (hB.2.1 x hx) (hB.2.2.1 x hx) (hB.2.2.2 x hx)) _
  have hz (x : Model (n + 2)) (hx : x ∈ Metric.ball (0 : Model (n + 2)) (2 * R))
      (hx0 : coordinate n x = 0) : normalWeight B x = 0 :=
    normalWeight_eq_zero_of_rank (B x) (hB.2.1 x hx) (hB.2.2.1 x hx)
      (hB.2.2.2 x hx) (hr x hx hx0)
  obtain ⟨C, hC, hquad⟩ := compact_quadratic_bound hR (contDiffOn_normalWeight hB.1)
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hxΩ : x ∈ Metric.ball (0 : Model (n + 2)) (2 * R) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  let y := normalProjection x
  have hyK : y ∈ Metric.closedBall (0 : Model (n + 2)) R := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (normalProjection_norm_le x).trans hx
  have hyΩ : y ∈ Metric.ball (0 : Model (n + 2)) (2 * R) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hyK).trans_lt (by linarith))
  have hy0 : normalWeight B y = 0 := hz y hyΩ (normalProjection_coordinate x)
  have hd : fderiv ℝ (normalWeight B) y = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    apply IsMinOn.isLocalMin _ (Metric.isOpen_ball.mem_nhds hyΩ)
    intro z hz
    rw [hy0]
    exact hp z hz
  refine ⟨hp x hxΩ, ?_⟩
  simpa only [y, normalProjection_sub_norm] using hquad x hx y hyK hy0 hd


private theorem normalTwo_apply (n : ℕ) (v w : Model (n + 2)) :
    elementaryCovector (normalBasis n).cDualBasis ![0, 1] ![v, w] =
      (v 0).re * (w 0).im - (w 0).re * (v 0).im := by
  rw [elementaryCovector_apply, Matrix.det_fin_two]
  simp [normalDual_zero, normalDual_one]

private theorem normalTwo_J (n : ℕ) (v w : Model (n + 2)) :
    elementaryCovector (normalBasis n).cDualBasis ![0, 1]
      ![complexJ (n + 2) v, complexJ (n + 2) w] =
      elementaryCovector (normalBasis n).cDualBasis ![0, 1] ![v, w] := by
  simp only [normalTwo_apply, complexJ_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add, zero_sub]
  ring

private theorem normalTwo_diagonal (n : ℕ) (v : Model (n + 2)) :
    elementaryCovector (normalBasis n).cDualBasis ![0, 1]
      ![v, complexJ (n + 2) v] = ‖coordinate n v‖ ^ 2 := by
  rw [normalTwo_apply, ← Complex.normSq_eq_norm_sq]
  simp [complexJ_apply, coordinate_apply, Complex.normSq_apply]

private theorem coordinate_curvature {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Model (n + 2)) :
    regularizedCurvature (coordinate n) (fun _ => 0) ε x =
      (2 * ε / (‖coordinate n x‖ ^ 2 + ε) ^ 2) •
        elementaryCovector (normalBasis n).cDualBasis ![0, 1] := by
  apply sub_eq_zero.mp
  apply form_eq_zero_of_complex_diagonal
  · intro v w
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      regularizedCurvature_complexJ isOpen_univ (coordinate n).contDiff.contDiffOn
        contDiffOn_const hε (Set.mem_univ x), normalTwo_J]
  · intro v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, normalTwo_diagonal]
    rw [regularizedCurvature_diagonal isOpen_univ (coordinate n).contDiff.contDiffOn
      contDiffOn_const hε (Set.mem_univ x)]
    simp [weightedNorm, covariantCoefficient, Complex.normSq_eq_norm_sq]

/-- The native coordinate-divisor curvature traces against the actual normal coefficient. -/
theorem weightedTrace_coordinate_curvature {n : ℕ} (B : Semipositive.Field (n + 1))
    {ε : ℝ} (hε : 0 < ε) (x : Model (n + 2)) :
    weightedTrace (fieldWeight B x) (regularizedCurvature (coordinate n) (fun _ => 0) ε x) =
      (2 * ε / (‖coordinate n x‖ ^ 2 + ε) ^ 2) * normalWeight B x := by
  rw [coordinate_curvature hε x, weightedTrace_smul]
  congr 1
  rw [normalWeight, weightedPair, normal_pair_form, weightedTrace_smul]
  ring

/-- The produced quadratic coefficient removes the actual regularized coordinate spike. -/
theorem normalWeight_domination {n : ℕ} {R : ℝ} (hR : 0 < R)
    {B : Semipositive.Field (n + 1)}
    (hB : SemipositiveGeometry
      ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (hr : ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
      (complexGram (tangentBilinear (B x))).rank ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R,
      0 ≤ normalWeight B x ∧ normalWeight B x ≤ C * ‖coordinate n x‖ ^ 2 ∧
      (∀ (ε : ℝ), ε ∈ Ioc (0 : ℝ) 1 → ∀ χ : Model (n + 2) → ℝ,
        0 ≤ ClosedForm.positiveMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x ∧
        ClosedForm.positiveMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x ≤
          2 * C * χ x ^ 2 * |logPotential (coordinate n) (fun _ => 0) ε x|) := by
  obtain ⟨C, hC, hb⟩ := normalWeight_quadratic hR hB hr
  refine ⟨C, hC, ?_⟩
  intro x hx
  obtain ⟨h0, hbound⟩ := hb x hx
  refine ⟨h0, hbound, ?_⟩
  intro ε hε χ
  have hr0 : 0 ≤ ‖coordinate n x‖ ^ 2 := sq_nonneg _
  have hden : 0 < (‖coordinate n x‖ ^ 2 + ε) ^ 2 := sq_pos_of_pos (by linarith [hε.1])
  have hratio : ε * ‖coordinate n x‖ ^ 2 / (‖coordinate n x‖ ^ 2 + ε) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg ε, sq_nonneg (‖coordinate n x‖ ^ 2), mul_nonneg hε.1.le hr0]
  have hc0 : 0 ≤ 2 * ε / (‖coordinate n x‖ ^ 2 + ε) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hε.1.le) hden.le
  have htrace : 2 * ε / (‖coordinate n x‖ ^ 2 + ε) ^ 2 * normalWeight B x ≤ 2 * C := by
    calc
      _ ≤ 2 * ε / (‖coordinate n x‖ ^ 2 + ε) ^ 2 * (C * ‖coordinate n x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbound hc0
      _ = 2 * C * (ε * ‖coordinate n x‖ ^ 2 / (‖coordinate n x‖ ^ 2 + ε) ^ 2) := by ring
      _ ≤ 2 * C * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 2 * C := mul_one _
  rw [ClosedForm.positiveMass, weightedTrace_coordinate_curvature B hε.1 x]
  refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (mul_nonneg hc0 h0), ?_⟩
  calc
    _ ≤ (χ x ^ 2 * |logPotential (coordinate n) (fun _ => 0) ε x|) * (2 * C) :=
      mul_le_mul_of_nonneg_left htrace (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    _ = _ := by ring

end DifferentialGeometry.ComplexDifferential.DivisorNormal
