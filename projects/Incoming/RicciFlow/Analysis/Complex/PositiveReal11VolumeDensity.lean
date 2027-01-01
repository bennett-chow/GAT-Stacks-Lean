/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.CompatibleTwoFormVolume
import RicciFlow.Analysis.Complex.PositiveReal11Metric
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Native volume density of a positive real (1,1)-form

The density uses the actual native chart basis. The ordinary complex frame fixes
an additional orientation sign; basis changes retain their determinant.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.AnalyticMMP

/-- The real dimension of the ordinary complex model, including dimension zero. -/
theorem complexModelRealDimension (n : ℕ) :
    Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [finrank_real_of_complex, Module.finrank_pi, Fintype.card_fin]

/-- The exact native chart basis, with only its finite index reidentified. -/
def nativeComplexFrame (n : ℕ) : Fin (2 * n) → (Fin n → ℂ) :=
  fun k => Tensor.Coordinates.chartModelBasis (Fin n → ℂ)
    ((finCongr (complexModelRealDimension n)).symm k)

/-- The ordered ordinary complex frame `e₀,i e₀,e₁,i e₁,...`. -/
def ordinaryComplexFrame (n : ℕ) : Fin (2 * n) → (Fin n → ℂ) :=
  fun k j => if k.val / 2 = j.val then
    (if k.val % 2 = 0 then 1 else Complex.I) else 0

/-- A genuine real basis giving the ordinary complex frame. -/
def ordinaryComplexBasis (n : ℕ) : Module.Basis (Fin (2 * n)) ℝ (Fin n → ℂ) :=
  (Pi.basis (fun _ : Fin n => Complex.basisOneI)).reindex
    ((Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))))

/-- The real basis has exactly the specified interleaved complex-frame values. -/
theorem ordinaryComplexBasis_coe (n : ℕ) :
    (ordinaryComplexBasis n : Fin (2 * n) → (Fin n → ℂ)) = ordinaryComplexFrame n := by
  funext k j
  simp only [ordinaryComplexBasis, Module.Basis.reindex_apply, Pi.basis_apply]
  change (Pi.single ((finProdFinEquiv.symm ((finCongr (Nat.mul_comm n 2)).symm k)).1)
    (Complex.basisOneI ((finProdFinEquiv.symm
      ((finCongr (Nat.mul_comm n 2)).symm k)).2)) : Fin n → ℂ) j = _
  simp only [finProdFinEquiv_symm_apply, ordinaryComplexFrame]
  rw [Pi.single_apply]
  split_ifs with h h' h''
  all_goals simp_all [Complex.coe_basisOneI, Fin.ext_iff, Fin.divNat, Fin.modNat]

/-- The determinant area form on the real coordinate plane. -/
def realPlaneArea : (Fin 2 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating with cont := continuous_id.matrix_det }

/-- Real and imaginary parts of one actual complex coordinate. -/
def complexCoordinateMap (n : ℕ) (i : Fin n) : (Fin n → ℂ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun k => if k = 0 then
    Complex.reCLM.comp (ContinuousLinearMap.proj i) else
    Complex.imCLM.comp (ContinuousLinearMap.proj i)

/-- The concrete standard positive two-form, as the sum of coordinate area forms. -/
def standardComplexTwoForm (n : ℕ) : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Fin n, realPlaneArea.compContinuousLinearMap (complexCoordinateMap n i)

/-- Coordinate evaluation of the concrete reference two-form. -/
theorem standardComplexTwoForm_apply (n : ℕ) (v w : Fin n → ℂ) :
    standardComplexTwoForm n ![v, w] =
      ∑ i : Fin n, ((v i).re * (w i).im - (v i).im * (w i).re) := by
  simp only [standardComplexTwoForm, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (Matrix.of (fun k l : Fin 2 => complexCoordinateMap n i (![v, w] k) l)).det = _
  rw [Matrix.det_fin_two]
  simp [complexCoordinateMap]

/-- The reference two-form is invariant under the ordinary multiplication by `i`. -/
theorem standardComplexTwoForm_invariant (n : ℕ) (v w : Fin n → ℂ) :
    standardComplexTwoForm n ![Complex.I • v, Complex.I • w] =
      standardComplexTwoForm n ![v, w] := by
  rw [standardComplexTwoForm_apply, standardComplexTwoForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The standard reference has strictly positive value on every nonzero complex line. -/
theorem standardComplexTwoForm_positive (n : ℕ) (v : Fin n → ℂ) (hv : v ≠ 0) :
    0 < standardComplexTwoForm n ![v, Complex.I • v] := by
  rw [standardComplexTwoForm_apply]
  have he : (∑ i : Fin n, ((v i).re * (Complex.I • v i).im -
      (v i).im * (Complex.I • v i).re)) = ∑ i : Fin n, Complex.normSq (v i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  change 0 < ∑ i : Fin n, ((v i).re * (Complex.I • v i).im -
    (v i).im * (Complex.I • v i).re)
  rw [he]
  apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- Inclusion of the remaining complex coordinates after the first complex line. -/
def complexTailInclusion (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i

/-- The coordinate inclusion inserts a literal zero as its first coordinate. -/
@[simp] theorem complexTailInclusion_apply (n : ℕ) (v : Fin n → ℂ) :
    complexTailInclusion n v = Fin.cons 0 v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The ordinary frame begins with the first coordinate complex line. -/
theorem ordinaryComplexFrame_cons (n : ℕ) :
    ordinaryComplexFrame (n + 1) ∘
        (finCongr (show (2 * n + 1) + 1 = 2 * (n + 1) by omega)) =
      Fin.cons (Pi.single 0 (1 : ℂ))
        (Fin.cons (Pi.single 0 Complex.I) (complexTailInclusion n ∘ ordinaryComplexFrame n)) := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · ext j
    simp only [Function.comp_apply, Fin.cons_zero, ordinaryComplexFrame,
      Pi.single_apply, Fin.ext_iff, finCongr_apply_coe, Fin.val_zero]
    change (if 0 = j.val then (1 : ℂ) else 0) = if j.val = 0 then 1 else 0
    simp only [eq_comm]
  · refine Fin.cases ?_ (fun l => ?_) l
    · ext j
      simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero, ordinaryComplexFrame,
        Pi.single_apply, Fin.ext_iff, finCongr_apply_coe, Fin.val_zero, Fin.val_succ]
      norm_num only [Nat.zero_add, Nat.reduceDiv, Nat.reduceMod]
      simp only [eq_comm, ite_false]
    · ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · change (if (l.val + 1 + 1) / 2 = 0 then
          (if (l.val + 1 + 1) % 2 = 0 then (1 : ℂ) else Complex.I) else 0) = 0
        rw [ite_eq_right (by omega)]
      · change (if (l.val + 1 + 1) / 2 = i.val + 1 then
          (if (l.val + 1 + 1) % 2 = 0 then (1 : ℂ) else Complex.I) else 0) =
          if l.val / 2 = i.val then (if l.val % 2 = 0 then 1 else Complex.I) else 0
        have hd : (l.val + 1 + 1) / 2 = l.val / 2 + 1 := by omega
        have hm : (l.val + 1 + 1) % 2 = l.val % 2 := by omega
        simp only [hd, hm, Nat.add_right_cancel_iff]

/-- The reference area on the first complex line is exactly one. -/
theorem standardComplexTwoForm_first_plane (n : ℕ) :
    standardComplexTwoForm (n + 1) ![Pi.single 0 (1 : ℂ), Pi.single 0 Complex.I] = 1 := by
  simp [standardComplexTwoForm_apply, Fin.sum_univ_succ]

/-- The first coordinate line is form-orthogonal to the remaining coordinates. -/
theorem standardComplexTwoForm_first_tail (n : ℕ) (v : Fin n → ℂ) :
    standardComplexTwoForm (n + 1) ![Pi.single 0 (1 : ℂ), complexTailInclusion n v] = 0 := by
  simp [standardComplexTwoForm_apply, Fin.sum_univ_succ]

/-- Pullback to the remaining coordinates recovers the same concrete reference form. -/
theorem standardComplexTwoForm_tail (n : ℕ) :
    (standardComplexTwoForm (n + 1)).compContinuousLinearMap (complexTailInclusion n) =
      standardComplexTwoForm n := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have ht : complexTailInclusion n ∘ ![v 0, v 1] =
      ![complexTailInclusion n (v 0), complexTailInclusion n (v 1)] := by
    ext i; fin_cases i <;> rfl
  rw [ht, standardComplexTwoForm_apply, standardComplexTwoForm_apply, Fin.sum_univ_succ]
  simp

/-- The concrete reference has precisely the factorial top-wedge normalization. -/
theorem standardComplexTwoForm_wedgePower (n : ℕ) :
    ContinuousAlternatingMap.twoFormWedgePower (standardComplexTwoForm n) n
      (ordinaryComplexFrame n) = (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
      simpa only [Nat.factorial_zero, Nat.cast_one] using
        ContinuousAlternatingMap.twoFormWedgePower_zero_apply
        (standardComplexTwoForm 0) (ordinaryComplexFrame 0)
  | succ n ih =>
      have hp := ContinuousAlternatingMap.twoFormWedgePower_cons_cons
        (standardComplexTwoForm (n + 1)) n (Pi.single 0 (1 : ℂ)) (Pi.single 0 Complex.I)
        (complexTailInclusion n ∘ ordinaryComplexFrame n)
        (fun i => standardComplexTwoForm_first_tail n (ordinaryComplexFrame n i))
      rw [ContinuousAlternatingMap.domDomCongr_apply] at hp
      have ht : Fin.cons (Pi.single 0 (1 : ℂ))
          (Fin.cons (Pi.single 0 Complex.I) (complexTailInclusion n ∘ ordinaryComplexFrame n)) ∘
            (finCongr (show 2 * (n + 1) = (2 * n + 1) + 1 by omega)) =
          ordinaryComplexFrame (n + 1) := by
        rw [← ordinaryComplexFrame_cons]
        funext i
        congr 1
      rw [ht, standardComplexTwoForm_first_plane, mul_one] at hp
      have htail := ContinuousAlternatingMap.twoFormWedgePower_compContinuousLinearMap_apply
        (standardComplexTwoForm (n + 1)) (complexTailInclusion n) n (ordinaryComplexFrame n)
      rw [standardComplexTwoForm_tail] at htail
      rw [← htail, ih] at hp
      simpa only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hp

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The ordinary complex action fixes a strictly positive normalized top-wedge sign. -/
theorem positiveReal11_wedge_ordinary_pos (n : ℕ) (x : Fin n → ℂ)
    (a : TangentSpace 𝓘(ℝ, Fin n → ℂ) x [⋀^Fin 2]→L[ℝ] ℝ)
    (J : TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x)
    (hJ : ∀ v, J (J v) = -v)
    (hstandard : ∀ v, NormedSpace.fromTangentSpace (𝕜 := ℝ) x (J v) =
      Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)
    (hinv : ∀ v w, a ![J v, J w] = a ![v, w])
    (hpos : ∀ v, v ≠ 0 → 0 < a ![v, J v]) :
    0 < ContinuousAlternatingMap.twoFormWedgePower a n (ordinaryComplexFrame n) /
      (Nat.factorial n : ℝ) := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  let b := (ordinaryComplexBasis n).map e.symm.toLinearEquiv
  let a₀ := (standardComplexTwoForm n).compContinuousLinearMap e.toContinuousLinearMap
  have hb : (b : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) x) =
      fun i => ordinaryComplexFrame n i := by
    funext i
    rw [Module.Basis.map_apply]
    change ordinaryComplexBasis n i = ordinaryComplexFrame n i
    exact congrFun (ordinaryComplexBasis_coe n) i
  have heval (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
      a₀ ![v, w] = standardComplexTwoForm n ![e v, e w] := by
    simp only [a₀, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
  have hi₀ : ∀ v w, a₀ ![J v, J w] = a₀ ![v, w] := by
    intro v w
    rw [heval, heval]
    change standardComplexTwoForm n
      ![NormedSpace.fromTangentSpace (𝕜 := ℝ) x (J v),
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x (J w)] = _
    rw [hstandard, hstandard, standardComplexTwoForm_invariant]
  have hp₀ : ∀ v, v ≠ 0 → 0 < a₀ ![v, J v] := by
    intro v hv
    rw [heval]
    change 0 < standardComplexTwoForm n ![e v,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x (J v)]
    rw [hstandard]
    apply standardComplexTwoForm_positive
    intro h
    apply hv
    exact e.injective (h.trans e.map_zero.symm)
  have hbase : 0 < ContinuousAlternatingMap.twoFormWedgePower a₀ n b /
      (Nat.factorial n : ℝ) := by
    have hh := ContinuousAlternatingMap.twoFormWedgePower_compContinuousLinearMap_apply
      (standardComplexTwoForm n) e.toContinuousLinearMap n b
    have heb : e.toContinuousLinearMap ∘ b = ordinaryComplexBasis n := by
      funext i
      exact e.apply_symm_apply _
    have hvalue : ContinuousAlternatingMap.twoFormWedgePower (standardComplexTwoForm n) n
        (e.toContinuousLinearMap ∘ b) = (Nat.factorial n : ℝ) := calc
      _ = ContinuousAlternatingMap.twoFormWedgePower (standardComplexTwoForm n) n
          (ordinaryComplexBasis n) := congrArg
        (fun v : Fin (2 * n) → (Fin n → ℂ) =>
          ContinuousAlternatingMap.twoFormWedgePower (standardComplexTwoForm n) n v) heb
      _ = ContinuousAlternatingMap.twoFormWedgePower (standardComplexTwoForm n) n
          (ordinaryComplexFrame n) := congrArg
        (fun v : Fin (2 * n) → (Fin n → ℂ) =>
          ContinuousAlternatingMap.twoFormWedgePower (standardComplexTwoForm n) n v)
        (ordinaryComplexBasis_coe n)
      _ = _ := standardComplexTwoForm_wedgePower n
    have hv : ContinuousAlternatingMap.twoFormWedgePower a₀ n b = (Nat.factorial n : ℝ) :=
      hh.trans hvalue
    rw [hv, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    norm_num
  have hh := ContinuousAlternatingMap.normalized_twoFormWedgePower_pos_of_reference
    n a₀ a J b hJ hi₀ hinv hp₀ hpos hbase
  rw [hb] at hh
  exact hh

/-- The native density is the absolute normalized wedge, in the same native chart basis. -/
theorem paramDensity_metricOfPositiveReal11Form (n : ℕ)
    (J : ContMDiffSection 𝓘(ℝ, Fin n → ℂ)
      ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) ∞
      (fun x : Fin n → ℂ => TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin n → ℂ) x))
    (omega : DifferentialForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) 2)
    (hJ : ∀ x v, J x (J x v) = -v)
    (hinv : ∀ x v w, omega x ![J x v, J x w] = omega x ![v, w])
    (hpos : ∀ x v, v ≠ 0 → 0 < omega x ![v, J x v]) (x : Fin n → ℂ) :
    Integral.Measure.paramDensity (metricOfPositiveReal11Form J omega hJ hinv hpos)
      (fun z : Fin n → ℂ => z) x =
      |ContinuousAlternatingMap.twoFormWedgePower (omega x) n (nativeComplexFrame n)| /
        (Nat.factorial n : ℝ) := by
  let b := ((Tensor.Coordinates.chartModelBasis (Fin n → ℂ)).reindex
    (finCongr (complexModelRealDimension n))).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  have hb : (b : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) x) =
      fun i => nativeComplexFrame n i := by
    funext i
    rw [Module.Basis.map_apply, Module.Basis.reindex_apply]
    rfl
  have hw : (ContinuousAlternatingMap.twoFormWedgePower (omega x) n (nativeComplexFrame n) /
      (Nat.factorial n : ℝ)) ^ 2 =
      (Matrix.of (fun i j =>
        omega x ![nativeComplexFrame n i, J x (nativeComplexFrame n j)])).det := by
    have hh := ContinuousAlternatingMap.twoFormWedgePower_sq_eq_gram n (omega x) (J x)
      b (hJ x) (hinv x) (hpos x)
    rw [hb] at hh
    exact hh
  have hid (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun z : Fin n → ℂ => z) x v = v := by
    exact congrArg (fun f : TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x => f v)
      (mfderiv_id (I := 𝓘(ℝ, Fin n → ℂ)) (x := x))
  rw [Integral.Measure.paramDensity_apply]
  have hm : (Integral.Measure.paramGramMatrix
      (metricOfPositiveReal11Form J omega hJ hinv hpos) (fun z : Fin n → ℂ => z) x).det =
      (Matrix.of (fun i j =>
        omega x ![nativeComplexFrame n i, J x (nativeComplexFrame n j)])).det := by
    have he := Matrix.det_submatrix_equiv_self
      (finCongr (complexModelRealDimension n)).symm
      (Integral.Measure.paramGramMatrix
        (metricOfPositiveReal11Form J omega hJ hinv hpos) (fun z : Fin n → ℂ => z) x)
    rw [← he]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Integral.Measure.paramGramMatrix_apply,
      metricOfPositiveReal11Form_inner, nativeComplexFrame, Matrix.of_apply]
    apply congrArg (omega x)
    ext k
    fin_cases k
    · exact hid _
    · exact congrArg (J x) (hid _)
  rw [hm, ← hw, Real.sqrt_sq_eq_abs, abs_div,
    abs_of_nonneg (show 0 ≤ (Nat.factorial n : ℝ) from Nat.cast_nonneg _)]

/-- The positive ordinary-frame top wedge is the square root of the twisted Gram determinant. -/
theorem positiveReal11_wedge_ordinary_eq_sqrt (n : ℕ) (x : Fin n → ℂ)
    (a : TangentSpace 𝓘(ℝ, Fin n → ℂ) x [⋀^Fin 2]→L[ℝ] ℝ)
    (J : TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x)
    (hJ : ∀ v, J (J v) = -v)
    (hstandard : ∀ v, NormedSpace.fromTangentSpace (𝕜 := ℝ) x (J v) =
      Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)
    (hinv : ∀ v w, a ![J v, J w] = a ![v, w])
    (hpos : ∀ v, v ≠ 0 → 0 < a ![v, J v]) :
    ContinuousAlternatingMap.twoFormWedgePower a n (ordinaryComplexFrame n) /
        (Nat.factorial n : ℝ) =
      Real.sqrt (Matrix.of (fun i j : Fin (2 * n) =>
        a ![ordinaryComplexFrame n i, J (ordinaryComplexFrame n j)])).det := by
  let b := (ordinaryComplexBasis n).map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  have hb : (b : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) x) =
      fun i => ordinaryComplexFrame n i := by
    funext i
    rw [Module.Basis.map_apply]
    change ordinaryComplexBasis n i = ordinaryComplexFrame n i
    exact congrFun (ordinaryComplexBasis_coe n) i
  have hh := ContinuousAlternatingMap.twoFormWedgePower_sq_eq_gram n a J b hJ hinv hpos
  rw [hb] at hh
  have hs := (Real.sqrt_sq_eq_abs
    (ContinuousAlternatingMap.twoFormWedgePower a n (ordinaryComplexFrame n) /
      (Nat.factorial n : ℝ))).trans
        (abs_of_pos (positiveReal11_wedge_ordinary_pos n x a J hJ hstandard hinv hpos))
  exact hs.symm.trans (congrArg Real.sqrt hh)

/-- The full local-family volume identity in the native basis and positive complex orientation. -/
theorem positiveReal11_localVolume (n : ℕ) (Time : Type*) :
  ∀ (J : ContMDiffSection 𝓘(ℝ, Fin n → ℂ)
        ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) ∞
        (fun x : Fin n → ℂ =>
          TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin n → ℂ) x))
    (forms : Time → DifferentialForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) 2)
    (hJ : ∀ (x : Fin n → ℂ) (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      J x (J x v) = -v)
    (_hstandard : ∀ (x : Fin n → ℂ) (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x (J x v) =
        Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)
    (hinv : ∀ (t : Time) (x : Fin n → ℂ)
        (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      forms t x ![J x v, J x w] = forms t x ![v, w])
    (hpos : ∀ (t : Time) (x : Fin n → ℂ)
        (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      v ≠ 0 → 0 < forms t x ![v, J x v]),
    let G := fun t => metricOfPositiveReal11Form J (forms t) hJ (hinv t) (hpos t)
    (∀ (t : Time) (x : Fin n → ℂ),
      Integral.Measure.paramDensity (G t) (fun z : Fin n → ℂ => z) x =
        |ContinuousAlternatingMap.twoFormWedgePower (forms t x) n (nativeComplexFrame n)| /
          (Nat.factorial n : ℝ)) ∧
    (∀ (t : Time) (x : Fin n → ℂ),
      ContinuousAlternatingMap.twoFormWedgePower (forms t x) n (ordinaryComplexFrame n) /
          (Nat.factorial n : ℝ) =
        Real.sqrt (Matrix.of (fun i j : Fin (2 * n) =>
          (G t).inner x (ordinaryComplexFrame n i) (ordinaryComplexFrame n j))).det) ∧
    (∀ (t : Time) (x : Fin n → ℂ),
      0 < ContinuousAlternatingMap.twoFormWedgePower (forms t x) n (ordinaryComplexFrame n) /
        (Nat.factorial n : ℝ)) := by
  intro J forms hJ hstandard hinv hpos
  refine ⟨?_, ?_, ?_⟩
  · intro t x
    exact paramDensity_metricOfPositiveReal11Form n J (forms t) hJ (hinv t) (hpos t) x
  · intro t x
    apply (positiveReal11_wedge_ordinary_eq_sqrt n x (forms t x) (J x)
      (hJ x) (hstandard x) (hinv t x) (hpos t x)).trans
    apply congrArg (fun m : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ => Real.sqrt m.det)
    ext i j
    exact (metricOfPositiveReal11Form_inner J (forms t) hJ (hinv t) (hpos t) x
      (ordinaryComplexFrame n i) (ordinaryComplexFrame n j)).symm
  · intro t x
    exact positiveReal11_wedge_ordinary_pos n x (forms t x) (J x)
      (hJ x) (hstandard x) (hinv t x) (hpos t x)

end DifferentialGeometry.AnalyticMMP
