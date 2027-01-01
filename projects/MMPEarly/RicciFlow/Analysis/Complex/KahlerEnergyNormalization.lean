/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.ClosedFormLogarithmicEnergy
import DifferentialGeometry.Geometry.Metric.OnDomain
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
Actual local Kähler forms, physical volume and energy normalization.
The original open domain carries its inherited topology and measurable structure.
-/
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.ComplexDifferential.Kahler

/-- A native smooth positive real metric on the original complex-model open set. -/
abbrev LocalMetric (n : ℕ) (Ω : TopologicalSpace.Opens (Model (n + 1))) :=
  SmoothRiemannianMetricOn (I := 𝓘(ℝ, Model (n + 1))) (Ω : Set (Model (n + 1)))

/-- Restriction of the actual local metric to the native open-subtype manifold. -/
def metricOnOpen {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 1)) Ω :=
  g.restrictOpen Ω (Subset.refl _)

/-- The Hermitian condition is a pointwise metric input, not an energy identity. -/
def Hermitian {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) : Prop :=
  ∀ x ∈ (Ω : Set (Model (n + 1))), ∀ v w : Model (n + 1),
    g.inner x (complexJ (n + 1) v) (complexJ (n + 1) w) = g.inner x v w

/-- Alternation makes a genuine native two-form even away from Ω. -/
def fundamentalForm {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x : Model (n + 1)) : RealForm (n + 1) 2 :=
  (1 / 2 : ℝ) • alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.comp
      ((g.inner x).comp (complexJ (n + 1))))

/-- Literal repeated native wedge, with only the degree arithmetic reindexed. -/
def wedgePower {d : ℕ} (form : RealForm d 2) : (k : ℕ) → RealForm d (2 * k)
  | 0 => constOfIsEmpty ℝ (Model d) (Fin 0) 1
  | k + 1 => domDomCongr (finCongr (by omega : 2 + 2 * k = 2 * (k + 1)))
      (form ∧[ℝ] wedgePower form k)

/-- The literal (N−1)-st wedge power of the fundamental form. -/
def weight {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x : Model (n + 1)) : RealForm (n + 1) (2*n) :=
  wedgePower (fundamentalForm g x) n

/-- Square root of the actual real metric Gram determinant in the interlaced standard frame. -/
def density {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x : Model (n + 1)) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin (2 * (n + 1)) =>
    g.inner x (realFrame n _ rfl i) (realFrame n _ rfl j)))

/-- The native Riemannian volume transported only across the canonical Borel equality. -/
def physicalMeasure {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) : Measure Ω := by
  letI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  letI : SigmaCompactSpace Ω := inferInstance
  have h : (inferInstance : MeasurableSpace Ω) = borel Ω := BorelSpace.measurable_eq
  exact Eq.mp (congrArg (fun m => @Measure Ω m) h.symm)
    (riemannianVolumeMeasure (I := 𝓘(ℝ, Model (n + 1))) (M := Ω) (metricOnOpen g))

/-- Squared length of the actual native gradient on the open-subtype manifold. -/
def physicalEnergy {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (u : Model (n + 1) → ℝ) (x : Ω) : ℝ :=
  (metricOnOpen g).inner x
    (gradFun (metricOnOpen g) (fun y : Ω => u y) x)
    (gradFun (metricOnOpen g) (fun y : Ω => u y) x)

/-- Restriction preserves the actual metric pairing pointwise. -/
@[simp] theorem metricOnOpen_inner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x : Ω) (v w : Model (n + 1)) :
    (metricOnOpen g).inner x v w = g.inner x v w := rfl

/-- Hermitian symmetry makes the complex structure skew-adjoint for the actual metric. -/
theorem inner_complexJ_left {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω} (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω)
    (v w : Model (n + 1)) : g.inner x (complexJ (n + 1) v) w =
      -g.inner x v (complexJ (n + 1) w) := by
  have h := hg x hx (complexJ (n + 1) v) w
  rw [complexJ_complexJ] at h
  have hn := congrArg (fun L : Model (n + 1) →L[ℝ] ℝ =>
    L (complexJ (n + 1) w)) ((g.inner x).map_neg v)
  exact h.symm.trans hn

/-- Evaluation of the genuinely alternating definition, also away from the open domain. -/
theorem fundamentalForm_apply_raw {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x v w : Model (n + 1)) :
    fundamentalForm g x ![v, w] =
      (g.inner x (complexJ (n + 1) v) w - g.inner x (complexJ (n + 1) w) v) / 2 := by
  simp only [fundamentalForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    alternatizeUncurryFinCLM_apply, alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_two]
  norm_num only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  change (1 / 2 : ℝ) * (g.inner x (complexJ (n + 1) v) w +
    -(g.inner x (complexJ (n + 1) w) v)) = _
  ring

/-- The fundamental two-form has the convention ω(v,w)=g(Jv,w). -/
theorem fundamentalForm_apply {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω} (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω)
    (v w : Model (n + 1)) :
    fundamentalForm g x ![v, w] = g.inner x (complexJ (n + 1) v) w := by
  rw [fundamentalForm_apply_raw, g.symm x hx (complexJ (n + 1) w) v,
    ← neg_eq_iff_eq_neg.mpr (inner_complexJ_left hg hx v w)]
  ring

/-- The actual fundamental form is invariant under the original complex structure. -/
theorem fundamentalForm_comp_complexJ {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω) :
    (fundamentalForm g x).compContinuousLinearMap (complexJ (n + 1)) =
      fundamentalForm g x := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hj : (complexJ (n + 1)) ∘ v =
      ![complexJ (n + 1) (v 0), complexJ (n + 1) (v 1)] := by
    ext i; fin_cases i <;> rfl
  rw [hj, hv]
  rw [fundamentalForm_apply hg hx, fundamentalForm_apply hg hx]
  exact hg x hx (complexJ (n + 1) (v 0)) (v 1)

private theorem contDiffOn_inner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) : ContDiffOn ℝ ∞
      (fun x : Model (n + 1) =>
        (show Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ from by exact g.inner x)) Ω := by
  intro x hx
  have hs := g.contMDiffOn x hx
  rw [contMDiffWithinAt_section] at hs
  have heq : (fun y : Model (n + 1) =>
      ((trivializationAt (Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ)
        (fun y => TangentSpace 𝓘(ℝ, Model (n + 1)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, Model (n + 1)) y →L[ℝ] ℝ) x) ⟨y, g.inner y⟩).2) =
      (fun y : Model (n + 1) =>
        (show Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ from by exact g.inner y)) := by
    funext y
    ext v w
    rw [BilinearForm.trivializationAt_apply]
    · simp only [TangentBundle.symmL_model_space]
      rfl
    · exact Set.mem_univ y
  rw [heq] at hs
  exact hs.contDiffWithinAt

/-- Local smoothness of the fundamental form follows from the given native metric section. -/
theorem contDiffOn_fundamentalForm {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} (g : LocalMetric n Ω) :
    ContDiffOn ℝ ∞ (fundamentalForm g) Ω := by
  apply ContDiffOn.const_smul
  exact (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ).contDiff.comp_contDiffOn
    (contDiffOn_const.clm_comp ((contDiffOn_inner g).clm_comp contDiffOn_const))

private theorem contDiffOn_finCongr {d m k : ℕ} (h : m = k)
    {Ω : Set (Model d)} {a : Model d → RealForm d m} (ha : ContDiffOn ℝ ∞ a Ω) :
    ContDiffOn ℝ ∞ (fun x => domDomCongr (finCongr h) (a x)) Ω := by
  subst k
  simpa using ha

/-- Every literal native wedge power is smooth on the original domain. -/
theorem contDiffOn_wedgePower {d : ℕ} {Ω : Set (Model d)}
    {a : Model d → RealForm d 2} (ha : ContDiffOn ℝ ∞ a Ω) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x => wedgePower (a x) k) Ω := by
  induction k with
  | zero => exact contDiffOn_const
  | succ k ih =>
    apply contDiffOn_finCongr
    exact (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
      |>.comp₂_contDiffOn ha ih

/-- Smoothness of the actual degree-2n Kähler weight. -/
theorem contDiffOn_weight {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) : ContDiffOn ℝ ∞ (weight g) Ω :=
  contDiffOn_wedgePower (contDiffOn_fundamentalForm g) n

/-- Pullback by the complex structure commutes with the literal native wedge powers. -/
theorem wedgePower_comp_complexJ {d : ℕ} (a : RealForm d 2)
    (ha : a.compContinuousLinearMap (complexJ d) = a) (k : ℕ) :
    (wedgePower a k).compContinuousLinearMap (complexJ d) = wedgePower a k := by
  induction k with
  | zero => exact DifferentialForm.constOfIsEmpty_compContinuousLinearMap _ _
  | succ k ih =>
    rw [wedgePower, DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialForm.wedge_product_compContinuousLinearMap, ha, ih]

/-- The genuine weight retains the native complex-invariance law. -/
theorem weight_comp_complexJ {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω} (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω) :
    (weight g x).compContinuousLinearMap (complexJ (n + 1)) = weight g x :=
  wedgePower_comp_complexJ _ (fundamentalForm_comp_complexJ hg hx) n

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

/-- Closedness propagates through repeated native wedge on the original open domain. -/
theorem extDeriv_wedgePower_eq_zero {d : ℕ} {Ω : Set (Model d)} (hΩ : IsOpen Ω)
    {a : Model d → RealForm d 2} (ha : ContDiffOn ℝ ∞ a Ω)
    (hc : ∀ x ∈ Ω, _root_.extDeriv a x = 0) (k : ℕ) {x : Model d} (hx : x ∈ Ω) :
    _root_.extDeriv (fun y => wedgePower (a y) k) x = 0 := by
  induction k with
  | zero =>
    simp only [wedgePower, _root_.extDeriv]
    have hd : fderiv ℝ
        (fun _ : Model d => constOfIsEmpty ℝ (Model d) (Fin 0) (1 : ℝ)) x = 0 :=
      (hasFDerivAt_const _ x).fderiv
    rw [hd]
    exact (alternatizeUncurryFinCLM ℝ (Model d) ℝ).map_zero
  | succ k ih =>
    apply extDeriv_finCongr_zero
    have hw := DifferentialForm.extDeriv_wedge_at a (fun y => wedgePower (a y) k)
      ((ha.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      (((contDiffOn_wedgePower ha k).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
        (by simp))
    rw [hc x hx, ih] at hw
    apply (domDomCongr_zero_iff _ _).mp
    rw [hw]
    rw [← wedge_productL_apply, ← wedge_productL_apply]
    simp only [_root_.map_zero, _root_.zero_apply, smul_zero, add_zero]
    ext v
    rfl

/-- The actual Kähler closedness assumption gives a closed degree-2n weight. -/
theorem extDeriv_weight_eq_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω}
    (hc : ∀ x ∈ (Ω : Set (Model (n + 1))), _root_.extDeriv (fundamentalForm g) x = 0)
    {x : Model (n + 1)} (hx : x ∈ Ω) : _root_.extDeriv (weight g) x = 0 :=
  extDeriv_wedgePower_eq_zero Ω.isOpen (contDiffOn_fundamentalForm g) hc n hx

private def frameIndexEquiv (n : ℕ) :
    (Σ _ : Fin (n + 1), Fin 2) ≃ Fin (2 * (n + 1)) :=
  (Equiv.sigmaEquivProd (Fin (n + 1)) (Fin 2)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm (n + 1) 2)))

/-- The original interlaced complex-oriented frame as an actual real orthonormal basis. -/
def realBasis (n : ℕ) : OrthonormalBasis (Fin (2 * (n + 1))) ℝ (Model (n + 1)) :=
  (Pi.orthonormalBasis (fun _ : Fin (n + 1) => Complex.orthonormalBasisOneI)).reindex
    (frameIndexEquiv n)

/-- This is exactly the original frame used to evaluate the native top form. -/
theorem realBasis_apply (n : ℕ) (j : Fin (2 * (n + 1))) :
    realBasis n j = realFrame n _ rfl j := by
  rw [realBasis, OrthonormalBasis.reindex_apply, Pi.orthonormalBasis_apply]
  change PiLp.single (β := fun _ : Fin (n + 1) => ℂ) 2 (⟨j.val / 2, by omega⟩ : Fin (n + 1))
    (Complex.orthonormalBasisOneI (⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) = _
  rw [Complex.coe_orthonormalBasisOneI]
  by_cases hj : j.val % 2 = 0
  · simp [realFrame, hj, basisVector]
  · have hj1 : j.val % 2 = 1 := by omega
    ext i
    simp [realFrame, hj1, basisVector, complexJ_apply, PiLp.single_apply]

/-- The real Gram matrix of the original frame is genuinely positive definite. -/
theorem realGram_posDef {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) {x : Model (n + 1)} (hx : x ∈ Ω) :
    Matrix.PosDef (fun i j : Fin (2 * (n + 1)) =>
      g.inner x (realFrame n _ rfl i) (realFrame n _ rfl j)) := by
  let B : LinearMap.BilinForm ℝ (Model (n + 1)) := (g.inner x).toLinearMap₁₂
  have hB : B.IsSymm := ⟨fun v w => g.symm x hx v w⟩
  have hpos : B.toQuadraticMap.PosDef := fun v hv => g.pos x hx v hv
  have hm := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix
    (realBasis n).toBasis B hB).mp hpos
  have he : LinearMap.BilinForm.toMatrix (realBasis n).toBasis B =
      (fun i j => g.inner x (realFrame n _ rfl i) (realFrame n _ rfl j)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change g.inner x (realBasis n i) (realBasis n j) = _
    rw [realBasis_apply, realBasis_apply]
  rwa [he] at hm

/-- The native physical-volume density is strictly positive on its actual domain. -/
theorem density_pos {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) {x : Model (n + 1)} (hx : x ∈ Ω) : 0 < density g x :=
  Real.sqrt_pos.mpr (realGram_posDef g hx).det_pos

private theorem complex_smul_decompose {d : ℕ} (z : ℂ) (v : Model d) :
    z • v = z.re • v + z.im • complexJ d v := by
  rw [complexJ_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

private def pointInner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x : Model (n + 1)) :
    Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ := by exact g.inner x

private def hermitianInner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x : Model (n + 1)) (v w : Model (n + 1)) : ℂ :=
  ⟨pointInner g x v w, pointInner g x (complexJ (n + 1) v) w⟩

@[instance_reducible] private def hermitianCore {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω} (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω) :
    InnerProductSpace.Core ℂ (Model (n + 1)) where
  inner := hermitianInner g x
  conj_inner_symm v w := by
    apply Complex.ext
    · exact g.symm x hx w v
    · change -g.inner x (complexJ (n + 1) w) v = g.inner x (complexJ (n + 1) v) w
      rw [inner_complexJ_left hg hx, neg_neg]
      exact g.symm x hx w (complexJ (n + 1) v)
  re_inner_nonneg v := by
    change 0 ≤ pointInner g x v v
    by_cases hv : v = 0
    · subst v; simp
    · exact (g.pos x hx v hv).le
  add_left v w z := by
    apply Complex.ext <;> simp [hermitianInner, map_add]
  smul_left v w z := by
    rw [complex_smul_decompose]
    apply Complex.ext
    · simp [hermitianInner, map_add, map_smul]
    · simp only [hermitianInner, map_add, map_smul, complexJ_complexJ, map_neg,
        _root_.add_apply, _root_.smul_apply, _root_.neg_apply, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, smul_eq_mul]
      ring
  definite v hv := by
    by_contra hne
    have hp := g.pos x hx v hne
    have hz := congrArg Complex.re hv
    change g.inner x v v = 0 at hz
    linarith

private theorem core_normalizingEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} (hd : Module.finrank ℂ V = d)
    (c : InnerProductSpace.Core ℂ V) :
    ∃ e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d),
      ∀ v w, c.inner v w = inner ℂ (e v) (e w) := by
  let : InnerProductSpace.Core ℂ V := c
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ V)
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hd)
  refine ⟨b.repr.toLinearEquiv, fun v w => ?_⟩
  exact (b.repr.inner_map_map v w).symm

/-- At each actual point, a complex linear change of frame puts the Hermitian metric
in its standard form. Only algebraic data escape the auxiliary pointwise inner product;
the original manifold topology, norm and measure are not replaced. -/
theorem exists_hermitian_normalizingEquiv {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω) :
    ∃ e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1),
      ∀ v w : Model (n + 1), g.inner x v w = inner ℝ (e v) (e w) := by
  obtain ⟨e, he⟩ := core_normalizingEquiv
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n + 1)) (hermitianCore hg hx)
  refine ⟨e, fun v w => ?_⟩
  change pointInner g x v w = inner ℝ (e v) (e w)
  have hr : inner ℝ (e v) (e w) = (inner ℂ (e v) (e w)).re := by
    simp only [PiLp.inner_apply, Complex.re_sum]
    rfl
  rw [hr]
  exact congrArg Complex.re (he v w)

/-- A complex linear change of frame has positive real determinant. -/
theorem real_det_pos {d : ℕ} (e : Model d ≃ₗ[ℂ] Model d) :
    0 < LinearMap.det (e.toLinearMap.restrictScalars ℝ) := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.mpr e.isUnit_det'.ne_zero

/-- The real Jacobian of a metric-normalizing complex frame is the actual positive
Gram density, with no absolute-value or orientation ambiguity. -/
theorem density_eq_det_normalizingEquiv {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} (g : LocalMetric n Ω)
    (x : Model (n + 1)) (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1))
    (he : ∀ v w : Model (n + 1), g.inner x v w = inner ℝ (e v) (e w)) :
    density g x = LinearMap.det (e.toLinearMap.restrictScalars ℝ) := by
  classical
  let A := LinearMap.toMatrix (realBasis n).toBasis (realBasis n).toBasis
    (e.toLinearMap.restrictScalars ℝ)
  have hA : ∀ i j, A i j = inner ℝ (realBasis n i) (e (realBasis n j)) := by
    intro i j
    dsimp only [A]
    rw [LinearMap.toMatrix_apply, (realBasis n).coe_toBasis_repr_apply]
    exact (realBasis n).repr_apply_apply _ _
  have hGram : (fun i j : Fin (2 * (n + 1)) =>
      g.inner x (realFrame n _ rfl i) (realFrame n _ rfl j)) = A.transpose * A := by
    ext i j
    rw [he, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hA]
    rw [← realBasis_apply n i, ← realBasis_apply n j]
    exact ((realBasis n).sum_inner_mul_inner (e (realBasis n i))
      (e (realBasis n j))).symm.trans (by
        apply Finset.sum_congr rfl
        intro k _
        rw [real_inner_comm (e (realBasis n i)) (realBasis n k)])
  rw [density, hGram, Matrix.det_mul, Matrix.det_transpose]
  change Real.sqrt (Matrix.det A * Matrix.det A) = _
  rw [Real.sqrt_mul_self (by
    dsimp only [A]
    rw [LinearMap.det_toMatrix]
    exact (real_det_pos e).le)]
  exact LinearMap.det_toMatrix _ _

private def pairedIndex {d k : ℕ} (I : Fin k → Fin d) :
    Fin (2 * k) → Fin (2 * d) := fun j =>
  ⟨2 * (I ⟨j.val / 2, by omega⟩).val + j.val % 2, by
    have := (I ⟨j.val / 2, by omega⟩).isLt
    omega⟩

private theorem pairedIndex_cons {d k : ℕ} (i : Fin d) (I : Fin k → Fin d) :
    pairedIndex (Fin.cons i I) =
      (Fin.addCases (pairedIndex (fun _ : Fin 1 => i)) (pairedIndex I)) ∘
        (finCongr (by omega : 2 + 2 * k = 2 * (k + 1))).symm := by
  funext j
  obtain ⟨j, rfl⟩ := (finCongr (by omega : 2 + 2*k = 2*(k+1))).surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    apply Fin.ext
    change 2 * (Fin.cons (α := fun _ : Fin (k+1) => Fin d) i I
      ⟨j.val / 2, by omega⟩).val + j.val % 2 =
      2 * i.val + j.val % 2
    have hz : (⟨j.val / 2, by omega⟩ : Fin (k+1)) = 0 :=
      Fin.ext (by simp only [Fin.val_zero]; exact Nat.div_eq_of_lt j.isLt)
    rw [hz, Fin.cons_zero]
  · rw [Fin.addCases_right]
    apply Fin.ext
    change 2 * (Fin.cons (α := fun _ : Fin (k+1) => Fin d) i I
      ⟨(2+j.val) / 2, by omega⟩).val + (2+j.val) % 2 =
      2 * (I ⟨j.val / 2, by omega⟩).val + j.val % 2
    have hs : (⟨(2+j.val) / 2, by omega⟩ : Fin (k+1)) =
        Fin.succ ⟨j.val / 2, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hs, Fin.cons_succ]
    omega

private theorem elementaryCovector_finCongr {d k m q : ℕ}
    (b : Module.Basis (Fin d) ℝ (Model k →L[ℝ] ℝ))
    (h : m = q) (I : Fin m → Fin d) :
    domDomCongr (finCongr h) (elementaryCovector b I) =
      elementaryCovector b (I ∘ (finCongr h).symm) := by
  subst q
  simp

private theorem wedgePower_sum_pairs {d : ℕ}
    (b : Module.Basis (Fin (2 * d)) ℝ (Model d →L[ℝ] ℝ)) (k : ℕ) :
    wedgePower (∑ i : Fin d, elementaryCovector b (pairedIndex (fun _ : Fin 1 => i))) k =
      ∑ I : Fin k → Fin d, elementaryCovector b (pairedIndex I) := by
  classical
  induction k with
  | zero =>
    ext v
    simp [wedgePower, elementaryCovector_apply]
    rfl
  | succ k ih =>
    rw [wedgePower, ih]
    have hs := (Fin.consEquiv (fun _ : Fin (k+1) => Fin d)).sum_comp
      (fun I => elementaryCovector b (pairedIndex I))
    rw [← hs, Fintype.sum_prod_type]
    have hw : wedgeProduct (m := 2) (n := 2*k)
        (∑ i : Fin d, elementaryCovector b (pairedIndex (fun _ : Fin 1 => i)))
        (∑ I : Fin k → Fin d, elementaryCovector b (pairedIndex I))
        (ContinuousLinearMap.mul ℝ ℝ) =
        ∑ i : Fin d, ∑ I : Fin k → Fin d,
          elementaryCovector b (Fin.addCases (pairedIndex (fun _ : Fin 1 => i))
            (pairedIndex I)) := by
      rw [← wedge_productL_apply]
      simp only [_root_.map_sum, _root_.sum_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro I _
      exact elementaryCovector_wedge b _ _
    rw [hw]
    rw [domDomCongr_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [domDomCongr_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [elementaryCovector_finCongr]
    change elementaryCovector b _ = elementaryCovector b (pairedIndex (Fin.cons i I))
    rw [pairedIndex_cons]

private def pairEquiv (d : ℕ) : Fin d × Fin 2 ≃ Fin (2 * d) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm d 2))

private def pairedPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (2 * d)) :=
  (pairEquiv d).permCongr (Equiv.prodCongr σ (Equiv.refl (Fin 2)))

private theorem pairedPerm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    ⇑(pairedPerm σ) = pairedIndex σ := by
  funext j
  apply Fin.ext
  change j.val % 2 + 2 * (σ ⟨j.val / 2, by omega⟩).val =
    2 * (σ ⟨j.val / 2, by omega⟩).val + j.val % 2
  omega

private theorem pairedPerm_sign {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm.sign (pairedPerm σ) = 1 := by
  rw [pairedPerm, Equiv.Perm.sign_permCongr]
  change Equiv.Perm.sign (Equiv.prodCongrLeft (fun _ : Fin 2 => σ)) = 1
  rw [Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two]
  exact Int.units_mul_self _

private theorem pairedIndex_even {d k : ℕ} (I : Fin k → Fin d) (i : Fin k) :
    pairedIndex I ⟨2*i.val, by omega⟩ = ⟨2*(I i).val, by have := (I i).isLt; omega⟩ := by
  apply Fin.ext
  simp [pairedIndex]

private theorem elementaryCovector_pair_zero {d k : ℕ}
    (b : Module.Basis (Fin (2 * d)) ℝ (Model d →L[ℝ] ℝ))
    {I : Fin k → Fin d} (hI : ¬Function.Injective I) :
    elementaryCovector b (pairedIndex I) = 0 := by
  classical
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hI
  ext v
  rw [elementaryCovector_apply]
  change Matrix.det _ = 0
  apply Matrix.det_zero_of_row_eq (i := ⟨2*i.val, by omega⟩)
    (j := ⟨2*j.val, by omega⟩)
  · intro h
    apply hne
    apply Fin.ext
    have hh := congrArg Fin.val h
    change 2*i.val = 2*j.val at hh
    omega
  · funext c
    rw [pairedIndex_even, pairedIndex_even]
    congr 1
    apply congrArg b
    apply Fin.ext
    exact congrArg (fun z : Fin d => 2*z.val) hij

private theorem elementaryCovector_pairedPerm {d : ℕ}
    (b : Module.Basis (Fin (2 * d)) ℝ (Model d →L[ℝ] ℝ)) (σ : Equiv.Perm (Fin d)) :
    elementaryCovector b (pairedIndex σ) = elementaryCovector b id := by
  rw [← pairedPerm_apply]
  have h := elementaryCovector_comp_perm b (id : Fin (2 * d) → Fin (2 * d)) (pairedPerm σ)
  simpa [pairedPerm_sign] using h

/-- The top wedge power of a sum of independent oriented coordinate pairs has the
literal factorial normalization of the native alternating wedge. -/
private theorem wedgePower_sum_pairs_top {d : ℕ}
    (b : Module.Basis (Fin (2 * d)) ℝ (Model d →L[ℝ] ℝ)) :
    wedgePower (∑ i : Fin d, elementaryCovector b (pairedIndex (fun _ : Fin 1 => i))) d =
      (d.factorial : ℝ) • elementaryCovector b id := by
  classical
  rw [wedgePower_sum_pairs]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun I : Fin d → Fin d => Function.Bijective I)]
  have hz : (∑ I : {I : Fin d → Fin d // ¬Function.Bijective I},
      elementaryCovector b (pairedIndex I.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro I _
    exact elementaryCovector_pair_zero b (fun hi => I.property
      (Finite.injective_iff_bijective.mp hi))
  rw [hz, add_zero]
  have he := (Equiv.bijectiveEquiv (α := Fin d) (β := Fin d)).symm.sum_comp
    (fun I => elementaryCovector b (pairedIndex I.val))
  rw [← he]
  change (∑ σ : Equiv.Perm (Fin d), elementaryCovector b (pairedIndex σ)) = _
  simp only [elementaryCovector_pairedPerm, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

private theorem realBasis_repr_even (n : ℕ) (v : Model (n + 1)) (i : Fin (n + 1)) :
    (realBasis n).repr v ⟨2*i.val, by omega⟩ = (v i).re := by
  rw [OrthonormalBasis.repr_apply_apply, realBasis_apply]
  simp [realFrame, basisVector, PiLp.inner_apply, apply_ite]

private theorem realBasis_repr_odd (n : ℕ) (v : Model (n + 1)) (i : Fin (n + 1)) :
    (realBasis n).repr v ⟨2*i.val+1, by omega⟩ = (v i).im := by
  rw [OrthonormalBasis.repr_apply_apply, realBasis_apply]
  have hq : (2*i.val+1) / 2 = i.val := by omega
  simp [realFrame, basisVector, PiLp.inner_apply, complexJ_apply, hq, apply_ite]

private def adaptedBasis {n : ℕ} (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1)) :
    Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)) :=
  (realBasis n).toBasis.map (e.symm.restrictScalars ℝ)

private theorem adaptedDual_even {n : ℕ} (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1))
    (v : Model (n + 1)) (i : Fin (n + 1)) :
    (adaptedBasis e).cDualBasis ⟨2*i.val, by omega⟩ v = (e v i).re := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  change (adaptedBasis e).dualBasis ⟨2*i.val, by omega⟩ v = _
  rw [Module.Basis.dualBasis_apply]
  rw [adaptedBasis, Module.Basis.map_repr]
  change (realBasis n).toBasis.repr (e v) ⟨2*i.val, by omega⟩ = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply]
  exact realBasis_repr_even n (e v) i

private theorem adaptedDual_odd {n : ℕ} (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1))
    (v : Model (n + 1)) (i : Fin (n + 1)) :
    (adaptedBasis e).cDualBasis ⟨2*i.val+1, by omega⟩ v = (e v i).im := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  change (adaptedBasis e).dualBasis ⟨2*i.val+1, by omega⟩ v = _
  rw [Module.Basis.dualBasis_apply]
  rw [adaptedBasis, Module.Basis.map_repr]
  change (realBasis n).toBasis.repr (e v) ⟨2*i.val+1, by omega⟩ = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply]
  exact realBasis_repr_odd n (e v) i

private theorem adaptedPair_apply {n : ℕ}
    (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1)) (i : Fin (n + 1))
    (v w : Model (n + 1)) :
    elementaryCovector (adaptedBasis e).cDualBasis
      (pairedIndex (fun _ : Fin 1 => i)) ![v,w] =
      (e v i).re * (e w i).im - (e w i).re * (e v i).im := by
  have hi : pairedIndex (fun _ : Fin 1 => i) =
      ![⟨2*i.val, by omega⟩, ⟨2*i.val+1, by omega⟩] := by
    ext j
    fin_cases j <;> rfl
  rw [hi, elementaryCovector_apply, Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [adaptedDual_even, adaptedDual_even, adaptedDual_odd, adaptedDual_odd]

private theorem fundamentalForm_eq_pairs {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω)
    (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1))
    (he : ∀ v w : Model (n + 1), g.inner x v w = inner ℝ (e v) (e w)) :
    fundamentalForm g x = ∑ i : Fin (n + 1),
      elementaryCovector (adaptedBasis e).cDualBasis (pairedIndex (fun _ : Fin 1 => i)) := by
  classical
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, fundamentalForm_apply hg hx, ContinuousAlternatingMap.sum_apply]
  have heJ : e (complexJ (n + 1) (v 0)) = complexJ (n + 1) (e (v 0)) :=
    e.map_smul Complex.I (v 0)
  rw [he, heJ]
  simp only [PiLp.inner_apply, adaptedPair_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [complexJ_apply]
  ring

private theorem topCoeff_adapted {n : ℕ}
    (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1)) :
    topCoeff (n := n) rfl (elementaryCovector (adaptedBasis e).cDualBasis id) =
      LinearMap.det (e.toLinearMap.restrictScalars ℝ) := by
  rw [topCoeff, elementaryCovector_apply]
  rw [← LinearMap.det_toMatrix (realBasis n).toBasis]
  congr 1
  ext i j
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  change (adaptedBasis e).dualBasis i (realFrame n _ rfl j) = _
  rw [Module.Basis.dualBasis_apply, adaptedBasis, Module.Basis.map_repr,
    LinearMap.toMatrix_apply]
  change (realBasis n).toBasis.repr (e (realFrame n _ rfl j)) i =
    (realBasis n).toBasis.repr (e (realBasis n j)) i
  rw [realBasis_apply]

/-- The literal native top wedge is N! times the actual positive real Gram density. -/
theorem topCoeff_wedgePower {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω} (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω) :
    topCoeff (n := n) rfl (wedgePower (fundamentalForm g x) (n + 1)) =
      ((n + 1).factorial : ℝ) * density g x := by
  obtain ⟨e, he⟩ := exists_hermitian_normalizingEquiv hg hx
  rw [fundamentalForm_eq_pairs hg hx e he, wedgePower_sum_pairs_top]
  change ((n + 1).factorial : ℝ) *
    topCoeff (n := n) rfl (elementaryCovector (adaptedBasis e).cDualBasis id) = _
  rw [topCoeff_adapted, density_eq_det_normalizingEquiv g x e he]

private def diagonalMap {d : ℕ} (B : Module.Basis (Fin (2 * d)) ℝ (Model d))
    (s : Fin (2 * d) → ℝ) : Model d →L[ℝ] Model d :=
  (B.constr ℝ (fun i => s i • B i)).toContinuousLinearMap

private theorem diagonalMap_basis {d : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (s : Fin (2 * d) → ℝ) (i : Fin (2 * d)) :
    diagonalMap B s (B i) = s i • B i := B.constr_basis ℝ _ i

private theorem dual_diagonalMap {d : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (s : Fin (2 * d) → ℝ)
    (i : Fin (2 * d)) (v : Model d) :
    B.cDualBasis i (diagonalMap B s v) = s i * B.cDualBasis i v := by
  classical
  have h : (B.cDualBasis i).toLinearMap.comp (diagonalMap B s).toLinearMap =
      s i • (B.cDualBasis i).toLinearMap := by
    apply B.ext
    intro j
    change B.cDualBasis i (diagonalMap B s (B j)) = s i * B.cDualBasis i (B j)
    rw [diagonalMap_basis, map_smul, Module.Basis.cDualBasis_apply_self]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  exact congrArg (fun L : Model d →ₗ[ℝ] ℝ => L v) h

private theorem elementaryCovector_comp_diagonal {d k : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (s : Fin (2 * d) → ℝ)
    (I : Fin k → Fin (2 * d)) :
    (elementaryCovector B.cDualBasis I).compContinuousLinearMap (diagonalMap B s) =
      (∏ i, s (I i)) • elementaryCovector B.cDualBasis I := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    elementaryCovector_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Function.comp_apply, dual_diagonalMap]
  exact Matrix.det_mul_column _ _

private theorem topForm_diagonalMap {d : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (s : Fin (2 * d) → ℝ)
    (F : RealForm d (2 * d)) :
    F (diagonalMap B s ∘ B) = (∏ i, s i) * F B := by
  have he : diagonalMap B s ∘ B = fun i => s i • B i := by
    funext i
    exact diagonalMap_basis B s i
  rw [he]
  exact F.toAlternatingMap.map_smul_univ s B

private def pairSign {d : ℕ} (i : Fin d) (j : Fin (2 * d)) : ℝ :=
  if j.val / 2 = i.val then -1 else 1

private theorem pairSign_prod {d : ℕ} (i : Fin d) :
    ∏ j, pairSign i j = 1 := by
  classical
  rw [← (pairEquiv d).prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro j _
  rw [Fin.prod_univ_two]
  have h0 : ((pairEquiv d) (j, 0)).val / 2 = j.val := by
    change (0 + 2*j.val) / 2 = j.val
    omega
  have h1 : ((pairEquiv d) (j, 1)).val / 2 = j.val := by
    change (1 + 2*j.val) / 2 = j.val
    omega
  simp only [pairSign, h0, h1]
  split_ifs <;> norm_num

/-- Pullback commutes with every literal native wedge power. -/
theorem wedgePower_comp {d : ℕ} (a : RealForm d 2) (L : Model d →L[ℝ] Model d) (k : ℕ) :
    (wedgePower a k).compContinuousLinearMap L =
      wedgePower (a.compContinuousLinearMap L) k := by
  induction k with
  | zero => exact DifferentialForm.constOfIsEmpty_compContinuousLinearMap _ _
  | succ k ih =>
    rw [wedgePower, wedgePower, DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialForm.wedge_product_compContinuousLinearMap, ih]

private def pairedForm {d : ℕ} (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) :
    RealForm d 2 :=
  ∑ i : Fin d, elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => i))

private theorem pairedForm_comp_pairSign {d : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (i : Fin d) :
    (pairedForm B).compContinuousLinearMap (diagonalMap B (pairSign i)) = pairedForm B := by
  classical
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, pairedForm,
    ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun F : RealForm d 2 => F v)
    (elementaryCovector_comp_diagonal B (pairSign i) (pairedIndex (fun _ : Fin 1 => j)))
  have hp : (∏ k : Fin 2, pairSign i (pairedIndex (fun _ : Fin 1 => j) k)) = 1 := by
    rw [Fin.prod_univ_two]
    simp only [pairedIndex, pairSign]
    have h0 : (2*j.val) / 2 = j.val := by omega
    have h1 : (2*j.val+1) / 2 = j.val := by omega
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_mod, Nat.one_mod, Nat.reduceMul,
      add_zero, h0, h1]
    split_ifs <;> norm_num
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hp, one_smul] using h

private def basisTrace {n : ℕ} (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (α : RealForm (n + 1) 2) : ℝ :=
  domDomCongr (finCongr (by omega : 2 + 2*n = 2 * (n + 1)))
    (α ∧[ℝ] wedgePower (pairedForm B) n) B

private theorem basisTrace_smul {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (r : ℝ) (α : RealForm (n + 1) 2) : basisTrace B (r • α) = r * basisTrace B α := by
  simp [basisTrace, smul_wedge, domDomCongr_smul]

private theorem basisTrace_comp_pairSign {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (i : Fin (n + 1)) (α : RealForm (n + 1) 2) :
    basisTrace B (α.compContinuousLinearMap (diagonalMap B (pairSign i))) = basisTrace B α := by
  let L := diagonalMap B (pairSign i)
  let F : RealForm (n + 1) (2 * (n + 1)) :=
    domDomCongr (finCongr (by omega : 2 + 2*n = 2 * (n + 1)))
      (α ∧[ℝ] wedgePower (pairedForm B) n)
  have he : F.compContinuousLinearMap L =
      domDomCongr (finCongr (by omega : 2 + 2*n = 2 * (n + 1)))
        ((α.compContinuousLinearMap L) ∧[ℝ] wedgePower (pairedForm B) n) := by
    dsimp only [F]
    rw [DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialForm.wedge_product_compContinuousLinearMap, wedgePower_comp,
      pairedForm_comp_pairSign]
  have hv := congrArg (fun H : RealForm (n + 1) (2 * (n + 1)) => H B) he
  change F (L ∘ B) = basisTrace B (α.compContinuousLinearMap L) at hv
  rw [← hv, topForm_diagonalMap, pairSign_prod, one_mul]
  rfl

private theorem basisTrace_offDiagonal {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (a b : Fin (2 * (n + 1))) (hab : a.val / 2 ≠ b.val / 2) :
    basisTrace B (elementaryCovector B.cDualBasis ![a,b]) = 0 := by
  let i : Fin (n + 1) := ⟨a.val / 2, by omega⟩
  have hs : (∏ j : Fin 2, pairSign i (![a,b] j)) = -1 := by
    rw [Fin.prod_univ_two]
    simp [pairSign, i, Ne.symm hab]
  have he := elementaryCovector_comp_diagonal B (pairSign i) ![a,b]
  rw [hs] at he
  have ht := basisTrace_comp_pairSign B i (elementaryCovector B.cDualBasis ![a,b])
  rw [he, basisTrace_smul] at ht
  linarith

private def permutationMap {d : ℕ} (B : Module.Basis (Fin (2 * d)) ℝ (Model d))
    (p : Equiv.Perm (Fin (2 * d))) : Model d →L[ℝ] Model d :=
  (B.constr ℝ (fun i => B (p i))).toContinuousLinearMap

private theorem permutationMap_basis {d : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d))
    (p : Equiv.Perm (Fin (2 * d))) (i : Fin (2 * d)) :
    permutationMap B p (B i) = B (p i) := B.constr_basis ℝ _ i

private theorem dual_permutationMap {d : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (p : Equiv.Perm (Fin (2 * d)))
    (i : Fin (2 * d)) (v : Model d) :
    B.cDualBasis i (permutationMap B p v) = B.cDualBasis (p.symm i) v := by
  classical
  have h : (B.cDualBasis i).toLinearMap.comp (permutationMap B p).toLinearMap =
      (B.cDualBasis (p.symm i)).toLinearMap := by
    apply B.ext
    intro j
    change B.cDualBasis i (permutationMap B p (B j)) = B.cDualBasis (p.symm i) (B j)
    rw [permutationMap_basis, Module.Basis.cDualBasis_apply_self,
      Module.Basis.cDualBasis_apply_self]
    simp only [Equiv.symm_apply_eq]
  exact congrArg (fun L : Model d →ₗ[ℝ] ℝ => L v) h

private theorem elementaryCovector_comp_permutation {d k : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (p : Equiv.Perm (Fin (2 * d)))
    (I : Fin k → Fin (2 * d)) :
    (elementaryCovector B.cDualBasis I).compContinuousLinearMap (permutationMap B p) =
      elementaryCovector B.cDualBasis (p.symm ∘ I) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    elementaryCovector_apply, Function.comp_apply, dual_permutationMap]

private theorem pairedPerm_pair {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d)
    (j : Fin 2) : pairedPerm σ (pairedIndex (fun _ : Fin 1 => i) j) =
      pairedIndex (fun _ : Fin 1 => σ i) j := by
  rw [pairedPerm_apply]
  apply Fin.ext
  change 2 * (σ ⟨(2 * i.val + j.val % 2) / 2, by omega⟩).val +
    (2 * i.val + j.val % 2) % 2 = 2 * (σ i).val + j.val % 2
  have he : (⟨(2 * i.val + j.val % 2) / 2, by omega⟩ : Fin d) = i := by
    apply Fin.ext
    change (2 * i.val + j.val % 2) / 2 = i.val
    omega
  rw [he]
  omega

private theorem pairedPerm_symm_pair {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (pairedPerm σ).symm ∘ pairedIndex (fun _ : Fin 1 => i) =
      pairedIndex (fun _ : Fin 1 => σ.symm i) := by
  funext j
  apply (pairedPerm σ).injective
  rw [Function.comp_apply, Equiv.apply_symm_apply, pairedPerm_pair, Equiv.apply_symm_apply]

private theorem pairedForm_comp_pairedPerm {d : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (σ : Equiv.Perm (Fin d)) :
    (pairedForm B).compContinuousLinearMap (permutationMap B (pairedPerm σ)) =
      pairedForm B := by
  classical
  ext v
  change (∑ i : Fin d, elementaryCovector B.cDualBasis
      (pairedIndex (fun _ : Fin 1 => i))) (permutationMap B (pairedPerm σ) ∘ v) = _
  simp only [ContinuousAlternatingMap.sum_apply]
  have he : ∀ i : Fin d, elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => i))
      (permutationMap B (pairedPerm σ) ∘ v) =
      elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => σ.symm i)) v := by
    intro i
    have h := elementaryCovector_comp_permutation B (pairedPerm σ)
      (pairedIndex (fun _ : Fin 1 => i))
    rw [pairedPerm_symm_pair] at h
    exact congrArg (fun F : RealForm d 2 => F v) h
  simp_rw [he]
  simp only [pairedForm, ContinuousAlternatingMap.sum_apply]
  change (∑ i : Fin d, elementaryCovector B.cDualBasis
      (pairedIndex (fun _ : Fin 1 => σ.symm i)) v) =
    ∑ i : Fin d, elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => i)) v
  exact σ.symm.sum_comp (fun i : Fin d =>
    elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => i)) v)

private theorem basisTrace_comp_pairedPerm {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (σ : Equiv.Perm (Fin (n + 1))) (α : RealForm (n + 1) 2) :
    basisTrace B (α.compContinuousLinearMap (permutationMap B (pairedPerm σ))) =
      basisTrace B α := by
  let L := permutationMap B (pairedPerm σ)
  let F : RealForm (n + 1) (2 * (n + 1)) :=
    domDomCongr (finCongr (by omega : 2 + 2*n = 2 * (n + 1)))
      (α ∧[ℝ] wedgePower (pairedForm B) n)
  have he : F.compContinuousLinearMap L =
      domDomCongr (finCongr (by omega : 2 + 2*n = 2 * (n + 1)))
        ((α.compContinuousLinearMap L) ∧[ℝ] wedgePower (pairedForm B) n) := by
    dsimp only [F]
    rw [DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialForm.wedge_product_compContinuousLinearMap, wedgePower_comp,
      pairedForm_comp_pairedPerm]
  have hv := congrArg (fun H : RealForm (n + 1) (2 * (n + 1)) => H B) he
  change F (L ∘ B) = basisTrace B (α.compContinuousLinearMap L) at hv
  have hL : L ∘ B = B ∘ pairedPerm σ := by
    funext i
    exact permutationMap_basis B (pairedPerm σ) i
  rw [← hv, hL]
  change F.toAlternatingMap (B ∘ pairedPerm σ) = _
  rw [F.toAlternatingMap.map_perm, pairedPerm_sign, one_smul]
  rfl

private def basisTraceL {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1))) :
    RealForm (n + 1) 2 →ₗ[ℝ] ℝ where
  toFun := basisTrace B
  map_add' α β := by simp [basisTrace, add_wedge, domDomCongr_add]
  map_smul' r α := basisTrace_smul B r α

private theorem basisTrace_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (α : ι → RealForm (n + 1) 2) :
    basisTrace B (∑ i, α i) = ∑ i, basisTrace B (α i) := by
  exact _root_.map_sum (basisTraceL B) α Finset.univ

private theorem basisTrace_pair_eq {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (i j : Fin (n + 1)) :
    basisTrace B (elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => i))) =
      basisTrace B (elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => j))) := by
  classical
  have h := basisTrace_comp_pairedPerm B (Equiv.swap i j)
    (elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => j)))
  rw [elementaryCovector_comp_permutation, pairedPerm_symm_pair] at h
  simpa only [Equiv.symm_swap, Equiv.swap_apply_right] using h

private theorem basisTrace_pairedForm {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1))) :
    basisTrace B (pairedForm B) = ((n + 1).factorial : ℝ) := by
  change wedgePower (pairedForm B) (n + 1) B = _
  rw [pairedForm, wedgePower_sum_pairs_top]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, elementaryCovector_apply,
    Function.id_def, Module.Basis.cDualBasis_apply_self]
  have hm : (fun i j : Fin (2 * (n + 1)) => if i = j then (1 : ℝ) else 0) = (1 : Matrix _ _ ℝ) := by
    ext i j
    simp [Matrix.one_apply]
  rw [hm, Matrix.det_one, mul_one]

private theorem basisTrace_pair {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (i : Fin (n + 1)) :
    basisTrace B (elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => i))) =
      (n.factorial : ℝ) := by
  have h := basisTrace_pairedForm B
  unfold pairedForm at h
  rw [basisTrace_sum] at h
  have he : ∀ j : Fin (n + 1), basisTrace B
      (elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => j))) =
      basisTrace B (elementaryCovector B.cDualBasis (pairedIndex (fun _ : Fin 1 => i))) :=
    fun j => basisTrace_pair_eq B j i
  simp_rw [he] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul] at h
  have hp : (0 : ℝ) < n + 1 := by positivity
  norm_num only [Nat.cast_add, Nat.cast_one] at h
  nlinarith

private theorem pairedIndex_vector {d : ℕ} (i : Fin d) :
    pairedIndex (fun _ : Fin 1 => i) =
      ![⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩] := by
  funext j
  fin_cases j <;> rfl

private theorem elementary_pair_eval {d : ℕ}
    (B : Module.Basis (Fin (2 * d)) ℝ (Model d)) (a b : Fin (2 * d))
    (hab : a < b) (j : Fin d) :
    elementaryCovector B.cDualBasis ![a,b] (B ∘ pairedIndex (fun _ : Fin 1 => j)) =
      if a = ⟨2 * j.val, by omega⟩ ∧ b = ⟨2 * j.val + 1, by omega⟩ then 1 else 0 := by
  classical
  rw [pairedIndex_vector, elementaryCovector_apply, Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply,
    Module.Basis.cDualBasis_apply_self]
  have hrev : ¬(a = ⟨2 * j.val + 1, by omega⟩ ∧ b = ⟨2 * j.val, by omega⟩) := by
    rintro ⟨ha,hb⟩
    have hv := hab
    rw [ha,hb] at hv
    change 2 * j.val + 1 < 2 * j.val at hv
    omega
  split_ifs <;> simp_all

private def diagonalTraceL {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1))) :
    RealForm (n + 1) 2 →ₗ[ℝ] ℝ where
  toFun α := (n.factorial : ℝ) * ∑ i : Fin (n + 1),
    α (B ∘ pairedIndex (fun _ : Fin 1 => i))
  map_add' α β := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' r α := by simp [Finset.mul_sum, mul_left_comm]

private theorem basisTrace_formula {n : ℕ}
    (B : Module.Basis (Fin (2 * (n + 1))) ℝ (Model (n + 1)))
    (α : RealForm (n + 1) 2) :
    basisTrace B α = (n.factorial : ℝ) * ∑ i : Fin (n + 1),
      α (B ∘ pairedIndex (fun _ : Fin 1 => i)) := by
  classical
  have h : basisTraceL B = diagonalTraceL B := by
    apply (elementaryCovectorBasis (k := 2) B).ext
    intro I
    rw [elementaryCovectorBasis_apply]
    change basisTrace B (elementaryCovector B.cDualBasis I) =
      (n.factorial : ℝ) * ∑ j : Fin (n + 1),
        elementaryCovector B.cDualBasis I (B ∘ pairedIndex (fun _ : Fin 1 => j))
    have hI : (I : Fin 2 → Fin (2 * (n + 1))) = ![I 0, I 1] := by
      funext k
      fin_cases k <;> rfl
    have hab : I 0 < I 1 := I.strictMono (by decide)
    rw [hI]
    simp_rw [elementary_pair_eval B (I 0) (I 1) hab]
    by_cases hs : (I 0).val / 2 = (I 1).val / 2
    · let i : Fin (n + 1) := ⟨(I 0).val / 2, by omega⟩
      have ha : I 0 = (⟨2 * i.val, by omega⟩ : Fin (2 * (n + 1))) := by
        apply Fin.ext
        dsimp only [i]
        have hab' : (I 0).val < (I 1).val := hab
        omega
      have hb : I 1 = (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (n + 1))) := by
        apply Fin.ext
        dsimp only [i]
        have hab' : (I 0).val < (I 1).val := hab
        omega
      rw [ha, hb, ← pairedIndex_vector, basisTrace_pair]
      have he : ∀ j : Fin (n + 1),
          ((⟨2 * i.val, by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * j.val, by omega⟩ ∧
            (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * j.val + 1, by omega⟩)
            ↔ i = j := by
        intro j
        constructor
        · intro h
          apply Fin.ext
          have hv := congrArg Fin.val h.1
          change 2 * i.val = 2 * j.val at hv
          omega
        · intro h
          subst j
          exact ⟨rfl,rfl⟩
      simp_rw [he]
      simp
    · rw [basisTrace_offDiagonal B (I 0) (I 1) hs]
      have he : ∀ j : Fin (n + 1),
          ¬(I 0 = (⟨2 * j.val, by omega⟩ : Fin (2 * (n + 1))) ∧
            I 1 = (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (n + 1)))) := by
        intro j hj
        apply hs
        rw [hj.1,hj.2]
        change (2 * j.val) / 2 = (2 * j.val + 1) / 2
        omega
      simp [he]
  exact congrArg (fun L : RealForm (n + 1) 2 →ₗ[ℝ] ℝ => L α) h

private theorem topCoeff_eq_adapted {n : ℕ}
    (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1)) (F : RealForm (n + 1) (2 * (n + 1))) :
    topCoeff rfl F = LinearMap.det (e.toLinearMap.restrictScalars ℝ) * F (adaptedBasis e) := by
  let B := adaptedBasis e
  let E := elementaryCovector B.cDualBasis (id : Fin (2 * (n + 1)) → Fin (2 * (n + 1)))
  have hE : E B = 1 := by
    simp only [E, elementaryCovector_apply, Function.id_def,
      Module.Basis.cDualBasis_apply_self]
    have hm : (fun i j : Fin (2 * (n + 1)) => if i = j then (1 : ℝ) else 0) =
        (1 : Matrix _ _ ℝ) := by ext i j; simp [Matrix.one_apply]
    rw [hm, Matrix.det_one]
  have he : F.toAlternatingMap = (F B) • E.toAlternatingMap := by
    rw [F.toAlternatingMap.eq_smul_basis_det B, E.toAlternatingMap.eq_smul_basis_det B]
    change (F B) • B.det = (F B) • ((E B) • B.det)
    rw [hE, one_smul]
  have hv := DFunLike.congr_fun he (realFrame n _ rfl)
  change topCoeff rfl F = F B * topCoeff rfl E at hv
  rw [topCoeff_adapted] at hv
  exact hv.trans (mul_comm _ _)

private theorem adaptedBasis_pair {n : ℕ}
    (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1)) (i : Fin (n + 1)) :
    (adaptedBasis e) ∘ pairedIndex (fun _ : Fin 1 => i) =
      ![e.symm (basisVector (n + 1) i), complexJ (n + 1) (e.symm (basisVector (n + 1) i))] := by
  rw [pairedIndex_vector]
  funext j
  fin_cases j
  · simp [adaptedBasis, realBasis_apply, realFrame]
  · have hq : (2 * i.val + 1) / 2 = i.val := by omega
    simp [adaptedBasis, realBasis_apply, realFrame, hq, complexJ_apply]

/-- The native cofactor trace in a genuine Hermitian normalizing frame. -/
theorem weightedTrace_eq_normalizedSum {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω)
    (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1))
    (he : ∀ v w : Model (n + 1), g.inner x v w = inner ℝ (e v) (e w))
    (α : RealForm (n + 1) 2) :
    weightedTrace (weight g x) α = (n.factorial : ℝ) * density g x *
      ∑ i : Fin (n + 1), α ![e.symm (basisVector (n + 1) i),
        complexJ (n + 1) (e.symm (basisVector (n + 1) i))] := by
  let F : RealForm (n + 1) (2 * (n + 1)) :=
    domDomCongr (finCongr (by omega : 2 + 2*n = 2 * (n + 1)))
      (α ∧[ℝ] weight g x)
  have ht : weightedTrace (weight g x) α = topCoeff rfl F := by
    rfl
  rw [ht, topCoeff_eq_adapted e]
  have hF : F (adaptedBasis e) = basisTrace (adaptedBasis e) α := by
    dsimp only [F, weight, basisTrace]
    rw [fundamentalForm_eq_pairs hg hx e he]
    rfl
  rw [hF, basisTrace_formula, ← density_eq_det_normalizingEquiv g x e he]
  have hs : (∑ i : Fin (n + 1), α ((adaptedBasis e) ∘
      pairedIndex (fun _ : Fin 1 => i))) =
      ∑ i : Fin (n + 1), α ![e.symm (basisVector (n + 1) i),
        complexJ (n + 1) (e.symm (basisVector (n + 1) i))] := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg α (adaptedBasis_pair e i)
  rw [hs]
  ring

/-- Every actual Hermitian metric produces the native positive weight ωⁿ. -/
theorem positiveWeight {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω} (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω) :
    PositiveWeight (weight g x) := by
  refine ⟨weight_comp_complexJ hg hx, ?_⟩
  intro α _ hα
  obtain ⟨e,he⟩ := exists_hermitian_normalizingEquiv hg hx
  rw [weightedTrace_eq_normalizedSum hg hx e he]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (density_pos g hx).le)
    (Finset.sum_nonneg (fun i _ => hα _))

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

private theorem dCMap_eval {n : ℕ} (p : Model n →L[ℝ] ℝ) (v : Fin 1 → Model n) :
    dCMap n p v = -p (complexJ n (v 0)) / 2 := by
  simp [dCMap, ofSubsingletonLIE, ContinuousLinearMap.compL, ContinuousLinearMap.flip]
  ring

private theorem pair_form_apply {n : ℕ} (p q : Model n →L[ℝ] ℝ) (u v : Model n) :
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
      dCMap n q) ![u, v] = (-p u * q (complexJ n v) + p v * q (complexJ n u)) / 2 := by
  rw [wedge_one_apply]
  have he (w : Model n) :
      (ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ![w] = p w := rfl
  rw [he, he, dCMap_eval, dCMap_eval]
  simp only [Matrix.cons_val_zero]
  ring


private theorem inner_basisVector {d : ℕ} (v : Model d) (i : Fin d) :
    inner ℝ v (basisVector d i) = (v i).re := by
  simp [basisVector, PiLp.inner_apply, apply_ite]

private theorem inner_complexJ_basisVector {d : ℕ} (v : Model d) (i : Fin d) :
    inner ℝ v (complexJ d (basisVector d i)) = (v i).im := by
  simp [basisVector, PiLp.inner_apply, complexJ_apply, apply_ite]

private theorem real_inner_coordinates {d : ℕ} (v w : Model d) :
    inner ℝ v w = ∑ i : Fin d, ((v i).re * (w i).re + (v i).im * (w i).im) := by
  simp [PiLp.inner_apply, Complex.inner, mul_comm]


private def localSharp {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x : Ω) (p : Model (n + 1) →L[ℝ] ℝ) : Model (n + 1) := by
  exact metricSharp (metricOnOpen g) x p.toLinearMap

private theorem sharp_covector_coordinates {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} (g : LocalMetric n Ω) (x : Ω)
    (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1))
    (he : ∀ v w : Model (n + 1), g.inner x v w = inner ℝ (e v) (e w))
    (p : Model (n + 1) →L[ℝ] ℝ) (i : Fin (n + 1)) :
    p (e.symm (basisVector (n + 1) i)) =
      (e (localSharp g x p) i).re ∧
    p (complexJ (n + 1) (e.symm (basisVector (n + 1) i))) =
      (e (localSharp g x p) i).im := by
  have hi (v : Model (n + 1)) : p v =
      inner ℝ (e (localSharp g x p)) (e v) := by
    exact (inner_metricSharp (metricOnOpen g) x p.toLinearMap v).symm.trans
      (he (localSharp g x p) v)
  constructor
  · rw [hi, LinearEquiv.apply_symm_apply, inner_basisVector]
  · rw [hi]
    have hj : e (complexJ (n + 1) (e.symm (basisVector (n + 1) i))) =
        complexJ (n + 1) (basisVector (n + 1) i) := by
      simp only [complexJ_apply, map_smul, LinearEquiv.apply_symm_apply]
    rw [hj, inner_complexJ_basisVector]

/-- The weighted covector pairing is n! times the actual metric-dual pairing
and the physical Gram density, with no model-norm replacement. -/
theorem weightedPair_eq_metricSharp {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) (x : Ω) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair (weight g x) p q = (n.factorial : ℝ) * density g x *
      (metricOnOpen g).inner x
        (metricSharp (metricOnOpen g) x p.toLinearMap)
        (metricSharp (metricOnOpen g) x q.toLinearMap) := by
  change weightedPair (weight g x) p q = (n.factorial : ℝ) * density g x *
    pointInner g x (localSharp g x p) (localSharp g x q)
  obtain ⟨e,he⟩ := exists_hermitian_normalizingEquiv hg x.property
  rw [weightedPair, weightedTrace_eq_normalizedSum hg x.property e he]
  have hs : (∑ i : Fin (n + 1),
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
        dCMap (n + 1) q) ![e.symm (basisVector (n + 1) i),
          complexJ (n + 1) (e.symm (basisVector (n + 1) i))]) =
      (1 / 2 : ℝ) * pointInner g x (localSharp g x p) (localSharp g x q) := by
    have hm : pointInner g x (localSharp g x p) (localSharp g x q) =
        inner ℝ (e (localSharp g x p)) (e (localSharp g x q)) := he _ _
    rw [hm, real_inner_coordinates, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pair_form_apply, complexJ_complexJ, map_neg]
    rw [(sharp_covector_coordinates g x e he p i).1,
      (sharp_covector_coordinates g x e he p i).2,
      (sharp_covector_coordinates g x e he q i).1,
      (sharp_covector_coordinates g x e he q i).2]
    ring
  rw [hs]
  ring

private theorem gram_det_normalizing {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Model (n + 1)))
    (e : Model (n + 1) ≃ₗ[ℂ] Model (n + 1)) :
    Matrix.det (fun i j => inner ℝ (e (b i)) (e (b j))) =
      LinearMap.det (e.toLinearMap.restrictScalars ℝ) ^ 2 *
        Matrix.det (fun i j => inner ℝ (b i) (b j)) := by
  let H : LinearMap.BilinForm ℝ (Model (n + 1)) := innerₗ (Model (n + 1))
  let A := e.toLinearMap.restrictScalars ℝ
  have hL : (fun i j => inner ℝ (e (b i)) (e (b j))) =
      LinearMap.BilinForm.toMatrix b (H.comp A A) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hR : (fun i j => inner ℝ (b i) (b j)) =
      LinearMap.BilinForm.toMatrix b H := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hL, hR]
  rw [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix]
  ring

private def referenceMetric {n : ℕ} (Ω : TopologicalSpace.Opens (Model (n + 1))) :
    SmoothRiemannianMetric 𝓘(ℝ, Model (n + 1)) Ω :=
  (euclideanMetric (E := Model (n + 1))).restrictOpen Ω

private theorem referenceMetric_inner {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 1))) (x : Ω) (v w : Model (n + 1)) :
    (referenceMetric Ω).inner x v w = inner ℝ v w := rfl

private theorem volumeDensity_eq_density {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) (x : Ω) :
    let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
    let : SigmaCompactSpace Ω := inferInstance
    riemannianVolumeDensity (referenceMetric Ω) (metricOnOpen g) x = density g x := by
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let : SigmaCompactSpace Ω := inferInstance
  classical
  obtain ⟨e,he⟩ := exists_hermitian_normalizingEquiv hg x.property
  have hx : x ∈ (trivializationAt (Model (n + 1)) (TangentSpace 𝓘(ℝ, Model (n + 1))) x).baseSet :=
    mem_baseSet_trivializationAt _ _ x
  let b : Module.Basis (Fin (Module.finrank ℝ (Model (n + 1)))) ℝ (Model (n + 1)) := by
    exact DifferentialGeometry.Tensor.Coordinates.chartBasisFamily x hx
  have hb (i : Fin (Module.finrank ℝ (Model (n + 1)))) :
      b i = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
        (I := 𝓘(ℝ, Model (n + 1))) x i x :=
    DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply x hx i
  have hq : DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
      (referenceMetric Ω) x x = (fun i j => inner ℝ (b i) (b j)) := by
    ext i j
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
    rw [← hb, ← hb]
    rfl
  have hgM : DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
      (metricOnOpen g) x x = (fun i j => inner ℝ (e (b i)) (e (b j))) := by
    ext i j
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, ← hb, ← hb]
    exact he _ _
  dsimp only
  rw [riemannianVolumeDensity_apply_of_mem_chart_source
    (referenceMetric Ω) (metricOnOpen g) x (mem_chart_source (Model (n + 1)) x)]
  rw [chartDensity, chartDensity, hgM, hq, gram_det_normalizing,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (real_det_pos e).le]
  have hpos : 0 < Real.sqrt (Matrix.det (fun i j => inner ℝ (b i) (b j))) := by
    have hp := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos
      (referenceMetric Ω) x hx
    rw [hq] at hp
    exact Real.sqrt_pos.mpr hp
  rw [mul_div_cancel_right₀ _ (ne_of_gt hpos)]
  exact (density_eq_det_normalizingEquiv g x e he).symm

private theorem map_cast {X Y : Type*} [MeasurableSpace Y]
    {m m' : MeasurableSpace X} (h : m = m') (μ : @Measure X m') (f : X → Y) :
    @Measure.map X Y m _ f (Eq.mp (congrArg (fun t => @Measure X t) h.symm) μ) =
      @Measure.map X Y m' _ f μ := by
  subst m'
  rfl

private theorem map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) (μ : Measure X) (w : Y → ℝ≥0∞) :
    Measure.map f (μ.withDensity (fun x => w (f x))) = (Measure.map f μ).withDensity w := by
  ext A hA
  rw [Measure.map_apply hf.measurable hA, withDensity_apply _ (hf.measurable hA),
    withDensity_apply _ hA, hf.restrict_map μ A, hf.lintegral_map]

private theorem reference_volume_map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [m : MeasurableSpace E] [BorelSpace E]
    (Ω : TopologicalSpace.Opens E) :
    let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
    let : SigmaCompactSpace Ω := inferInstance
    @Measure.map Ω E (borel Ω) m Subtype.val
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := Ω)
        ((euclideanMetric (E := E)).restrictOpen Ω)) = (volume : Measure E).restrict Ω := by
  have hm : m = borel E := BorelSpace.measurable_eq
  subst m
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let : SigmaCompactSpace Ω := inferInstance
  dsimp only
  have h := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen
    (euclideanMetric (E := E)) Ω
  dsimp only at h
  rw [riemannianVolumeMeasure_euclideanMetric] at h
  exact h

/-- Pushforward of the actual local Riemannian volume, in the original Borel structure. -/
theorem physicalMeasure_map {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω} (hg : Hermitian g) :
    Measure.map (Subtype.val : Ω → Model (n + 1)) (physicalMeasure g) =
      (volume.restrict (Ω : Set (Model (n + 1)))).withDensity
        (fun x => ENNReal.ofReal (density g x)) := by
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let : SigmaCompactSpace Ω := inferInstance
  have hΩ : (inferInstance : MeasurableSpace Ω) = borel Ω := BorelSpace.measurable_eq
  unfold physicalMeasure
  rw [map_cast hΩ]
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  rw [riemannianVolumeMeasure_eq_withDensity (referenceMetric Ω) (metricOnOpen g)]
  have hd : (fun x : Ω => ENNReal.ofReal
      (riemannianVolumeDensity (referenceMetric Ω) (metricOnOpen g) x)) =
      (fun x : Ω => ENNReal.ofReal (density g x)) := by
    funext x
    rw [volumeDensity_eq_density hg x]
  rw [hd]
  have hf : MeasurableEmbedding (Subtype.val : Ω → Model (n + 1)) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  rw [map_density hf (riemannianVolumeMeasure (I := 𝓘(ℝ, Model (n + 1)))
    (M := Ω) (referenceMetric Ω)) (fun x => ENNReal.ofReal (density g x))]
  have href := reference_volume_map Ω
  dsimp only at href
  exact congrArg (fun μ : Measure (Model (n + 1)) =>
    μ.withDensity (fun x => ENNReal.ofReal (density g x))) href

private theorem mfderiv_open_restriction {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {u : Model (n + 1) → ℝ}
    (x : Ω) (hu : DifferentiableAt ℝ u (x : Model (n + 1))) :
    mfderiv 𝓘(ℝ, Model (n + 1)) 𝓘(ℝ, ℝ) (fun y : Ω => u y) x = fderiv ℝ u x := by
  have h := hu.hasFDerivAt.hasMFDerivAt.comp x
    (hasMFDerivAt_subtype_val (I := 𝓘(ℝ, Model (n + 1))) Ω x)
  calc
    _ = (fderiv ℝ u x).comp (ContinuousLinearMap.id ℝ (Model (n + 1))) := h.mfderiv
    _ = _ := by ext v; rfl

/-- Pointwise conversion uses the actual differential on the open subtype. -/
theorem weightedEnergy_eq_physicalEnergy {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {u : Model (n + 1) → ℝ} (x : Ω)
    (hu : DifferentiableAt ℝ u (x : Model (n + 1))) :
    weightedEnergy (weight g) u x =
      (n.factorial : ℝ) * density g x * physicalEnergy g u x := by
  have h := weightedPair_eq_metricSharp hg x (fderiv ℝ u x) (fderiv ℝ u x)
  have hd := mfderiv_open_restriction x hu
  have hg' : gradFun (metricOnOpen g) (fun y : Ω => u y) x =
      localSharp g x (fderiv ℝ u x) := by
    unfold gradFun
    rw [hd]
    rfl
  change weightedPair (weight g x) (fderiv ℝ u x) (fderiv ℝ u x) =
    (n.factorial : ℝ) * density g x * pointInner g x
      (gradFun (metricOnOpen g) (fun y : Ω => u y) x)
      (gradFun (metricOnOpen g) (fun y : Ω => u y) x)
  rw [hg']
  exact h

/-- The actual metric density is continuous in the original open-domain topology. -/
theorem continuousOn_density {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {g : LocalMetric n Ω} (hg : Hermitian g) : ContinuousOn (density g) Ω := by
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let : SigmaCompactSpace Ω := inferInstance
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (fun x : Ω => density g x) =
      riemannianVolumeDensity (referenceMetric Ω) (metricOnOpen g) := by
    funext x
    exact (volumeDensity_eq_density hg x).symm
  change Continuous (fun x : Ω => density g x)
  rw [he]
  exact (riemannianVolumeDensity_contMDiff (referenceMetric Ω) (metricOnOpen g)).continuous

private theorem physicalMeasure_map_restrict {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω} (hg : Hermitian g)
    {A : Set (Model (n + 1))} (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) :
    Measure.map (Subtype.val : Ω → Model (n + 1))
      ((physicalMeasure g).restrict (Subtype.val ⁻¹' A)) =
      (volume.restrict A).withDensity (fun x => ENNReal.ofReal (density g x)) := by
  have hv : MeasurableEmbedding (Subtype.val : Ω → Model (n + 1)) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  rw [← hv.restrict_map, physicalMeasure_map hg, restrict_withDensity hA,
    Measure.restrict_restrict hA, inter_eq_left.mpr hAΩ]

/-- Transport a literal physical integrand using its weighted Euclidean representative. -/
private theorem physical_weighted_transport {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω} (hg : Hermitian g)
    {A : Set (Model (n + 1))} (hA : MeasurableSet A) (hAΩ : A ⊆ Ω)
    (F : Model (n + 1) → ℝ) (H : Ω → ℝ) (c : ℝ) (hc : c ≠ 0)
    (he : ∀ x : Ω, (x : Model (n + 1)) ∈ A → F x = c * density g x * H x)
    (hF : Integrable F (volume.restrict A)) :
    Integrable H ((physicalMeasure g).restrict (Subtype.val ⁻¹' A)) ∧
    (∫ x : Ω, H x ∂(physicalMeasure g).restrict (Subtype.val ⁻¹' A)) =
      (1 / c) * ∫ x in A, F x := by
  classical
  let μ := (physicalMeasure g).restrict (Subtype.val ⁻¹' A)
  let H' : Model (n + 1) → ℝ := (Subtype.val : Ω → Model (n + 1)).extend H 0
  have hH' (x : Ω) : H' x = H x := Subtype.val_injective.extend_apply H 0 x
  have hv : MeasurableEmbedding (Subtype.val : Ω → Model (n + 1)) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hm : Measure.map (Subtype.val : Ω → Model (n + 1)) μ =
      (volume.restrict A).withDensity (fun x => ENNReal.ofReal (density g x)) :=
    physicalMeasure_map_restrict hg hA hAΩ
  have hd : AEMeasurable (fun x => ENNReal.ofReal (density g x)) (volume.restrict A) :=
    ((continuousOn_density hg).mono hAΩ).aemeasurable hA |>.ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume.restrict A, ENNReal.ofReal (density g x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have heq : (fun x => (ENNReal.ofReal (density g x)).toReal • H' x) =ᵐ[volume.restrict A]
      (fun x => (1 / c) * F x) := by
    filter_upwards [ae_restrict_mem hA] with x hx
    let y : Ω := ⟨x,hAΩ hx⟩
    have hh := hH' y
    have hfe := he y hx
    change H' x = H y at hh
    change F x = c * density g x * H y at hfe
    rw [ENNReal.toReal_ofReal (density_pos g y.property).le, smul_eq_mul, hh, hfe]
    dsimp only [y]
    field_simp
  have hi : Integrable H' (Measure.map (Subtype.val : Ω → Model (n + 1)) μ) := by
    rw [hm]
    apply (integrable_withDensity_iff_integrable_smul₀' hd hfin).mpr
    exact (hF.const_mul (1 / c)).congr heq.symm
  have hiH : Integrable H μ := by
    have h := hv.integrable_map_iff.mp hi
    have hh : H' ∘ (Subtype.val : Ω → Model (n + 1)) = H := funext hH'
    rwa [hh] at h
  refine ⟨hiH, ?_⟩
  have ht : (∫ x : Ω, H x ∂μ) = ∫ x, H' x ∂Measure.map (Subtype.val : Ω → Model (n + 1)) μ :=
    (integral_congr_ae (Filter.Eventually.of_forall hH')).symm.trans (hv.integral_map H').symm
  rw [ht, hm, integral_withDensity_eq_integral_toReal_smul₀ hd hfin]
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
    (realFrame n _ (by omega))).contDiff.comp_contDiffOn ((contDiffOn_wedge hα hT))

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


/-- Compact local cutoff conversion, without a global extension of the metric or the function. -/
theorem compact_physical_energy {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {u χ : Model (n + 1) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    Integrable (fun x : Ω => χ x ^ 2 * physicalEnergy g u x) (physicalMeasure g) ∧
    (∫ x : Ω, χ x ^ 2 * physicalEnergy g u x ∂physicalMeasure g) =
      (1 / (n.factorial : ℝ)) * ∫ x, χ x ^ 2 * weightedEnergy (weight g) u x := by
  have hd := local_fderiv_contDiff Ω.isOpen hu
  have hE : ContinuousOn (weightedEnergy (weight g) u) Ω :=
    (contDiffOn_weightedPair (contDiffOn_weight g) hd hd).continuousOn
  have hi : Integrable (fun x => χ x ^ 2 * weightedEnergy (weight g) u x) := by
    convert compact_mul_integrable Ω.isOpen hχ.continuous hc hs
      (hχ.continuous.continuousOn.mul hE) using 1
    ext x
    simp only [Pi.mul_apply]
    ring
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h := physical_weighted_transport hg Ω.isOpen.measurableSet (Subset.refl _)
    (fun x => χ x ^ 2 * weightedEnergy (weight g) u x)
    (fun x : Ω => χ x ^ 2 * physicalEnergy g u x) (n.factorial : ℝ) hn
    (fun x _ => by
      rw [weightedEnergy_eq_physicalEnergy hg x
        ((hu.contDiffAt (Ω.isOpen.mem_nhds x.property)).differentiableAt (by simp))]
      ring) (hi.mono_measure Measure.restrict_le_self)
  have hpre : (Subtype.val : Ω → Model (n + 1)) ⁻¹' (Ω : Set (Model (n + 1))) = univ := by
    ext x
    simp
  rw [hpre, Measure.restrict_univ] at h
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hs hx'))
  simp [hz]

/-- The physical energy is the squared length for the supplied positive metric. -/
theorem physicalEnergy_nonneg {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} (g : LocalMetric n Ω)
    (u : Model (n + 1) → ℝ) (x : Ω) : 0 ≤ physicalEnergy g u x :=
  metric_inner_self_nonneg (metricOnOpen g) x (gradFun (metricOnOpen g) (fun y : Ω => u y) x)

private theorem physical_sqrt_continuousOn {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω} (hg : Hermitian g)
    {U : Set (Model (n + 1))} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {u χ : Model (n + 1) → ℝ} (hu : ContDiffOn ℝ ∞ u U) (hχ : Continuous χ) :
    ContinuousOn (fun x : Ω => χ x * Real.sqrt (physicalEnergy g u x)) (Subtype.val ⁻¹' U) := by
  have hdu := local_fderiv_contDiff hU hu
  have hE : ContinuousOn (weightedEnergy (weight g) u) U :=
    (contDiffOn_weightedPair ((contDiffOn_weight g).mono hUΩ) hdu hdu).continuousOn
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  let F : Model (n + 1) → ℝ := fun x =>
    χ x * Real.sqrt (weightedEnergy (weight g) u x / ((n.factorial : ℝ) * density g x))
  have hFc : ContinuousOn F U :=
    hχ.continuousOn.mul ((hE.div (continuousOn_const.mul ((continuousOn_density hg).mono hUΩ))
      (fun x hx => mul_ne_zero hn (ne_of_gt (density_pos g (hUΩ hx))))).sqrt)
  have hcomp : ContinuousOn (fun x : Ω => F x) (Subtype.val ⁻¹' U) :=
    hFc.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
  apply hcomp.congr
  intro x hx
  have hd := weightedEnergy_eq_physicalEnergy hg x
    ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  dsimp only [F]
  rw [hd, mul_div_cancel_left₀ _ (mul_ne_zero hn (ne_of_gt (density_pos g x.property)))]

/-- The original logarithm has finite physical energy under the three actual form-mass bounds. -/
theorem uniform_physical_energy {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω} (hg : Hermitian g)
    (hclosed : ∀ x ∈ (Ω : Set (Model (n + 1))), _root_.extDeriv (fundamentalForm g) x = 0)
    {f : Model (n + 1) → ℂ} {ψ χ : Model (n + 1) → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    {ε₀ C₁ C₂ C₃ : ℝ} (hε₀ : 0 < ε₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hm : ∀ ε ∈ Ioc 0 ε₀,
      (∫ x, ClosedForm.positiveMass (weight g) χ f ψ ε x) ≤ C₁ ∧
      (∫ x, ClosedForm.curvatureMass (weight g) χ f ψ ε x) ≤ C₂ ∧
      (∫ x, ClosedForm.cutoffMass (weight g) χ f ψ ε x) ≤ C₃) :
    let μ := (physicalMeasure g).restrict {x : Ω | f x ≠ 0}
    MemLp (fun x : Ω => χ x * Real.sqrt (physicalEnergy g (logLimit f ψ) x)) 2 μ ∧
    Integrable (fun x : Ω => χ x ^ 2 * physicalEnergy g (logLimit f ψ) x) μ ∧
    (∫ x : Ω, χ x ^ 2 * physicalEnergy g (logLimit f ψ) x ∂μ) ≤
      4 / (n.factorial : ℝ) * (C₁ + C₂ + C₃) := by
  have hweighted := ClosedForm.uniform_energy Ω.isOpen (contDiffOn_weight g)
    (fun x hx => extDeriv_weight_eq_zero hclosed hx)
    (fun x hx => positiveWeight hg hx) hf hψ hχ hc hs hε₀ hC₁ hC₂ hC₃ hm
  let U : Set (Model (n + 1)) := Ω ∩ {x | f x ≠ 0}
  have hU : IsOpen U := hf.continuousOn.isOpen_inter_preimage
    Ω.isOpen isClosed_singleton.isOpen_compl
  have hℓ : ContDiffOn ℝ ∞ (logLimit f ψ) U :=
    (((contDiffOn_weightedNorm hf hψ).mono inter_subset_left).log
      (fun x hx => mt (weightedNorm_eq_zero f ψ x).mp hx.2)).neg
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have ht := physical_weighted_transport hg hU.measurableSet inter_subset_left
    (fun x => χ x ^ 2 * weightedEnergy (weight g) (logLimit f ψ) x)
    (fun x : Ω => χ x ^ 2 * physicalEnergy g (logLimit f ψ) x) (n.factorial : ℝ) hn
    (fun x hx => by
      rw [weightedEnergy_eq_physicalEnergy hg x
        ((hℓ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
      ring) hweighted.2.2.1
  have hpre : (Subtype.val : Ω → Model (n + 1)) ⁻¹' U = {x : Ω | f x ≠ 0} := by
    ext x
    simp [U]
  have hcont := physical_sqrt_continuousOn hg hU inter_subset_left hℓ hχ.continuous
  have hmeas : MeasurableSet ((Subtype.val : Ω → Model (n + 1)) ⁻¹' U) :=
    measurable_subtype_coe hU.measurableSet
  have hmem : MemLp (fun x : Ω => χ x * Real.sqrt (physicalEnergy g (logLimit f ψ) x)) 2
      ((physicalMeasure g).restrict (Subtype.val ⁻¹' U)) := by
    apply (memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable hmeas)).mpr
    apply ht.1.congr
    filter_upwards [] with x
    simp only [Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (physicalEnergy_nonneg g (logLimit f ψ) x)]
  rw [hpre] at ht hmem
  refine ⟨hmem, ht.1, ht.2.trans_le ?_⟩
  calc
    (1 / (n.factorial : ℝ)) * ∫ x in U, χ x ^ 2 * weightedEnergy (weight g) (logLimit f ψ) x
      ≤ (1 / (n.factorial : ℝ)) * (4 * (C₁ + C₂ + C₃)) :=
        mul_le_mul_of_nonneg_left hweighted.2.2.2 (by positivity)
    _ = _ := by ring

end DifferentialGeometry.ComplexDifferential.Kahler
