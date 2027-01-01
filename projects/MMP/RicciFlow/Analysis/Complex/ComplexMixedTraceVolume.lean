/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalHermitianMetric
import RicciFlow.Analysis.Complex.KahlerEnergyNormalization
import RicciFlow.Analysis.Complex.ThickenedRankVolume
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import RicciFlow.Analysis.Integration.ChartTopFormIntegral
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.LinearAlgebra.Trace
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation

/-!
# Invariant complex mixed trace and physical volume

The metric raises the twisted two-form on the original tangent bundle.
The complex normalization is one half of the real trace.
-/

set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."

noncomputable section
open Bundle Set MeasureTheory ContinuousAlternatingMap
open scoped Manifold ContDiff Topology BigOperators Matrix
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.ComplexDifferential.MixedTrace

universe uE uM uV

/-- Literal wedge powers, on the original normed real vector space. -/
def exteriorPower {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) : (k : ℕ) → V [⋀^Fin (2 * k)]→L[ℝ] ℝ
  | 0 => constOfIsEmpty ℝ V (Fin 0) 1
  | k + 1 => domDomCongr (finCongr (by omega : 2 + 2 * k = 2 * (k + 1)))
      (a ∧[ℝ] exteriorPower a k)

/-- Wedge powers have their expected scalar homogeneity. -/
theorem exteriorPower_smul {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (k : ℕ) :
    exteriorPower (c • a) k = c ^ k • exteriorPower a k := by
  induction k with
  | zero => simp [exteriorPower]
  | succ k ih =>
    simp only [exteriorPower, ih, smul_wedge, wedge_smul]
    ext v
    simp only [domDomCongr_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, pow_succ]
    ring

/-- Pullback along any continuous linear map commutes with wedge powers. -/
theorem exteriorPower_comp {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (L : W →L[ℝ] V) (k : ℕ) :
    (exteriorPower a k).compContinuousLinearMap L =
      exteriorPower (a.compContinuousLinearMap L) k := by
  induction k with
  | zero => exact DifferentialForm.constOfIsEmpty_compContinuousLinearMap _ _
  | succ k ih =>
    rw [exteriorPower, exteriorPower, DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialForm.wedge_product_compContinuousLinearMap, ih]

/-- The public generic recursion agrees with the accepted complex model recursion. -/
theorem exteriorPower_eq_kahler {d : ℕ} (a : RealForm d 2) (k : ℕ) :
    exteriorPower a k = Kahler.wedgePower a k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [exteriorPower, Kahler.wedgePower, ih]

/-- The literal mixed top form, including its factorial normalization. -/
def mixedTop {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (a w : V [⋀^Fin 2]→L[ℝ] ℝ) : V [⋀^Fin (2 * (n + 1))]→L[ℝ] ℝ :=
  ((n.factorial : ℝ)⁻¹) • domDomCongr
    (finCongr (by omega : 2 + 2 * n = 2 * (n + 1))) (a ∧[ℝ] exteriorPower w n)

private theorem comp_apply_two {V : Type*} {W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (L : W →L[ℝ] V) (v w : W) :
    a.compContinuousLinearMap L ![v, w] = a ![L v, L w] := by
  change a (L ∘ ![v, w]) = _
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Mixed top forms commute with pullback on their actual vector spaces. -/
theorem mixedTop_comp {V : Type*} {W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (n : ℕ) (a w : V [⋀^Fin 2]→L[ℝ] ℝ) (L : W →L[ℝ] V) :
    (mixedTop n a w).compContinuousLinearMap L =
      mixedTop n (a.compContinuousLinearMap L) (w.compContinuousLinearMap L) := by
  rw [mixedTop, ContinuousAlternatingMap.compContinuousLinearMap_smul,
    DifferentialForm.domDomCongr_compContinuousLinearMap,
    DifferentialForm.wedge_product_compContinuousLinearMap, exteriorPower_comp]
  rfl

/-- The complex orientation is fixed by paired real vectors, not a free sign. -/
def IsComplexPairedBasis {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (b : Module.Basis (Fin (2 * n)) ℝ E) : Prop :=
  ∀ i : Fin n, b ⟨2 * i.val + 1, by omega⟩ = Complex.I • b ⟨2 * i.val, by omega⟩

private theorem complex_smul_decompose {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (z : ℂ) (v : E) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

private theorem normalize_core {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} (hd : Module.finrank ℂ V = d)
    (c : InnerProductSpace.Core ℂ V) :
    ∃ e : V ≃ₗ[ℂ] Model d, ∀ v w, c.inner v w = inner ℂ (e v) (e w) := by
  let : InnerProductSpace.Core ℂ V := c
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ V)
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hd)
  exact ⟨b.repr.toLinearEquiv, fun v w => (b.repr.inner_map_map v w).symm⟩

private theorem hermitian_normalizing {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {d : ℕ}
    (hd : Module.finrank ℂ V = d) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hI : ∀ v w, B (Complex.I • v) (Complex.I • w) = B v w) :
    ∃ e : V ≃ₗ[ℂ] Model d, ∀ v w, B v w = inner ℝ (e v) (e w) := by
  have hj (v w : V) : B (Complex.I • v) w = -B v (Complex.I • w) := by
    have h := hI v (Complex.I • w)
    simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  let c : InnerProductSpace.Core ℂ V := {
    inner := fun v w => ⟨B v w, B (Complex.I • v) w⟩
    conj_inner_symm := by
      intro v w
      apply Complex.ext
      · exact hs w v
      · change -B (Complex.I • w) v = B (Complex.I • v) w
        calc
          _ = -B v (Complex.I • w) := congrArg (fun r : ℝ => -r) (hs _ _)
          _ = _ := (hj v w).symm
    re_inner_nonneg := by
      intro v
      by_cases hv : v = 0
      · subst v; simp
      · exact (hp v hv).le
    add_left := by intro v w z; apply Complex.ext <;> simp [smul_add, map_add]
    smul_left := by
      intro v w z
      rw [complex_smul_decompose]
      apply Complex.ext
      · simp [map_add, map_smul]
      · have hIv : Complex.I • (z.re • v + z.im • (Complex.I • v)) =
            z.re • (Complex.I • v) - z.im • v := by
          rw [smul_add, smul_comm Complex.I z.re v,
            smul_comm Complex.I z.im (Complex.I • v), smul_smul,
            Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
        change B (Complex.I • (z.re • v + z.im • (Complex.I • v))) w = _
        rw [hIv]
        simp [map_sub, map_smul]
        ring
    definite := by
      intro v hv
      by_contra hn
      have h := congrArg Complex.re hv
      exact (ne_of_gt (hp v hn)) h }
  obtain ⟨e, he⟩ := normalize_core hd c
  refine ⟨e, fun v w => ?_⟩
  have hr : inner ℝ (e v) (e w) = (inner ℂ (e v) (e w)).re := by
    simp only [PiLp.inner_apply, Complex.re_sum]
    rfl
  rw [hr]
  exact congrArg Complex.re (he v w)

private def standardLocalMetric (n : ℕ) : Kahler.LocalMetric n ⊤ :=
  Geometry.Metric.SmoothRiemannianMetricOn.ofMetric
    (euclideanMetric (E := Model (n + 1))) Set.univ

private theorem standardLocalMetric_hermitian (n : ℕ) :
    Kahler.Hermitian (standardLocalMetric n) := by
  intro x _ v w
  change inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w
  have hr (v w : Model (n + 1)) : inner ℝ v w = (inner ℂ v w).re := by
    simp only [PiLp.inner_apply, Complex.re_sum]
    rfl
  rw [hr, hr]
  simp [inner_smul_left, inner_smul_right]

private theorem standardLocalMetric_density (n : ℕ) (x : Model (n + 1)) :
    Kahler.density (standardLocalMetric n) x = 1 := by
  have hm : (fun i j : Fin (2 * (n + 1)) =>
      (standardLocalMetric n).inner x (ClosedForm.realFrame n _ rfl i)
        (ClosedForm.realFrame n _ rfl j)) = (1 : Matrix _ _ ℝ) := by
    ext i j
    change inner ℝ (ClosedForm.realFrame n _ rfl i) (ClosedForm.realFrame n _ rfl j) = _
    rw [← Kahler.realBasis_apply, ← Kahler.realBasis_apply]
    exact (Kahler.realBasis n).inner_eq_ite i j
  rw [Kahler.density, hm, Matrix.det_one, Real.sqrt_one]

private theorem topForm_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (b : Module.Basis (Fin k) ℝ V)
    (F G : V [⋀^Fin k]→L[ℝ] ℝ) (h : F b = G b) : F = G := by
  have he : F.toAlternatingMap = G.toAlternatingMap := by
    rw [F.toAlternatingMap.eq_smul_basis_det b, G.toAlternatingMap.eq_smul_basis_det b]
    exact congrArg (fun t : ℝ => t • b.det) h
  ext v
  exact DFunLike.congr_fun he v

private theorem standard_mixedTop (n : ℕ) (a : RealForm (n + 1) 2) :
    (∑ i : Fin (n + 1), a ![basisVector (n + 1) i, Complex.I • basisVector (n + 1) i]) •
      (((n + 1).factorial : ℝ)⁻¹ • exteriorPower
        (Kahler.fundamentalForm (standardLocalMetric n) 0) (n + 1)) =
      mixedTop n a (Kahler.fundamentalForm (standardLocalMetric n) 0) := by
  classical
  apply topForm_ext (Kahler.realBasis n).toBasis
  have hb : (⇑((Kahler.realBasis n).toBasis) : Fin (2 * (n + 1)) → Model (n + 1)) =
      ClosedForm.realFrame n _ rfl :=
    funext (Kahler.realBasis_apply n)
  rw [hb]
  simp only [mixedTop, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    exteriorPower_eq_kahler]
  change _ * (_ * ClosedForm.topCoeff rfl
    (Kahler.wedgePower (Kahler.fundamentalForm (standardLocalMetric n) 0) (n + 1))) =
      (n.factorial : ℝ)⁻¹ * ClosedForm.weightedTrace (Kahler.weight (standardLocalMetric n) 0) a
  rw [Kahler.topCoeff_wedgePower (standardLocalMetric_hermitian n) (Set.mem_univ _),
    Kahler.weightedTrace_eq_normalizedSum (standardLocalMetric_hermitian n) (Set.mem_univ _)
      (LinearEquiv.refl ℂ _) (fun _ _ => rfl), standardLocalMetric_density]
  simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, complexJ_apply, mul_one]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdf : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

section Native
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real manifold structure canonically induced by the complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [FiniteDimensional ℂ E] in
/-- In the original model identification, the canonical tangent structure is
multiplication by `i`; the proof uses its chart intertwining property. -/
theorem canonicalJ_apply (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ComplexManifold.canonicalRealTangentJ x v = (show E from Complex.I • (show E from v)) := by
  have hd : (ComplexManifold.chartDerivative (chartAt E x) x : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
    ext z
    exact congrArg (fun L => L z) (mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := x))
  have h := ComplexManifold.chartDerivative_canonicalRealTangentJ
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x) (mem_chart_source E x) v
  rw [hd] at h
  exact h

/-- A genuine complex normalizing frame, preserving the original tangent topology. -/
theorem exists_normalizingFrame {d : ℕ} (hd : Module.finrank ℂ E = d)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) (x : M) :
    ∃ e : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] Model d,
      (∀ v, e (ComplexManifold.canonicalRealTangentJ x v) = Complex.I • e v) ∧
      (∀ v w, g.inner x v w = inner ℝ (e v) (e w)) := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner x
  obtain ⟨e, he⟩ := hermitian_normalizing hd B (g.symm x) (g.pos x) (by
    intro v w
    have h := hg x v w
    rw [canonicalJ_apply (E := E) (M := M) x v,
      canonicalJ_apply (E := E) (M := M) x w] at h
    exact h)
  refine ⟨(e.restrictScalars ℝ).toContinuousLinearEquiv, ?_, he⟩
  intro v
  simp only [canonicalJ_apply]
  exact e.map_smul Complex.I v

/-- Raise the first covector of the actual symmetric tensor a(v,Jw) using g. -/
def raisedEndomorphism (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (metricFlatMap g x).symm.toLinearMap.comp
    ({
      toFun := fun v => (a.twistedBilinear ComplexManifold.canonicalRealTangentJ x v).toLinearMap
      map_add' := by intro v w; ext z; simp
      map_smul' := by intro c v; ext z; simp } :
      TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] (TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ))

/-- The full real trace of the metric-raised twisted two-form. -/
def realTrace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) (raisedEndomorphism g a x)

/-- The complex trace, normalized as one half of the actual real tangent trace. -/
def complexTrace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) : ℝ := realTrace g a x / 2

/-- Arbitrary-basis matrices used only to compare with the proposed C1 quantities. -/
def metricGram {r : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (b : Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, E) x)) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => g.inner x (b i) (b j)

/-- The actual twisted two-form matrix in an arbitrary real tangent basis. -/
def formGram {r : ℕ} (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M)
    (b : Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, E) x)) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => a x ![b i, ComplexManifold.canonicalRealTangentJ x (b j)]

/-- This is evaluation of a native top form on inverse-chart tangent vectors. -/
def chartCoefficient {r : ℕ} (c : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin r) ℝ E)
    (A : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin r]→L[ℝ] ℝ) (z : E) : ℝ :=
  A (c.symm z) (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z (b i))

/-- The positive-volume chart density defined from the actual inverse-chart metric Gram matrix. -/
def chartGramDensity {r : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : OpenPartialHomeomorph M E) (b : Module.Basis (Fin r) ℝ E) (z : E) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin r => g.inner (c.symm z)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z (b i))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z (b j))))

/-- Raising the twisted covector gives its original ordered evaluation. -/
theorem inner_raisedEndomorphism (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M)
    (v z : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (raisedEndomorphism g a x v) z =
      a x ![v, ComplexManifold.canonicalRealTangentJ x z] := by
  change g.inner x ((metricFlatMap g x).symm
    (a.twistedBilinear ComplexManifold.canonicalRealTangentJ x v).toLinearMap) z = _
  rw [metricFlatMap_apply_symm]
  exact a.twistedBilinear_apply _ x v z

/-- The complex trace is half the full real tangent trace. -/
theorem realTrace_eq_two_mul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) :
    realTrace g a x = 2 * complexTrace g a x := by
  unfold complexTrace
  ring

private theorem metricFlat_isInvertible (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    (g.inner x).IsInvertible := by
  let e : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
    (metricFlatMap g x).trans LinearMap.toContinuousLinearMap
  let c := e.toContinuousLinearEquiv
  refine ⟨c, ?_⟩
  ext v z
  rfl

private theorem raisedEndomorphism_eq_inverse (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) :
    raisedEndomorphism g a x = ((g.inner x).inverse.comp
      (a.twistedBilinear ComplexManifold.canonicalRealTangentJ x)).toLinearMap := by
  ext v
  apply (metricFlatMap g x).injective
  ext z
  rw [metricFlatMap_apply, inner_raisedEndomorphism, metricFlatMap_apply]
  change _ = (g.inner x ((g.inner x).inverse
    (a.twistedBilinear ComplexManifold.canonicalRealTangentJ x v))) z
  rw [(metricFlat_isInvertible g x).self_apply_inverse]
  exact (a.twistedBilinear_apply _ x v z).symm

/-- The half-real metric trace is smooth on the original complex manifold. -/
theorem contMDiff_complexTrace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (complexTrace g a) := by
  have hi := g.contMDiff.clm_bundle_inverse (metricFlat_isInvertible g)
  have hA := hi.clm_bundle_comp
    (a.contMDiff_twistedBilinear ComplexManifold.canonicalRealTangentJ)
  have ht := (contMDiff_linearMap_trace _ hA).div_const (2 : ℝ)
  convert ht using 1
  ext x
  rw [complexTrace, realTrace, raisedEndomorphism_eq_inverse]

/-- Homothetic metrics raise the same covector by the reciprocal homothety. -/
theorem raisedEndomorphism_scaled (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) (lam : ℝ) (hlam : lam ≠ 0)
    (heq : ∀ x v w, h.inner x v w = lam * g.inner x v w) (x : M) :
    raisedEndomorphism h a x = lam⁻¹ • raisedEndomorphism g a x := by
  ext v
  apply (metricFlatMap g x).injective
  ext z
  change g.inner x (raisedEndomorphism h a x v) z =
    g.inner x ((lam⁻¹ • raisedEndomorphism g a x) v) z
  have ht := inner_raisedEndomorphism h a x v z
  rw [heq] at ht
  simp only [LinearMap.smul_apply, map_smul, _root_.smul_apply,
    smul_eq_mul, inner_raisedEndomorphism]
  rw [← ht]
  field_simp

/-- Homothety scales the invariant complex trace inversely. -/
theorem complexTrace_scaled (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2) (lam : ℝ) (hlam : lam ≠ 0)
    (heq : ∀ x v w, h.inner x v w = lam * g.inner x v w) (x : M) :
    complexTrace h a x = complexTrace g a x / lam := by
  unfold complexTrace realTrace
  rw [raisedEndomorphism_scaled g h a lam hlam heq, map_smul]
  simp only [smul_eq_mul]
  ring

omit [FiniteDimensional ℂ E] in
/-- The actual metric Gram matrix in any real tangent basis is positive definite. -/
theorem metricGram_posDef {r : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (b : Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    (metricGram g x b).PosDef := by
  let B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (g.inner x).toLinearMap₁₂
  have hs : B.IsSymm := ⟨fun v w => g.symm x v w⟩
  have hp : B.toQuadraticMap.PosDef := fun v hv => g.pos x v hv
  have hm := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b B hs).mp hp
  convert hm using 1
  ext i j
  simp [metricGram, LinearMap.BilinForm.toMatrix_apply, B]

/-- Invariant trace computed in an arbitrary original tangent basis. -/
theorem complexTrace_eq_inverseGram {r : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : DifferentialForm 𝓘(ℝ, E) M 2)
    (ha : ∀ x v w, a x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = a x ![v, w])
    (x : M) (b : Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    complexTrace g a x = ((metricGram g x b)⁻¹ * formGram a x b).trace / 2 := by
  classical
  let A := LinearMap.toMatrix b b (raisedEndomorphism g a x)
  have hm : metricGram g x b * A = formGram a x b := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [metricGram, A, LinearMap.toMatrix_apply]
    change (∑ k, g.inner x (b i) (b k) *
      b.repr (raisedEndomorphism g a x (b j)) k) = _
    calc
      _ = g.inner x (b i) (∑ k, b.repr (raisedEndomorphism g a x (b j)) k • b k) := by
        simp only [_root_.map_sum, map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = g.inner x (b i) (raisedEndomorphism g a x (b j)) := by rw [b.sum_repr]
      _ = a x ![b j, ComplexManifold.canonicalRealTangentJ x (b i)] := by
        rw [g.symm, inner_raisedEndomorphism]
      _ = formGram a x b i j := by
        simpa only [DifferentialForm.twistedBilinear_apply, formGram] using
          a.twistedBilinear_symm ComplexManifold.canonicalRealTangentJ
            ComplexManifold.canonicalRealTangentJ_sq ha x (b j) (b i)
  have hA : A = (metricGram g x b)⁻¹ * formGram a x b := by
    rw [← hm, Matrix.nonsing_inv_mul_cancel_left]
    exact isUnit_iff_ne_zero.mpr (metricGram_posDef g x b).det_pos.ne'
  unfold complexTrace realTrace
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  exact congrArg (fun t : ℝ => t / 2) (congrArg Matrix.trace hA)

private def pairIndex (n : ℕ) : Fin (n + 1) × Fin 2 ≃ Fin (2 * (n + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (n + 1) 2))

private theorem realBasis_pair_zero (n : ℕ) (i : Fin (n + 1)) :
    Kahler.realBasis n (pairIndex n (i, 0)) = basisVector (n + 1) i := by
  rw [Kahler.realBasis_apply]
  simp [pairIndex, finProdFinEquiv, ClosedForm.realFrame]

private theorem realBasis_pair_one (n : ℕ) (i : Fin (n + 1)) :
    Kahler.realBasis n (pairIndex n (i, 1)) = Complex.I • basisVector (n + 1) i := by
  rw [Kahler.realBasis_apply]
  simp only [ClosedForm.realFrame, pairIndex, finProdFinEquiv, Fin.isValue,
    Equiv.trans_apply, Equiv.coe_fn_mk, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
    finCongr_apply, Fin.cast_mk, Nat.add_mul_mod_self_left, one_ne_zero, ↓reduceIte,
    complexJ_apply, ne_eq, Complex.I_ne_zero, not_false_eq_true, smul_right_inj]
  congr 1
  apply Fin.ext
  change (1 + 2 * i.val) / 2 = i.val
  omega

omit [FiniteDimensional ℂ E] in
private theorem paired_basis_equiv {n : ℕ}
    (b : Module.Basis (Fin (2 * (n + 1))) ℝ E) (hb : IsComplexPairedBasis b) :
    ∃ e : Model (n + 1) ≃ₗ[ℂ] E, ∀ j, e (Kahler.realBasis n j) = b j := by
  classical
  let e := (Kahler.realBasis n).toBasis.equiv b (Equiv.refl _)
  have he (j) : e (Kahler.realBasis n j) = b j :=
    (Kahler.realBasis n).toBasis.equiv_apply j b (Equiv.refl _)
  have hp (i : Fin (n + 1)) : b (pairIndex n (i, 1)) =
      Complex.I • b (pairIndex n (i, 0)) := by
    simpa [pairIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hb i
  have hI : ∀ v, e (Complex.I • v) = Complex.I • e v := by
    have hlin : e.toLinearMap.comp (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).toLinearMap =
        (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).toLinearMap.comp e.toLinearMap := by
      apply (Kahler.realBasis n).toBasis.ext
      intro j
      obtain ⟨⟨i, k⟩, rfl⟩ := (pairIndex n).surjective j
      change e (Complex.I • Kahler.realBasis n (pairIndex n (i, k))) =
        Complex.I • e (Kahler.realBasis n (pairIndex n (i, k)))
      fin_cases k
      · change e (Complex.I • Kahler.realBasis n (pairIndex n (i, 0))) =
          Complex.I • e (Kahler.realBasis n (pairIndex n (i, 0)))
        rw [realBasis_pair_zero, ← realBasis_pair_one, he, hp]
        rw [← he, realBasis_pair_zero]
      · change e (Complex.I • Kahler.realBasis n (pairIndex n (i, 1))) =
          Complex.I • e (Kahler.realBasis n (pairIndex n (i, 1)))
        rw [he, hp, realBasis_pair_one, smul_smul, Complex.I_mul_I, neg_one_smul,
          map_neg, ← realBasis_pair_zero, he, smul_smul, Complex.I_mul_I, neg_one_smul]
    exact fun v => congrArg (fun L : Model (n + 1) →ₗ[ℝ] E => L v) hlin
  refine ⟨{ toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := ?_ }, he⟩
  intro z v
  change e (z • v) = z • e v
  rw [complex_smul_decompose z v, complex_smul_decompose z (e v)]
  simp only [map_add, map_smul, hI]

/-- A complex paired real basis exists without choosing a point of the manifold. -/
theorem exists_complexPairedBasis {n : ℕ} (hd : Module.finrank ℂ E = n + 1) :
    ∃ b : Module.Basis (Fin (2 * (n + 1))) ℝ E, IsComplexPairedBasis b := by
  classical
  let e : Model (n + 1) ≃ₗ[ℂ] E := LinearEquiv.ofFinrankEq _ _ (by simpa using hd.symm)
  refine ⟨(Kahler.realBasis n).toBasis.map (e.restrictScalars ℝ), ?_⟩
  intro i
  change e (Kahler.realBasis n ⟨2 * i.val + 1, by omega⟩) =
    Complex.I • e (Kahler.realBasis n ⟨2 * i.val, by omega⟩)
  have h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * (n + 1))) = pairIndex n (i, 0) := by
    apply Fin.ext
    simp [pairIndex, finProdFinEquiv, Nat.mul_comm]
  have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (n + 1))) = pairIndex n (i, 1) := by
    apply Fin.ext
    simp [pairIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [h0, h1, realBasis_pair_zero, realBasis_pair_one, e.map_smul]

/-- The half-real trace is precisely the sum in any Hermitian normalizing frame. -/
theorem complexTrace_eq_normalizedSum {n : ℕ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2)
    (ha : ∀ x v w, a x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = a x ![v, w]) (x : M)
    (e : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] Model (n + 1))
    (hJ : ∀ v, e (ComplexManifold.canonicalRealTangentJ x v) = Complex.I • e v)
    (he : ∀ v w, g.inner x v w = inner ℝ (e v) (e w)) :
    complexTrace g a x = ∑ i : Fin (n + 1), a x
      ![e.symm (basisVector (n + 1) i),
        ComplexManifold.canonicalRealTangentJ x (e.symm (basisVector (n + 1) i))] := by
  classical
  let b := (Kahler.realBasis n).toBasis.map e.symm.toLinearEquiv
  have hb (i) : b i = e.symm (Kahler.realBasis n i) := rfl
  have hG : metricGram g x b = 1 := by
    ext i j
    simp only [metricGram, hb, he, e.apply_symm_apply]
    exact (Kahler.realBasis n).inner_eq_ite i j
  rw [complexTrace_eq_inverseGram g a ha x b, hG, inv_one, Matrix.one_mul]
  change (∑ j, a x ![b j, ComplexManifold.canonicalRealTangentJ x (b j)]) / 2 = _
  rw [← (pairIndex n).sum_comp, Fintype.sum_prod_type]
  have hp (i : Fin (n + 1)) :
      b (pairIndex n (i, 1)) =
        ComplexManifold.canonicalRealTangentJ x (b (pairIndex n (i, 0))) := by
    rw [hb, hb, realBasis_pair_zero, realBasis_pair_one]
    apply e.injective
    rw [e.apply_symm_apply, hJ, e.apply_symm_apply]
  have hpair (i : Fin (n + 1)) :
      (∑ j : Fin 2, a x ![b (pairIndex n (i, j)),
        ComplexManifold.canonicalRealTangentJ x (b (pairIndex n (i, j)))]) =
      2 * a x ![b (pairIndex n (i, 0)),
        ComplexManifold.canonicalRealTangentJ x (b (pairIndex n (i, 0)))] := by
    rw [Fin.sum_univ_two, hp i, ha]
    ring
  simp_rw [hpair]
  rw [← Finset.mul_sum]
  simp only [hb, realBasis_pair_zero]
  ring

/-- The coefficient-one mixed wedge identity on the original real tangent fibre. -/
theorem complexTrace_smul_volumeForm {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w)
    (ha : ∀ x v w, a x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = a x ![v, w]) (x : M) :
    complexTrace g a x • (((n + 1).factorial : ℝ)⁻¹ •
      exteriorPower (ComplexManifold.canonicalFundamentalForm g x) (n + 1)) =
      mixedTop n (a x) (ComplexManifold.canonicalFundamentalForm g x) := by
  classical
  obtain ⟨e, hJ, he⟩ := exists_normalizingFrame hd g hg x
  have hJs (z : Model (n + 1)) : e.symm (Complex.I • z) =
      ComplexManifold.canonicalRealTangentJ x (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply, hJ, e.apply_symm_apply]
  have hw : (ComplexManifold.canonicalFundamentalForm g x).compContinuousLinearMap
      e.symm.toContinuousLinearMap = Kahler.fundamentalForm (standardLocalMetric n) 0 := by
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    erw [hv, comp_apply_two (ComplexManifold.canonicalFundamentalForm g x)
      e.symm.toContinuousLinearMap, ComplexManifold.canonicalFundamentalForm_apply g hg,
      Kahler.fundamentalForm_apply (standardLocalMetric_hermitian n) (Set.mem_univ _)]
    rw [he, hJ]
    change inner ℝ (Complex.I • e (e.symm (v 0))) (e (e.symm (v 1))) =
      inner ℝ (Complex.I • v 0) (v 1)
    rw [e.apply_symm_apply, e.apply_symm_apply]
  have hs : complexTrace g a x = ∑ i : Fin (n + 1),
      (a x).compContinuousLinearMap e.symm.toContinuousLinearMap
        ![basisVector (n + 1) i, Complex.I • basisVector (n + 1) i] := by
    rw [complexTrace_eq_normalizedSum g a ha x e hJ he]
    apply Finset.sum_congr rfl
    intro i _
    erw [comp_apply_two, hJs]
    rfl
  have h := standard_mixedTop n ((a x).compContinuousLinearMap e.symm.toContinuousLinearMap)
  erw [← hs, ← hw, ← exteriorPower_comp (ComplexManifold.canonicalFundamentalForm g x)
    e.symm.toContinuousLinearMap (n + 1), ← mixedTop_comp] at h
  have h' : (complexTrace g a x • (((n + 1).factorial : ℝ)⁻¹ •
      exteriorPower (ComplexManifold.canonicalFundamentalForm g x) (n + 1))).compContinuousLinearMap
      e.symm.toContinuousLinearMap =
      (mixedTop n (a x) (ComplexManifold.canonicalFundamentalForm g x)).compContinuousLinearMap
        e.symm.toContinuousLinearMap := by
    erw [ContinuousAlternatingMap.compContinuousLinearMap_smul,
      ContinuousAlternatingMap.compContinuousLinearMap_smul]
    exact h
  ext v
  have hh := congrArg (fun F => F (fun i => e (v i))) h'
  change (complexTrace g a x • (((n + 1).factorial : ℝ)⁻¹ •
      exteriorPower (ComplexManifold.canonicalFundamentalForm g x) (n + 1)))
        (fun i => e.symm (e (v i))) =
      (mixedTop n (a x) (ComplexManifold.canonicalFundamentalForm g x))
        (fun i => e.symm (e (v i))) at hh
  simpa only [e.symm_apply_apply] using hh

/-- Positivity follows from the actual Hermitian normal frame. -/
theorem complexTrace_nonneg {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w)
    (ha : ∀ x v w, a x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = a x ![v, w]) (x : M)
    (hpos : ∀ v, 0 ≤ a x ![v, ComplexManifold.canonicalRealTangentJ x v]) :
    0 ≤ complexTrace g a x := by
  obtain ⟨e, hJ, he⟩ := exists_normalizingFrame hd g hg x
  rw [complexTrace_eq_normalizedSum g a ha x e hJ he]
  exact Finset.sum_nonneg fun i _ => hpos _

/-- The fundamental form has complex trace equal to the complex dimension. -/
theorem complexTrace_fundamentalForm {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) (x : M) :
    complexTrace g (ComplexManifold.canonicalFundamentalForm g) x = n + 1 := by
  have hw : raisedEndomorphism g (ComplexManifold.canonicalFundamentalForm g) x =
      LinearMap.id := by
    ext v
    apply (metricFlatMap g x).injective
    ext z
    rw [metricFlatMap_apply, inner_raisedEndomorphism,
      ComplexManifold.canonicalFundamentalForm_apply g hg, hg]
    rfl
  unfold complexTrace realTrace
  rw [hw, LinearMap.trace_id]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * (n + 1) := by
    change Module.finrank ℝ E = _
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hd]
  rw [hdim]
  push_cast
  ring

/-- An actual form-to-metric quadratic comparison gives the sharp trace bound. -/
theorem complexTrace_le {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w)
    (ha : ∀ x v w, a x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = a x ![v, w])
    (x : M) (lam : ℝ) (hlam : 0 < lam)
    (hbound : ∀ v, lam * a x ![v, ComplexManifold.canonicalRealTangentJ x v] ≤
      g.inner x v v) : complexTrace g a x ≤ (n + 1 : ℝ) / lam := by
  obtain ⟨e, hJ, he⟩ := exists_normalizingFrame hd g hg x
  rw [complexTrace_eq_normalizedSum g a ha x e hJ he]
  have hi (i : Fin (n + 1)) : a x ![e.symm (basisVector (n + 1) i),
      ComplexManifold.canonicalRealTangentJ x (e.symm (basisVector (n + 1) i))] ≤
      1 / lam := by
    apply (le_div_iff₀ hlam).mpr
    have hb := hbound (e.symm (basisVector (n + 1) i))
    rw [he, e.apply_symm_apply] at hb
    simpa [mul_comm, basisVector, PiLp.inner_apply] using hb
  calc
    _ ≤ ∑ _i : Fin (n + 1), 1 / lam := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp; ring

omit [FiniteDimensional ℂ E] in
/-- Fundamental forms and every wedge degree scale by their actual metric homothety. -/
theorem exteriorPower_fundamentalForm_scaled
    (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (lam : ℝ)
    (heq : ∀ x v w, h.inner x v w = lam * g.inner x v w) (k : ℕ) (x : M) :
    exteriorPower (ComplexManifold.canonicalFundamentalForm h x) k =
      lam ^ k • exteriorPower (ComplexManifold.canonicalFundamentalForm g x) k := by
  have hw : ComplexManifold.canonicalFundamentalForm h x =
      lam • ComplexManifold.canonicalFundamentalForm g x := by
    let A : ((TangentSpace 𝓘(ℝ, E) x) →L[ℝ]
        (TangentSpace 𝓘(ℝ, E) x) →L[ℝ] ℝ) →L[ℝ]
        (TangentSpace 𝓘(ℝ, E) x) [⋀^Fin 2]→L[ℝ] ℝ :=
      (1 / 2 : ℝ) • (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ).comp
        (ContinuousLinearMap.compL ℝ _ (_ →L[ℝ] ℝ) (_ [⋀^Fin 1]→L[ℝ] ℝ)
          (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
            (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ)
            (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap)
    change A ((h.inner x).comp (ComplexManifold.canonicalRealTangentJ x)) =
      lam • A ((g.inner x).comp (ComplexManifold.canonicalRealTangentJ x))
    rw [← map_smul]
    congr 1
    ext v w
    exact heq x (ComplexManifold.canonicalRealTangentJ x v) w
  erw [hw, exteriorPower_smul]

/-- The complex paired orientation makes the normalized metric top form positive.
Its coefficient is the square root of the actual real Gram determinant. -/
theorem volumeForm_apply_pairedBasis {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) (x : M)
    (b : Module.Basis (Fin (2 * (n + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : ∀ i : Fin (n + 1), b ⟨2 * i.val + 1, by omega⟩ =
      ComplexManifold.canonicalRealTangentJ x (b ⟨2 * i.val, by omega⟩)) :
    (((n + 1).factorial : ℝ)⁻¹ •
      exteriorPower (ComplexManifold.canonicalFundamentalForm g x) (n + 1)) b =
      Real.sqrt (metricGram g x b).det := by
  classical
  let bE : Module.Basis (Fin (2 * (n + 1))) ℝ E := b
  have hbE : IsComplexPairedBasis bE := by
    intro i
    have h := hb i
    rw [canonicalJ_apply] at h
    exact h
  obtain ⟨p, hp⟩ := paired_basis_equiv bE hbE
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner x
  obtain ⟨e, he⟩ := hermitian_normalizing hd B (g.symm x) (g.pos x) (by
    intro v w
    have h := hg x v w
    rw [canonicalJ_apply (E := E) (M := M) x v,
      canonicalJ_apply (E := E) (M := M) x w] at h
    exact h)
  let T := p.trans e
  let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] Model (n + 1) :=
    (e.restrictScalars ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let w := Kahler.fundamentalForm (standardLocalMetric n) 0
  have hw : ComplexManifold.canonicalFundamentalForm g x = w.compContinuousLinearMap L := by
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    erw [hv, comp_apply_two, ComplexManifold.canonicalFundamentalForm_apply g hg,
      Kahler.fundamentalForm_apply (standardLocalMetric_hermitian n) (Set.mem_univ _)]
    change B (ComplexManifold.canonicalRealTangentJ x (v 0)) (v 1) =
      inner ℝ (Complex.I • e (v 0)) (e (v 1))
    erw [he, canonicalJ_apply (E := E) (M := M) x (v 0), e.map_smul]
  let W := ((n + 1).factorial : ℝ)⁻¹ • exteriorPower w (n + 1)
  have hW : W (Kahler.realBasis n) = 1 := by
    change ((n + 1).factorial : ℝ)⁻¹ * (exteriorPower w (n + 1)) (Kahler.realBasis n) = 1
    have hvec : (⇑(Kahler.realBasis n)) = ClosedForm.realFrame n _ rfl :=
      funext (Kahler.realBasis_apply n)
    rw [hvec, exteriorPower_eq_kahler]
    change ((n + 1).factorial : ℝ)⁻¹ * ClosedForm.topCoeff rfl
      (Kahler.wedgePower w (n + 1)) = 1
    rw [Kahler.topCoeff_wedgePower (standardLocalMetric_hermitian n) (Set.mem_univ _),
      standardLocalMetric_density, mul_one, inv_mul_cancel₀ (by positivity)]
  have hvec : (fun i => L (b i)) = fun i => T (Kahler.realBasis n i) := by
    funext i
    change e (bE i) = e (p (Kahler.realBasis n i))
    rw [hp]
  have hvol : (((n + 1).factorial : ℝ)⁻¹ •
      exteriorPower (ComplexManifold.canonicalFundamentalForm g x) (n + 1)) b =
      LinearMap.det (T.toLinearMap.restrictScalars ℝ) := by
    erw [hw, ← exteriorPower_comp]
    change W (fun i => L (b i)) = _
    rw [hvec]
    have h := AlternatingMap.map_linearMap_eq_det_mul (Kahler.realBasis n).toBasis
      W.toAlternatingMap (T.toLinearMap.restrictScalars ℝ) (Kahler.realBasis n)
    exact h.trans (by
      change LinearMap.det (T.toLinearMap.restrictScalars ℝ) * W (Kahler.realBasis n) = _
      rw [hW, mul_one])
  let A := LinearMap.toMatrix (Kahler.realBasis n).toBasis (Kahler.realBasis n).toBasis
    (T.toLinearMap.restrictScalars ℝ)
  have hA (i j) : A i j = inner ℝ (Kahler.realBasis n i) (T (Kahler.realBasis n j)) := by
    dsimp only [A]
    rw [LinearMap.toMatrix_apply, (Kahler.realBasis n).coe_toBasis_repr_apply]
    exact (Kahler.realBasis n).repr_apply_apply _ _
  have hGram : metricGram g x b = Aᵀ * A := by
    ext i j
    change B (bE i) (bE j) = _
    rw [he, ← hp i, ← hp j, Matrix.mul_apply]
    change inner ℝ (T (Kahler.realBasis n i)) (T (Kahler.realBasis n j)) = _
    simp only [Matrix.transpose_apply, hA]
    exact ((Kahler.realBasis n).sum_inner_mul_inner
      (T (Kahler.realBasis n i)) (T (Kahler.realBasis n j))).symm.trans (by
        apply Finset.sum_congr rfl
        intro k _
        rw [real_inner_comm (T (Kahler.realBasis n i)) (Kahler.realBasis n k)])
  rw [hvol, hGram, Matrix.det_mul, Matrix.det_transpose,
    Real.sqrt_mul_self (by
      dsimp only [A]
      rw [LinearMap.det_toMatrix]
      exact (Kahler.real_det_pos T).le)]
  exact (LinearMap.det_toMatrix _ _).symm

/-- The genuine rank-zero branch has zero two-forms and zero invariant traces. -/
theorem form_and_trace_eq_zero (hd : Module.finrank ℂ E = 0)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) :
    a x = 0 ∧ realTrace g a x = 0 ∧ complexTrace g a x = 0 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hd
  let : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (Subsingleton E)
  have hform : a x = 0 := by
    ext v
    exact (a x).map_eq_zero_of_eq v (i := 0) (j := 1) (Subsingleton.elim _ _) (by decide)
  have hraise : raisedEndomorphism g a x = 0 := Subsingleton.elim _ _
  exact ⟨hform, by simp [realTrace, hraise], by simp [complexTrace, realTrace, hraise]⟩

omit [FiniteDimensional ℂ E] in
private theorem metricGram_det_change {r : ℕ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (b c : Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    (metricGram g x c).det = (b.toMatrix c).det ^ 2 * (metricGram g x b).det := by
  have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c (g.inner x).toLinearMap₁₂
  have hm (d : Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
      LinearMap.BilinForm.toMatrix d (g.inner x).toLinearMap₁₂ = metricGram g x d := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, metricGram]
  rw [hm b, hm c] at h
  rw [← h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

omit [FiniteDimensional ℂ E] in
private theorem metricGram_det_ratio {r : ℕ}
    (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (b c : Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    (metricGram g x c).det / (metricGram h x c).det =
      (metricGram g x b).det / (metricGram h x b).det := by
  have hc := (metricGram_posDef h x c).det_pos
  have hC : (b.toMatrix c).det ≠ 0 := by
    intro hzero
    rw [metricGram_det_change h x b c, hzero, zero_pow (by decide), zero_mul] at hc
    exact lt_irrefl 0 hc
  rw [metricGram_det_change g x b c, metricGram_det_change h x b c]
  field_simp

private def chartParam (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M 1 where
  toPartialEquiv := c.symm.toPartialEquiv
  open_source := c.open_target
  open_target := c.open_source
  contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas
    (ComplexManifold.maximalAtlas_real hc)).of_le (by simp)
  contMDiffOn_invFun := (contMDiffOn_of_mem_maximalAtlas
    (ComplexManifold.maximalAtlas_real hc)).of_le (by simp)

private def linearParam (e : E ≃L[ℝ] E) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1 where
  toPartialEquiv := e.toHomeomorph.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := e.contDiff.contMDiff.contMDiffOn
  contMDiffOn_invFun := e.symm.contDiff.contMDiff.contMDiffOn

private theorem paramDensity_chart_comp
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (e : E ≃L[ℝ] E)
    (he : ∀ i, e (Tensor.Coordinates.chartModelBasis E i) = b i)
    (z : E) (hz : e z ∈ c.target) :
    paramDensity g ((linearParam e).trans (chartParam c hc)) z =
      chartGramDensity g c b (e z) := by
  let Ψ := (linearParam e).trans (chartParam c hc)
  let b0 := Tensor.Coordinates.chartModelBasis E
  change paramDensity g Ψ z = chartGramDensity g c b (e z)
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ z =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (e z)).comp e.toContinuousLinearMap := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.symm ∘ e) z = _
    have heMD : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) e :=
      (e.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e).mdifferentiable (by simp)
    rw [mfderiv_comp z
      ((contMDiffAt_symm_of_mem_maximalAtlas
        (ComplexManifold.maximalAtlas_real hc) hz).mdifferentiableAt (by simp)) (heMD z)]
    congr 1
    rw [mfderiv_eq_fderiv, e.fderiv]
    ext v
    rfl
  unfold paramDensity chartGramDensity
  congr 2
  ext i j
  simp only [paramGramMatrix_apply, hd]
  change g.inner (c.symm (e z))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (e z) (e (b0 i)))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (e z) (e (b0 j))) = _
  rw [he, he]

section Physical
variable [T2Space M] [SigmaCompactSpace M]
/-- The original model Borel measurable structure for physical integration. -/
local instance modelBorelMeasurableSpace : MeasurableSpace E := borel E
/-- The model measure structure is exactly Borel. -/
local instance modelBorelSpace : BorelSpace E := ⟨rfl⟩
/-- The original manifold Borel measurable structure for physical integration. -/
local instance manifoldBorelMeasurableSpace : MeasurableSpace M := borel M
/-- The manifold measure structure is exactly Borel. -/
local instance manifoldBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The physical density is the ratio of the actual metric Gram determinants in any basis. -/
theorem riemannianVolumeDensity_eq_gram_ratio {r : ℕ}
    (h g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (b : Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    riemannianVolumeDensity h g x =
      Real.sqrt ((metricGram g x b).det / (metricGram h x b).det) := by
  classical
  have hr : r = Module.finrank ℝ E := by
    have hr' : r = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
      simpa using (Module.finrank_eq_card_basis b).symm
    exact hr'
  subst r
  let c := Tensor.Coordinates.chartBasisFamily (I := 𝓘(ℝ, E)) x
    (show x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet from mem_chart_source E x)
  have hc (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) : metricGram q x c =
      Tensor.Coordinates.chartGramMatrix q x x := by
    ext i j
    simp only [metricGram, c, Tensor.Coordinates.chartBasisFamily_apply,
      Tensor.Coordinates.chartGramMatrix_apply]
  rw [riemannianVolumeDensity_apply_of_mem_chart_source h g x (mem_chart_source E x),
    chartDensity, chartDensity, ← hc g, ← hc h,
    ← Real.sqrt_div (metricGram_posDef g x c).det_pos.le]
  rw [metricGram_det_ratio g h x b c]

/-- Compact support and actual local finiteness give integrability of the physical mixed trace. -/
theorem integrable_mul_complexTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun x => f x * complexTrace g a x)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (hf.continuous.mul (contMDiff_complexTrace g a).continuous).integrable_of_hasCompactSupport
    hfc.mul_right

omit [T2Space M] [SigmaCompactSpace M] in
/-- The actual inverse-chart Gram density is continuous on the chart target. -/
theorem chartGramDensity_continuousOn {r : ℕ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (b : Module.Basis (Fin r) ℝ E) :
    ContinuousOn (chartGramDensity g c b) c.target := by
  classical
  have hr : r = Module.finrank ℝ E := by simpa using (Module.finrank_eq_card_basis b).symm
  subst r
  let b0 := Tensor.Coordinates.chartModelBasis E
  let e := (b0.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have he (i) : e (b0 i) = b i := b0.equiv_apply i b (Equiv.refl _)
  let Ψ := (linearParam e).trans (chartParam c hc)
  have hmap : Set.MapsTo e.symm c.target Ψ.source := by
    intro z hz
    change e.symm z ∈ Set.univ ∩ e ⁻¹' c.target
    simpa using hz
  have hC := (paramDensity_contOn g Ψ).comp e.symm.continuous.continuousOn hmap
  apply hC.congr
  intro z hz
  symm
  change paramDensity g ((linearParam e).trans (chartParam c hc)) (e.symm z) = _
  have h := paramDensity_chart_comp g c hc b e he (e.symm z) (by simpa using hz)
  rw [e.apply_symm_apply] at h
  exact h

omit [T2Space M] [SigmaCompactSpace M] in
/-- Holomorphic inverse charts preserve the paired orientation and literal mixed coefficient. -/
theorem chart_mixed_coefficients {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w)
    (ha : ∀ x v w, a x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = a x ![v, w])
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (b : Module.Basis (Fin (2 * (n + 1))) ℝ E) (hb : IsComplexPairedBasis b)
    (z : E) (hz : z ∈ c.target) :
    0 < chartGramDensity g c b z ∧
      chartCoefficient c b (fun x => ((n + 1).factorial : ℝ)⁻¹ •
        exteriorPower (ComplexManifold.canonicalFundamentalForm g x) (n + 1)) z =
        chartGramDensity g c b z ∧
      chartCoefficient c b (fun x => mixedTop n (a x)
        (ComplexManifold.canonicalFundamentalForm g x)) z =
        complexTrace g a (c.symm z) * chartGramDensity g c b z := by
  classical
  let L := paramDerivEquiv (chartParam c hc) hz
  have hL (v : E) : L v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z v := rfl
  have hcd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas
      (ComplexManifold.maximalAtlas_real hc)).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas
        (ComplexManifold.maximalAtlas_real hc)).mdifferentiableOn (by simp)⟩
  have hright (v : E) : ComplexManifold.chartDerivative c (c.symm z) (L v) = v := by
    have h := congrArg (fun T => T v) (hcd.comp_symm_deriv hz)
    exact h
  have hJ (v : E) : L (Complex.I • v) =
      ComplexManifold.canonicalRealTangentJ (c.symm z) (L v) := by
    apply (ComplexManifold.chartDerivative_isInvertible hc (c.map_target hz)).injective
    erw [hright, ComplexManifold.chartDerivative_canonicalRealTangentJ hc
      (c.map_target hz), hright]
  let B := b.map L.toLinearEquiv
  have hB (i) : B i = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z (b i) := rfl
  have hBp : ∀ i : Fin (n + 1), B ⟨2 * i.val + 1, by omega⟩ =
      ComplexManifold.canonicalRealTangentJ (c.symm z) (B ⟨2 * i.val, by omega⟩) := by
    intro i
    change L (b ⟨2 * i.val + 1, by omega⟩) = _
    rw [hb, hJ]
    rfl
  have hW := volumeForm_apply_pairedBasis hd g hg (c.symm z) B hBp
  have hD : chartGramDensity g c b z = Real.sqrt (metricGram g (c.symm z) B).det := rfl
  refine ⟨by rw [hD]; exact Real.sqrt_pos.mpr (metricGram_posDef g (c.symm z) B).det_pos,
    hW, ?_⟩
  have ht := congrArg (fun F => F B) (complexTrace_smul_volumeForm hd g a hg ha (c.symm z))
  change complexTrace g a (c.symm z) *
    (((n + 1).factorial : ℝ)⁻¹ • exteriorPower
      (ComplexManifold.canonicalFundamentalForm g (c.symm z)) (n + 1)) B =
    mixedTop n (a (c.symm z)) (ComplexManifold.canonicalFundamentalForm g (c.symm z)) B at ht
  erw [hW] at ht
  exact ht.symm

/-- Every actual maximal holomorphic chart pushes physical volume to its Gram density.
The basis Haar measure is produced by the actual linear change of coordinates. -/
theorem map_riemannianVolumeMeasure_chart {r : ℕ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (b : Module.Basis (Fin r) ℝ E) :
    Measure.map c ((riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict c.source) =
      (b.addHaar.restrict c.target).withDensity
        (fun z => ENNReal.ofReal (chartGramDensity g c b z)) := by
  classical
  have hr : r = Module.finrank ℝ E := by simpa using (Module.finrank_eq_card_basis b).symm
  subst r
  let b0 := Tensor.Coordinates.chartModelBasis E
  let e := (b0.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have he (i) : e (b0 i) = b i := b0.equiv_apply i b (Equiv.refl _)
  have hμ : MeasurePreserving e (modelHaar (E := E)) b.addHaar := by
    refine ⟨e.continuous.measurable, ?_⟩
    rw [modelHaar, Module.Basis.map_addHaar]
    change (b0.map (b0.equiv b (Equiv.refl _))).addHaar = _
    rw [Module.Basis.map_equiv, Module.Basis.addHaar_reindex]
  let Ψ := (linearParam e).trans (chartParam c hc)
  have hs (z : E) : z ∈ Ψ.source ↔ e z ∈ c.target := by
    change z ∈ Set.univ ∩ e ⁻¹' c.target ↔ _
    simp
  have hD (z : E) (hz : e z ∈ c.target) :
      paramDensity g Ψ z = chartGramDensity g c b (e z) :=
    paramDensity_chart_comp g c hc b e he z hz
  apply Measure.ext
  intro A hA
  let B := e ⁻¹' (A ∩ c.target)
  have hB : MeasurableSet B :=
    (hA.inter c.open_target.measurableSet).preimage e.continuous.measurable
  have hBs : B ⊆ Ψ.source := fun z hz => (hs z).mpr hz.2
  have hset : c ⁻¹' A ∩ c.source = Ψ '' B := by
    ext x
    constructor
    · rintro ⟨hx, hxs⟩
      refine ⟨e.symm (c x), ?_, ?_⟩
      · change e (e.symm (c x)) ∈ A ∩ c.target
        rw [e.apply_symm_apply]
        exact ⟨hx, c.map_source hxs⟩
      · change c.symm (e (e.symm (c x))) = x
        rw [e.apply_symm_apply, c.left_inv hxs]
    · rintro ⟨z, hz, rfl⟩
      change c (c.symm (e z)) ∈ A ∧ c.symm (e z) ∈ c.source
      rw [c.right_inv hz.2]
      exact ⟨hz.1, c.map_target hz.2⟩
  rw [Measure.map_apply_of_aemeasurable
    (c.continuousOn.aemeasurable c.open_source.measurableSet) hA,
    Measure.restrict_apply' c.open_source.measurableSet, hset,
    riemannianVolumeMeasure_image_param_eq g Ψ hB hBs, withDensity_apply _ hA,
    Measure.restrict_restrict hA]
  calc
    _ = ∫⁻ z in B, ENNReal.ofReal (chartGramDensity g c b (e z)) ∂modelHaar (E := E) := by
      apply setLIntegral_congr_fun hB
      intro z hz
      exact congrArg ENNReal.ofReal (hD z hz.2)
    _ = _ := hμ.setLIntegral_comp_preimage_emb
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => ENNReal.ofReal (chartGramDensity g c b z)) (A ∩ c.target)
/-- The compactly supported physical mixed mass is its literal chart top-form integral. -/
theorem integral_mul_complexTrace_eq_chart {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w)
    (ha : ∀ x v w, a x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = a x ![v, w])
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (b : Module.Basis (Fin (2 * (n + 1))) ℝ E) (hb : IsComplexPairedBasis b)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ c.source) :
    let A := chartCoefficient c b (fun x => mixedTop n (a x)
      (ComplexManifold.canonicalFundamentalForm g x))
    IntegrableOn (fun z => f (c.symm z) * A z) c.target b.addHaar ∧
      (∫ x, f x * complexTrace g a x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
        ∫ z in c.target, f (c.symm z) * A z ∂b.addHaar := by
  classical
  let A := chartCoefficient c b (fun x => mixedTop n (a x)
    (ComplexManifold.canonicalFundamentalForm g x))
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let F := fun x => f x * complexTrace g a x
  let H := fun z => F (c.symm z)
  let D := chartGramDensity g c b
  have hF : Integrable F μ := integrable_mul_complexTrace g a f hf hfc
  have hFcont : Continuous F := hf.continuous.mul (contMDiff_complexTrace g a).continuous
  have hHcont : ContinuousOn H c.target := hFcont.comp_continuousOn c.symm.continuousOn
  have hcmeas : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hmap := map_riemannianVolumeMeasure_chart g c hc b
  have hHmeas : AEStronglyMeasurable H (Measure.map c (μ.restrict c.source)) := by
    rw [hmap]
    exact (hHcont.aestronglyMeasurable c.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hcomp : (H ∘ c) =ᵐ[μ.restrict c.source] F := by
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    change F (c.symm (c x)) = F x
    rw [c.left_inv hx]
  have hHi : Integrable H (Measure.map c (μ.restrict c.source)) :=
    (integrable_map_measure hHmeas hcmeas).mpr (hF.integrableOn.congr hcomp.symm)
  have hDmeas : AEMeasurable (fun z => ENNReal.ofReal (D z)) (b.addHaar.restrict c.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((chartGramDensity_continuousOn g c hc b).aemeasurable c.open_target.measurableSet)
  have hDtop : ∀ᵐ z ∂b.addHaar.restrict c.target, ENNReal.ofReal (D z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hDnonneg (z) : 0 ≤ D z := Real.sqrt_nonneg _
  have hweight : (fun z => (ENNReal.ofReal (D z)).toReal • H z) =
      fun z => D z * H z := by
    funext z
    rw [ENNReal.toReal_ofReal (hDnonneg z), smul_eq_mul]
  have hweighted : IntegrableOn (fun z => D z * H z) c.target b.addHaar := by
    rw [hmap] at hHi
    have h := (integrable_withDensity_iff_integrable_smul₀' hDmeas hDtop).mp hHi
    rwa [hweight] at h
  have hcoeff : (fun z => D z * H z) =ᵐ[b.addHaar.restrict c.target]
      (fun z => f (c.symm z) * A z) := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with z hz
    have h := (chart_mixed_coefficients hd g a hg ha c hc b hb z hz).2.2
    change D z * (f (c.symm z) * complexTrace g a (c.symm z)) = _
    rw [show A z = complexTrace g a (c.symm z) * D z from h]
    ring
  refine ⟨hweighted.congr hcoeff, ?_⟩
  calc
    _ = ∫ x in c.source, F x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      change f x * _ = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hfs h)), zero_mul]
    _ = ∫ x, H (c x) ∂μ.restrict c.source := integral_congr_ae hcomp.symm
    _ = ∫ z, H z ∂Measure.map c (μ.restrict c.source) := (integral_map hcmeas hHmeas).symm
    _ = ∫ z in c.target, D z * H z ∂b.addHaar := by
      rw [hmap, integral_withDensity_eq_integral_toReal_smul₀ hDmeas hDtop, hweight]
    _ = _ := integral_congr_ae hcoeff


end Physical

end Native


/-- The complete native invariant mixed trace producer. -/
theorem invariant_mixed_trace :
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
    ∀ (n : ℕ), Module.finrank ℂ E = n + 1 →
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2),
      (∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w) →
      (∀ x v w, a x ![J x v, J x w] = a x ![v,w]) →
      let w := ComplexManifold.canonicalFundamentalForm g
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (complexTrace g a) ∧
      (∀ x v z, g.inner x (raisedEndomorphism g a x v) z = a x ![v, J x z]) ∧
      (∀ x, realTrace g a x = 2 * complexTrace g a x) ∧
      (∀ x, ∃ e : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ]
          DifferentialGeometry.ComplexDifferential.Model (n + 1),
        (∀ v, e (J x v) = Complex.I • e v) ∧
        (∀ v z, g.inner x v z = inner ℝ (e v) (e z)) ∧
        complexTrace g a x = ∑ i : Fin (n + 1), a x
          ![e.symm (DifferentialGeometry.ComplexDifferential.basisVector (n + 1) i),
            J x (e.symm (DifferentialGeometry.ComplexDifferential.basisVector (n + 1) i))]) ∧
      (∀ x, complexTrace g a x •
          (((n + 1).factorial : ℝ)⁻¹ • exteriorPower (w x) (n + 1)) = mixedTop n (a x) (w x)) ∧
      (∀ x, complexTrace g w x = n + 1) ∧
      (∀ x, (∀ v, 0 ≤ a x ![v,J x v]) → 0 ≤ complexTrace g a x) ∧
      (∀ x (lam : ℝ), 0 < lam →
        (∀ v, lam * a x ![v,J x v] ≤ g.inner x v v) →
        complexTrace g a x ≤ (n + 1 : ℝ) / lam) ∧
      (∀ x (b : Module.Basis (Fin (2 * (n + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x)),
        complexTrace g a x = ((metricGram g x b)⁻¹ * formGram a x b).trace / 2) := by
  intro E _ _ _ M _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  dsimp only
  intro n hd g a hg ha
  refine ⟨contMDiff_complexTrace g a, inner_raisedEndomorphism g a,
    realTrace_eq_two_mul g a, ?_, complexTrace_smul_volumeForm hd g a hg ha,
    complexTrace_fundamentalForm hd g hg, complexTrace_nonneg hd g a hg ha,
    complexTrace_le hd g a hg ha, fun x b => complexTrace_eq_inverseGram g a ha x b⟩
  intro x
  obtain ⟨e, hJ, he⟩ := exists_normalizingFrame hd g hg x
  exact ⟨e, hJ, he, complexTrace_eq_normalizedSum g a ha x e hJ he⟩

/-- The complete native physical mixed trace producer. -/
theorem physical_mixed_trace :
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
    ∀ (n : ℕ), Module.finrank ℂ E = n + 1 →
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2),
      (∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w) →
      (∀ x v w, a x ![J x v, J x w] = a x ![v,w]) →
      let w := ComplexManifold.canonicalFundamentalForm g
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      (∃ b : Module.Basis (Fin (2 * (n + 1))) ℝ E, IsComplexPairedBasis b) ∧
      (∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        Integrable (fun x => f x * complexTrace g a x) μ) ∧
      (∀ (c : OpenPartialHomeomorph M E), c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
        ∀ (b : Module.Basis (Fin (2 * (n + 1))) ℝ E), IsComplexPairedBasis b →
        let D := chartGramDensity g c b
        let W := chartCoefficient c b (fun x =>
          ((n + 1).factorial : ℝ)⁻¹ • exteriorPower (w x) (n + 1))
        let A := chartCoefficient c b (fun x => mixedTop n (a x) (w x))
        (∀ z ∈ c.target, 0 < D z ∧ W z = D z ∧
          A z = complexTrace g a (c.symm z) * D z) ∧
        Measure.map c (μ.restrict c.source) =
          (b.addHaar.restrict c.target).withDensity (fun z => ENNReal.ofReal (D z)) ∧
        (∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
          tsupport f ⊆ c.source →
          IntegrableOn (fun z => f (c.symm z) * A z) c.target b.addHaar ∧
          (∫ x, f x * complexTrace g a x ∂μ) =
            ∫ z in c.target, f (c.symm z) * A z ∂b.addHaar)) ∧
      (∀ h : SmoothRiemannianMetric 𝓘(ℝ, E) M,
        ∀ x (b : Module.Basis (Fin (2 * (n + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x)),
          riemannianVolumeDensity h g x =
            Real.sqrt ((metricGram g x b).det / (metricGram h x b).det)) := by
  intro E _ _ _ M _ _ _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro n hd g a hg ha
  refine ⟨exists_complexPairedBasis hd, integrable_mul_complexTrace g a, ?_,
    fun h x b => riemannianVolumeDensity_eq_gram_ratio h g x b⟩
  intro c hc b hb
  exact ⟨chart_mixed_coefficients hd g a hg ha c hc b hb,
    map_riemannianVolumeMeasure_chart g c hc b,
    integral_mul_complexTrace_eq_chart hd g a hg ha c hc b hb⟩

/-- The complete native scaling producer. -/
theorem scaling :
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    ∀ (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2)
      (lam : ℝ), 0 < lam → (∀ x v w, h.inner x v w = lam * g.inner x v w) →
      (∀ x, complexTrace h a x = complexTrace g a x / lam) ∧
      (∀ (n : ℕ) x, exteriorPower (ComplexManifold.canonicalFundamentalForm h x) n =
        lam ^ n • exteriorPower (ComplexManifold.canonicalFundamentalForm g x) n) := by
  intro E _ _ _ M _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  intro g h a lam hlam heq
  exact ⟨complexTrace_scaled g h a lam hlam.ne' heq,
    exteriorPower_fundamentalForm_scaled g h lam heq⟩

/-- The complete native dimension zero producer. -/
theorem dimension_zero :
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    Module.finrank ℂ E = 0 →
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : DifferentialForm 𝓘(ℝ, E) M 2),
      (∀ x, a x = 0 ∧ realTrace g a x = 0 ∧ complexTrace g a x = 0) ∧
      (∀ x (v : Fin 0 → TangentSpace 𝓘(ℝ, E) x),
        exteriorPower (ComplexManifold.canonicalFundamentalForm g x) 0 v = 1) := by
  intro E _ _ _ M _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  intro hd g a
  exact ⟨form_and_trace_eq_zero hd g a, fun _ _ => rfl⟩


set_option backward.isDefEq.respectTransparency false in
/-- A fixed positive bilinear form gives a smooth metric in the original model topology. -/
def constantMetric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    SmoothRiemannianMetric 𝓘(ℝ, V) V where
  inner _ := B
  symm _ := hs
  pos _ := hp
  isVonNBounded _ := Geometry.posDef_isVonNBounded B hp
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contMDiffAt_const (c := B)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- The exact Gram formulas used by the proposed C1 interface are physical metric formulas. -/
theorem gram_compatibility :
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
    ∀ (omegaForm h γ : DifferentialForm 𝓘(ℝ, E) M 2)
      (homegaForm : ∀ x v w, omegaForm x ![J x v,J x w] = omegaForm x ![v,w])
      (hh : ∀ x v w, h x ![J x v,J x w] = h x ![v,w])
      (_hγ : ∀ x v w, γ x ![J x v,J x w] = γ x ![v,w])
      (pomegaForm : ∀ x v, v ≠ 0 → 0 < omegaForm x ![v,J x v])
      (ph : ∀ x v, v ≠ 0 → 0 < h x ![v,J x v]),
    let gomegaForm := metricOfPositiveReal11Form J omegaForm
      ComplexManifold.canonicalRealTangentJ_sq homegaForm pomegaForm
    let gh := metricOfPositiveReal11Form J h ComplexManifold.canonicalRealTangentJ_sq hh ph
    let gram := fun (a : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) => Matrix.of
      (fun i j : Fin (Module.finrank ℝ E) => a x
        ![(Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) x),
          J x (Module.finBasis ℝ E j : TangentSpace 𝓘(ℝ, E) x)])
    (∀ x, complexTrace gomegaForm γ x = ((gram omegaForm x)⁻¹ * gram γ x).trace / 2) ∧
    (∀ x, riemannianVolumeDensity gh gomegaForm x =
      Real.sqrt ((gram omegaForm x).det / (gram h x).det)) ∧
    riemannianVolumeMeasure 𝓘(ℝ, E) M gomegaForm =
      (riemannianVolumeMeasure 𝓘(ℝ, E) M gh).withDensity
        (fun x => ENNReal.ofReal (Real.sqrt ((gram omegaForm x).det / (gram h x).det))) := by
  intro E _ _ _ M _ _ _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro omegaForm h γ homega hh hγ pomega ph
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let g := metricOfPositiveReal11Form J omegaForm
    ComplexManifold.canonicalRealTangentJ_sq homega pomega
  let q := metricOfPositiveReal11Form J h ComplexManifold.canonicalRealTangentJ_sq hh ph
  let b (x : M) : Module.Basis (Fin (Module.finrank ℝ E)) ℝ
      (TangentSpace 𝓘(ℝ, E) x) := Module.finBasis ℝ E
  have hg (x : M) : metricGram g x (b x) = formGram omegaForm x (b x) := by
    ext i j
    exact metricOfPositiveReal11Form_inner J omegaForm
      ComplexManifold.canonicalRealTangentJ_sq homega pomega x _ _
  have hq (x : M) : metricGram q x (b x) = formGram h x (b x) := by
    ext i j
    exact metricOfPositiveReal11Form_inner J h
      ComplexManifold.canonicalRealTangentJ_sq hh ph x _ _
  have hd (x : M) : riemannianVolumeDensity q g x =
      Real.sqrt ((formGram omegaForm x (b x)).det / (formGram h x (b x)).det) := by
    rw [riemannianVolumeDensity_eq_gram_ratio q g x (b x), hg, hq]
  refine ⟨?_, hd, ?_⟩
  · intro x
    rw [complexTrace_eq_inverseGram g γ hγ x (b x), hg]
    rfl
  · rw [riemannianVolumeMeasure_eq_withDensity q g]
    congr 1
    funext x
    rw [hd]
    rfl

/-- The rank-volume estimate and the native trace inequality give the sharp mixed-mass exponent. -/
theorem exists_thickened_mixed_mass_bound :
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
    ∀ (θ h : DifferentialForm 𝓘(ℝ, E) M 2) (r : ℕ) (K : Set M),
      r < Module.finrank ℂ E → IsCompact K →
      (∀ x v w, θ x ![J x v,J x w] = θ x ![v,w]) →
      (∀ x v, 0 ≤ θ x ![v,J x v]) →
      (∀ x v w, h x ![J x v,J x w] = h x ![v,w]) →
      (∀ x v, v ≠ 0 → 0 < h x ![v,J x v]) →
      (∀ x ∈ K, ∃ S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x),
        2 * (Module.finrank ℂ E - r) ≤ Module.finrank ℝ S ∧
        ∀ v ∈ S, θ x ![v,J x v] = 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M,
          (∀ x v w, g.inner x v w = θ x ![v,J x w] + δ * h x ![v,J x w]) →
          let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
          IntegrableOn (complexTrace g h) K μ ∧
          0 ≤ (∫ x in K, complexTrace g h x ∂μ) ∧
          (∫ x in K, complexTrace g h x ∂μ) ≤ C * δ ^ (Module.finrank ℂ E - r - 1) := by
  intro E _ _ _ M _ _ _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro θ h r K hr hK hθJ hθpos hhJ hhpos hnull
  obtain ⟨n, hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Module.finrank ℂ E ≠ 0 by omega)
  obtain ⟨C, hC, hvol⟩ := ThickenedRankVolume.exists_thickened_volume_bound
    θ h r hθJ hθpos hhJ hhpos hK hnull
  refine ⟨(n+1 : ℝ)*C, mul_pos (by positivity) hC, ?_⟩
  intro δ hδ hδ1 g hg
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hgJ : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w := by
    intro x v w
    rw [hg, hg, hθJ, hhJ]
  have hnonneg (x : M) : 0 ≤ complexTrace g h x := by
    apply complexTrace_nonneg hd g h hgJ hhJ x
    intro v
    by_cases hv : v = 0
    · subst v
      simp only [_root_.map_zero]
      exact le_of_eq ((h x).map_eq_zero_of_eq ![0, 0] (by rfl) (by decide : (0 : Fin 2) ≠ 1)).symm
    · exact (hhpos x v hv).le
  have hbound (x : M) : complexTrace g h x ≤ (n+1 : ℝ)/δ := by
    apply complexTrace_le hd g h hgJ hhJ x δ hδ
    intro v
    rw [hg]
    exact le_add_of_nonneg_left (hθpos x v)
  have hI : IntegrableOn (complexTrace g h) K μ :=
    (contMDiff_complexTrace g h).continuous.continuousOn.integrableOn_compact hK
  refine ⟨hI, integral_nonneg (fun x => hnonneg x), ?_⟩
  have hv := hvol δ hδ hδ1 g hg
  have hvreal : μ.real K ≤ C * δ ^ (Module.finrank ℂ E-r) := by
    exact (ENNReal.toReal_le_toReal hK.measure_ne_top ENNReal.ofReal_ne_top).mpr hv |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  calc
    (∫ x in K, complexTrace g h x ∂μ) ≤ ∫ _x in K, (n+1 : ℝ)/δ ∂μ :=
      setIntegral_mono_on hI (integrableOn_const hK.measure_ne_top) hK.measurableSet
        (fun x _ => hbound x)
    _ = ((n+1 : ℝ)/δ) * μ.real K := by rw [setIntegral_const]; simp [mul_comm]
    _ ≤ ((n+1 : ℝ)/δ) * (C * δ ^ (Module.finrank ℂ E-r)) :=
      mul_le_mul_of_nonneg_left hvreal (by positivity)
    _ = ((n+1 : ℝ)*C) * δ ^ (Module.finrank ℂ E-r-1) := by
      have he : Module.finrank ℂ E-r = (Module.finrank ℂ E-r-1)+1 := by omega
      conv_lhs => rw [he, pow_succ]
      field_simp


section Proportional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

/-- The fundamental form of a proportional Hermitian metric has the expected complex trace. -/
theorem complexTrace_proportional
    (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : ℝ)
    (hh : ∀ x v w, h.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = h.inner x v w)
    (hrel : ∀ x v w, h.inner x v w = c * g.inner x v w) (x : M) :
    complexTrace g (ComplexManifold.canonicalFundamentalForm h) x =
      c * Module.finrank ℂ E := by
  have hw : raisedEndomorphism g (ComplexManifold.canonicalFundamentalForm h) x =
      c • LinearMap.id := by
    ext v
    apply (metricFlatMap g x).injective
    ext z
    rw [metricFlatMap_apply, inner_raisedEndomorphism,
      ComplexManifold.canonicalFundamentalForm_apply h hh, hh, hrel]
    simp
  unfold complexTrace realTrace
  rw [hw, map_smul, LinearMap.trace_id]
  have hr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * Module.finrank ℂ E :=
    finrank_real_of_complex E
  rw [hr]
  push_cast
  ring

omit [FiniteDimensional ℂ E] in
private theorem fundamentalForm_invariant (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) :
    ∀ x v w, ComplexManifold.canonicalFundamentalForm g x
      ![ComplexManifold.canonicalRealTangentJ x v, ComplexManifold.canonicalRealTangentJ x w] =
      ComplexManifold.canonicalFundamentalForm g x ![v,w] := by
  intro x v w
  rw [ComplexManifold.canonicalFundamentalForm_apply g hg,
    ComplexManifold.canonicalFundamentalForm_apply g hg, hg]
end Proportional

section ModelConsumers
private local instance (d : ℕ) : MeasurableSpace (Model d) := borel (Model d)
private local instance (d : ℕ) : BorelSpace (Model d) := ⟨rfl⟩

private def scaledMetric (d : ℕ) (c : ℝ) (hc : 0 < c) :
    SmoothRiemannianMetric 𝓘(ℝ, Model d) (Model d) :=
  constantMetric (c • innerSL ℝ (E := Model d))
    (fun v w => by
      change c * inner ℝ v w = c * inner ℝ w v
      rw [real_inner_comm])
    (fun v hv => mul_pos hc (real_inner_self_pos.mpr hv))

private theorem scaledMetric_inner (d : ℕ) (c : ℝ) (hc : 0 < c) (x : Model d)
    (v w : TangentSpace 𝓘(ℝ, Model d) x) :
    (scaledMetric d c hc).inner x v w = c * inner ℝ v w := rfl

private theorem scaledMetric_hermitian (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ x v w, (scaledMetric d c hc).inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = (scaledMetric d c hc).inner x v w := by
  intro x v w
  rw [scaledMetric_inner, scaledMetric_inner, canonicalJ_apply, canonicalJ_apply]
  have hi (v w : Model d) : inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w := by
    simp [PiLp.inner_apply, real_inner_eq_re_inner ℂ]
  exact congrArg (c * ·) (hi v w)

private theorem scaledMetric_volume (n : ℕ) (c : ℝ) (hc : 0 < c) :
    riemannianVolumeMeasure 𝓘(ℝ, Model (n + 1)) (Model (n + 1)) (scaledMetric (n + 1) c hc) =
      ENNReal.ofReal (c^(n + 1)) • (volume : Measure (Model (n + 1))) := by
  let q := euclideanMetric (E := Model (n + 1))
  let g := scaledMetric (n + 1) c hc
  have hq (x : Model (n + 1)) : metricGram q x (Kahler.realBasis n).toBasis = 1 := by
    ext i j
    exact (Kahler.realBasis n).inner_eq_ite i j
  have hg (x : Model (n + 1)) : metricGram g x (Kahler.realBasis n).toBasis = c • (1 :
      Matrix (Fin (2*(n + 1))) (Fin (2*(n + 1))) ℝ) := by
    ext i j
    change c * inner ℝ (Kahler.realBasis n i) (Kahler.realBasis n j) = c * _
    rw [(Kahler.realBasis n).inner_eq_ite]
    rfl
  have hd (x : Model (n + 1)) : riemannianVolumeDensity q g x = c^(n + 1) := by
    rw [riemannianVolumeDensity_eq_gram_ratio q g x (Kahler.realBasis n).toBasis,
      hg, hq, Matrix.det_smul, Matrix.det_one]
    simp only [Fintype.card_fin, mul_one, div_one]
    rw [Nat.mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]
  rw [riemannianVolumeMeasure_eq_withDensity q g, show (fun x => ENNReal.ofReal
    (riemannianVolumeDensity q g x)) = fun _ => ENNReal.ofReal (c^(n + 1)) by funext x; rw [hd]]
  rw [withDensity_const, riemannianVolumeMeasure_euclideanMetric]

/-- The inhabited rank-zero model retains its actual unit volume. -/
theorem dimension_zero_model :
  letI : MeasurableSpace (Model 0) := borel (Model 0)
  letI : BorelSpace (Model 0) := ⟨rfl⟩
  ∃ g : SmoothRiemannianMetric 𝓘(ℝ, Model 0) (Model 0),
    (∀ x v w, g.inner x v w =
      inner ℝ (show Model 0 from v) (show Model 0 from w)) ∧
    (∀ a : DifferentialForm 𝓘(ℝ, Model 0) (Model 0) 2,
      ∀ x, a x = 0 ∧ complexTrace g a x = 0 ∧
        exteriorPower (ComplexManifold.canonicalFundamentalForm g x) 0 (fun i => Fin.elim0 i) = 1) ∧
    riemannianVolumeMeasure 𝓘(ℝ, Model 0) (Model 0) g = volume ∧
    (∫ _x : Model 0, (1 : ℝ) ∂riemannianVolumeMeasure 𝓘(ℝ, Model 0) (Model 0) g) = 1 := by
  let g := euclideanMetric (E := Model 0)
  refine ⟨g, fun _ _ _ => rfl, ?_, riemannianVolumeMeasure_euclideanMetric, ?_⟩
  · intro a x
    have h := form_and_trace_eq_zero (show Module.finrank ℂ (Model 0) = 0 by simp) g a x
    exact ⟨h.1, h.2.2, rfl⟩
  · rw [riemannianVolumeMeasure_euclideanMetric]
    have hv : (volume : Measure (Model 0)) univ = 1 := by
      have hs : parallelepiped (stdOrthonormalBasis ℝ (Model 0)) = univ := by
        ext x
        rw [Subsingleton.elim x 0]
        simp only [mem_univ, iff_true]
        exact (mem_parallelepiped_iff _ _).mpr ⟨0, ⟨le_rfl, by intro i; simp⟩, by simp⟩
      rw [← hs]
      exact (stdOrthonormalBasis ℝ (Model 0)).volume_parallelepiped
    simp [measureReal_def, hv]

/-- The empty open model is separate from the inhabited zero-dimensional model. -/
theorem empty_domain :
  let Ω : TopologicalSpace.Opens (Model 2) := ⊥
  letI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  letI : SigmaCompactSpace Ω := inferInstance
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, Model 2) Ω)
    (a : DifferentialForm 𝓘(ℝ, Model 2) Ω 2),
    riemannianVolumeMeasure 𝓘(ℝ, Model 2) Ω g = 0 ∧
    (∫ x, complexTrace g a x ∂riemannianVolumeMeasure 𝓘(ℝ, Model 2) Ω g) = 0 := by
  let Ω : TopologicalSpace.Opens (Model 2) := ⊥
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let : SigmaCompactSpace Ω := inferInstance
  dsimp only
  intro g a
  have h : riemannianVolumeMeasure 𝓘(ℝ, Model 2) (⊥ : TopologicalSpace.Opens (Model 2)) g = 0 :=
    by
      refine @Measure.ext Ω (borel Ω) _ _ (fun s hs => ?_)
      have he : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x _ => x.2)
      simp [he]
  exact ⟨h, by rw [h]; simp⟩

/-- Dimension one realizes both scalar factors and the physical volume normalization. -/
theorem dimension_one_model :
  letI : MeasurableSpace (Model 1) := borel (Model 1)
  letI : BorelSpace (Model 1) := ⟨rfl⟩
  ∀ lam τ : ℝ, 0 < lam → 0 < τ →
  ∃ g h : SmoothRiemannianMetric 𝓘(ℝ, Model 1) (Model 1),
    (∀ x v w, g.inner x v w = lam * inner ℝ (show Model 1 from v) (show Model 1 from w)) ∧
    (∀ x v w, h.inner x v w = τ * inner ℝ (show Model 1 from v) (show Model 1 from w)) ∧
    let a := ComplexManifold.canonicalFundamentalForm h
    let w := ComplexManifold.canonicalFundamentalForm g
    (∀ x, complexTrace g a x = τ / lam ∧ realTrace g a x = 2 * τ / lam ∧
      complexTrace g a x • exteriorPower (w x) 1 = mixedTop 0 (a x) (w x)) ∧
    riemannianVolumeMeasure 𝓘(ℝ, Model 1) (Model 1) g =
      ENNReal.ofReal lam • (volume : Measure (Model 1)) ∧
    (∀ f : Model 1 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, f x * complexTrace g a x
        ∂riemannianVolumeMeasure 𝓘(ℝ, Model 1) (Model 1) g) = τ * ∫ x, f x) := by
  intro lam τ hlam hτ
  let g := scaledMetric 1 lam hlam
  let h := scaledMetric 1 τ hτ
  have htrace (x : Model 1) : complexTrace g (ComplexManifold.canonicalFundamentalForm h) x =
      τ / lam := by
    have ht := complexTrace_proportional g h (τ/lam) (scaledMetric_hermitian 1 τ hτ)
      (fun x v w => by
        change τ * inner ℝ v w = τ/lam * (lam * inner ℝ v w)
        field_simp) x
    simpa using ht
  refine ⟨g, h, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro x
    refine ⟨htrace x, ?_, ?_⟩
    · rw [realTrace_eq_two_mul, htrace]
      ring
    · have hm := complexTrace_smul_volumeForm (n := 0) (by simp : Module.finrank ℂ (Model 1) = 1)
        g (ComplexManifold.canonicalFundamentalForm h) (scaledMetric_hermitian 1 lam hlam)
        (fundamentalForm_invariant h (scaledMetric_hermitian 1 τ hτ)) x
      ext v
      have hv := congrArg (fun T => T v) hm
      change complexTrace g (ComplexManifold.canonicalFundamentalForm h) x *
        (((0+1).factorial : ℝ)⁻¹ * exteriorPower
          (ComplexManifold.canonicalFundamentalForm g x) 1 v) = _ at hv
      norm_num only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at hv
      exact hv
  · simpa using scaledMetric_volume 0 lam hlam
  · intro f _ _
    rw [show riemannianVolumeMeasure 𝓘(ℝ, Model 1) (Model 1) g =
      ENNReal.ofReal lam • volume by simpa using scaledMetric_volume 0 lam hlam]
    simp_rw [htrace]
    rw [integral_smul_measure, integral_mul_const, ENNReal.toReal_ofReal hlam.le]
    simp only [smul_eq_mul]
    field_simp


private def coord (i : Fin 2) : Model 2 →L[ℝ] ℂ :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).restrictScalars ℝ

private def nonDiagonalB : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := ℂ)).bilinearComp (coord 0 + coord 1) (coord 0 + coord 1) +
    (innerSL ℝ (E := ℂ)).bilinearComp (coord 1) (coord 1)

private def diagonalB : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ :=
  (3 : ℝ) • (innerSL ℝ (E := ℂ)).bilinearComp (coord 0) (coord 0) +
    (2 : ℝ) • (innerSL ℝ (E := ℂ)).bilinearComp (coord 1) (coord 1)

private theorem nonDiagonalB_apply (v w : Model 2) :
    nonDiagonalB v w = inner ℝ (v 0+v 1) (w 0+w 1)+inner ℝ (v 1) (w 1) := rfl
private theorem diagonalB_apply (v w : Model 2) :
    diagonalB v w = 3*inner ℝ (v 0) (w 0)+2*inner ℝ (v 1) (w 1) := rfl

private theorem nonDiagonalB_symm (v w : Model 2) : nonDiagonalB v w = nonDiagonalB w v := by
  change inner ℝ (v 0+v 1) (w 0+w 1)+inner ℝ (v 1) (w 1) = _
  rw [real_inner_comm (w 0+w 1) (v 0+v 1), real_inner_comm (w 1) (v 1)]
  rfl

private theorem nonDiagonalB_pos (v : Model 2) (hv : v ≠ 0) : 0 < nonDiagonalB v v := by
  change 0 < inner ℝ (v 0+v 1) (v 0+v 1)+inner ℝ (v 1) (v 1)
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    simpa [h1] using real_inner_self_pos.mpr h0
  · exact add_pos_of_nonneg_of_pos (real_inner_self_nonneg) (real_inner_self_pos.mpr h1)

private theorem diagonalB_symm (v w : Model 2) : diagonalB v w = diagonalB w v := by
  change 3*inner ℝ (v 0) (w 0)+2*inner ℝ (v 1) (w 1) = _
  rw [real_inner_comm (w 0) (v 0), real_inner_comm (w 1) (v 1)]
  rfl

private theorem diagonalB_pos (v : Model 2) (hv : v ≠ 0) : 0 < diagonalB v v := by
  change 0 < 3*inner ℝ (v 0) (v 0)+2*inner ℝ (v 1) (v 1)
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    have := real_inner_self_pos.mpr h0
    simp only [h1, inner_zero_right, mul_zero, add_zero]
    positivity
  · have := real_inner_self_nonneg (x := v 0)
    have := real_inner_self_pos.mpr h1
    positivity

private def nonDiagonalMetric : SmoothRiemannianMetric 𝓘(ℝ, Model 2) (Model 2) :=
  constantMetric nonDiagonalB nonDiagonalB_symm nonDiagonalB_pos
private def diagonalMetric : SmoothRiemannianMetric 𝓘(ℝ, Model 2) (Model 2) :=
  constantMetric diagonalB diagonalB_symm diagonalB_pos

private theorem complex_inner_I (z w : ℂ) : inner ℝ (Complex.I*z) (Complex.I*w) = inner ℝ z w := by
  simp [real_inner_eq_re_inner ℂ]

private theorem nonDiagonalMetric_hermitian : ∀ x v w,
    nonDiagonalMetric.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = nonDiagonalMetric.inner x v w := by
  have hB (v w : Model 2) : nonDiagonalB (Complex.I • v) (Complex.I • w) =
      nonDiagonalB v w := by
    rw [nonDiagonalB_apply, nonDiagonalB_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← mul_add, ← mul_add, complex_inner_I, complex_inner_I]
  intro x v w
  rw [canonicalJ_apply, canonicalJ_apply]
  exact hB v w

private theorem diagonalMetric_hermitian : ∀ x v w,
    diagonalMetric.inner x (ComplexManifold.canonicalRealTangentJ x v)
      (ComplexManifold.canonicalRealTangentJ x w) = diagonalMetric.inner x v w := by
  have hB (v w : Model 2) : diagonalB (Complex.I • v) (Complex.I • w) =
      diagonalB v w := by
    rw [diagonalB_apply, diagonalB_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [complex_inner_I, complex_inner_I]
  intro x v w
  rw [canonicalJ_apply, canonicalJ_apply]
  exact hB v w

private def nonDiagonalGram : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,1,0; 0,1,0,1; 1,0,2,0; 0,1,0,2]
private def diagonalGram : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3,0,0,0; 0,3,0,0; 0,0,2,0; 0,0,0,2]

private theorem nonDiagonalMetric_gram (x : Model 2) :
    metricGram nonDiagonalMetric x (Kahler.realBasis 1).toBasis = nonDiagonalGram := by
  ext i j
  change nonDiagonalB (Kahler.realBasis 1 i) (Kahler.realBasis 1 j) = _
  rw [nonDiagonalB_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Kahler.realBasis_apply, ClosedForm.realFrame, basisVector, complexJ_apply,
      nonDiagonalGram, real_inner_eq_re_inner ℂ]

private theorem diagonalMetric_gram (x : Model 2) :
    metricGram diagonalMetric x (Kahler.realBasis 1).toBasis = diagonalGram := by
  ext i j
  change diagonalB (Kahler.realBasis 1 i) (Kahler.realBasis 1 j) = _
  rw [diagonalB_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Kahler.realBasis_apply, ClosedForm.realFrame, basisVector, complexJ_apply,
      diagonalGram, real_inner_eq_re_inner ℂ]

private theorem nonDiagonalGram_det : nonDiagonalGram.det = 1 := by
  norm_num [nonDiagonalGram, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three,
    Matrix.det_fin_two, Fin.succAbove]

private theorem nonDiagonalGram_inverse : nonDiagonalGram⁻¹ =
    !![2,0,-1,0; 0,2,0,-1; -1,0,1,0; 0,-1,0,1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [nonDiagonalGram, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem nonDiagonalMetric_trace (x : Model 2) :
    complexTrace nonDiagonalMetric
      (ComplexManifold.canonicalFundamentalForm diagonalMetric) x = 8 := by
  rw [complexTrace_eq_inverseGram nonDiagonalMetric _
    (fundamentalForm_invariant diagonalMetric diagonalMetric_hermitian) x
      (Kahler.realBasis 1).toBasis]
  have hG : formGram (ComplexManifold.canonicalFundamentalForm diagonalMetric) x
      (Kahler.realBasis 1).toBasis = diagonalGram := by
    rw [← diagonalMetric_gram x]
    ext i j
    exact (ComplexManifold.canonicalFundamentalForm_apply diagonalMetric
      diagonalMetric_hermitian x _ _).trans (diagonalMetric_hermitian x _ _)
  rw [nonDiagonalMetric_gram, hG, nonDiagonalGram_inverse]
  norm_num [diagonalGram, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]


private theorem realBasis_paired (n : ℕ) (x : Model (n + 1)) (i : Fin (n + 1)) :
    Kahler.realBasis n ⟨2*i.val+1, by omega⟩ = ComplexManifold.canonicalRealTangentJ x
      (Kahler.realBasis n ⟨2*i.val, by omega⟩) := by
  erw [canonicalJ_apply]
  have h0 : (⟨2*i.val, by omega⟩ : Fin (2*(n + 1))) = pairIndex n (i, 0) := by
    apply Fin.ext
    simp [pairIndex, finProdFinEquiv, Nat.mul_comm]
  have h1 : (⟨2*i.val+1, by omega⟩ : Fin (2*(n + 1))) = pairIndex n (i, 1) := by
    apply Fin.ext
    simp [pairIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [h0, h1, realBasis_pair_one, realBasis_pair_zero]

private theorem modelVolume_of_gramDet (n : ℕ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 1)) (Model (n + 1))) (D : ℝ) (hD : 0 ≤ D)
    (hdet : ∀ x, (metricGram g x (Kahler.realBasis n).toBasis).det = D ^ 2) :
    riemannianVolumeMeasure 𝓘(ℝ, Model (n + 1)) (Model (n + 1)) g =
      ENNReal.ofReal D • (volume : Measure (Model (n + 1))) := by
  let q := euclideanMetric (E := Model (n + 1))
  have hq (x : Model (n + 1)) : metricGram q x (Kahler.realBasis n).toBasis = 1 := by
    ext i j
    exact (Kahler.realBasis n).inner_eq_ite i j
  have hd (x : Model (n + 1)) : riemannianVolumeDensity q g x = D := by
    rw [riemannianVolumeDensity_eq_gram_ratio q g x (Kahler.realBasis n).toBasis,
      hdet, hq, Matrix.det_one, div_one, Real.sqrt_sq hD]
  rw [riemannianVolumeMeasure_eq_withDensity q g, show (fun x => ENNReal.ofReal
    (riemannianVolumeDensity q g x)) = fun _ => ENNReal.ofReal D by funext x; rw [hd]]
  rw [withDensity_const, riemannianVolumeMeasure_euclideanMetric]

private theorem nonDiagonalMetric_volume :
    riemannianVolumeMeasure 𝓘(ℝ, Model 2) (Model 2) nonDiagonalMetric = volume := by
  have h := modelVolume_of_gramDet 1 nonDiagonalMetric 1 (by norm_num)
    (fun x => by rw [nonDiagonalMetric_gram, nonDiagonalGram_det]; norm_num)
  simpa using h

private theorem nonDiagonalMetric_top (x : Model 2) :
    (((2 : ℕ).factorial : ℝ)⁻¹ • exteriorPower
      (ComplexManifold.canonicalFundamentalForm nonDiagonalMetric x) 2)
        (Kahler.realBasis 1) = 1 := by
  have h := volumeForm_apply_pairedBasis (by simp : Module.finrank ℂ (Model 2) = 1+1)
    nonDiagonalMetric nonDiagonalMetric_hermitian x (Kahler.realBasis 1).toBasis
    (realBasis_paired 1 x)
  rw [nonDiagonalMetric_gram, nonDiagonalGram_det, Real.sqrt_one] at h
  exact h

private theorem nonDiagonalMetric_mixed (x : Model 2) :
    mixedTop 1 (ComplexManifold.canonicalFundamentalForm diagonalMetric x)
      (ComplexManifold.canonicalFundamentalForm nonDiagonalMetric x) (Kahler.realBasis 1) = 8 := by
  have h := congrArg (fun T => T (Kahler.realBasis 1))
    (complexTrace_smul_volumeForm (n := 1) (by simp : Module.finrank ℂ (Model 2) = 2)
      nonDiagonalMetric (ComplexManifold.canonicalFundamentalForm diagonalMetric)
      nonDiagonalMetric_hermitian (fundamentalForm_invariant _ diagonalMetric_hermitian) x)
  change complexTrace nonDiagonalMetric
    (ComplexManifold.canonicalFundamentalForm diagonalMetric) x *
    ((((2 : ℕ).factorial : ℝ)⁻¹ • exteriorPower
      (ComplexManifold.canonicalFundamentalForm nonDiagonalMetric x) 2)
        (Kahler.realBasis 1)) = _ at h
  rw [nonDiagonalMetric_trace, nonDiagonalMetric_top, mul_one] at h
  exact h.symm

private def scaledNonDiagonalMetric (lam : ℝ) (hlam : 0 < lam) :
    SmoothRiemannianMetric 𝓘(ℝ, Model 2) (Model 2) :=
  constantMetric (lam • nonDiagonalB)
    (fun v w => by
      change lam*nonDiagonalB v w = lam*nonDiagonalB w v
      rw [nonDiagonalB_symm])
    (fun v hv => mul_pos hlam (nonDiagonalB_pos v hv))

private theorem scaledNonDiagonalMetric_inner (lam : ℝ) (hlam : 0 < lam) (x : Model 2)
    (v w : TangentSpace 𝓘(ℝ, Model 2) x) :
    (scaledNonDiagonalMetric lam hlam).inner x v w = lam*nonDiagonalMetric.inner x v w := rfl

private theorem scaledNonDiagonalMetric_gram (lam : ℝ) (hlam : 0 < lam) (x : Model 2) :
    metricGram (scaledNonDiagonalMetric lam hlam) x (Kahler.realBasis 1).toBasis =
      lam • nonDiagonalGram := by
  rw [← nonDiagonalMetric_gram x]
  rfl

private theorem scaledNonDiagonalMetric_det (lam : ℝ) (hlam : 0 < lam) (x : Model 2) :
    (metricGram (scaledNonDiagonalMetric lam hlam) x (Kahler.realBasis 1).toBasis).det =
      (lam ^ 2) ^ 2 := by
  rw [scaledNonDiagonalMetric_gram, Matrix.det_smul, nonDiagonalGram_det]
  norm_num
  ring

/-- A genuinely non-diagonal positive metric tests the full physical mixed-volume family. -/
theorem non_diagonal_model :
  letI : MeasurableSpace (Model 2) := borel (Model 2)
  letI : BorelSpace (Model 2) := ⟨rfl⟩
  ∃ g h : SmoothRiemannianMetric 𝓘(ℝ, Model 2) (Model 2),
    (∀ x v w, g.inner x v w =
      inner ℝ ((show Model 2 from v) 0 + (show Model 2 from v) 1)
        ((show Model 2 from w) 0 + (show Model 2 from w) 1) +
      inner ℝ ((show Model 2 from v) 1) ((show Model 2 from w) 1)) ∧
    (∀ x v w, h.inner x v w =
      3 * inner ℝ ((show Model 2 from v) 0) ((show Model 2 from w) 0) +
      2 * inner ℝ ((show Model 2 from v) 1) ((show Model 2 from w) 1)) ∧
    let a := ComplexManifold.canonicalFundamentalForm h
    let w := ComplexManifold.canonicalFundamentalForm g
    (∀ x, realTrace g a x = 16 ∧ complexTrace g a x = 8) ∧
    (∀ x, (((2 : ℕ).factorial : ℝ)⁻¹ • exteriorPower (w x) 2)
      (Kahler.realBasis 1) = 1 ∧ mixedTop 1 (a x) (w x) (Kahler.realBasis 1) = 8) ∧
    riemannianVolumeMeasure 𝓘(ℝ, Model 2) (Model 2) g = volume ∧
    (∀ f : Model 2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable (fun x => f x * complexTrace g a x)
        (riemannianVolumeMeasure 𝓘(ℝ, Model 2) (Model 2) g) ∧
      (∫ x, f x * complexTrace g a x
        ∂riemannianVolumeMeasure 𝓘(ℝ, Model 2) (Model 2) g) = 8 * ∫ x, f x) ∧
    (∀ lam : ℝ, 0 < lam → ∃ glam : SmoothRiemannianMetric 𝓘(ℝ, Model 2) (Model 2),
      (∀ x v w, glam.inner x v w = lam * g.inner x v w) ∧
      (∀ x, complexTrace glam a x = 8 / lam ∧
        mixedTop 1 (a x) (ComplexManifold.canonicalFundamentalForm glam x)
          (Kahler.realBasis 1) = 8 * lam) ∧
      riemannianVolumeMeasure 𝓘(ℝ, Model 2) (Model 2) glam =
        ENNReal.ofReal (lam ^ 2) • (volume : Measure (Model 2))) := by
  let g := nonDiagonalMetric
  let h := diagonalMetric
  let a := ComplexManifold.canonicalFundamentalForm h
  refine ⟨g, h, ?_, ?_, ?_, ?_, nonDiagonalMetric_volume, ?_, ?_⟩
  · intro x v w
    exact nonDiagonalB_apply v w
  · intro x v w
    exact diagonalB_apply v w
  · intro x
    refine ⟨?_, nonDiagonalMetric_trace x⟩
    rw [realTrace_eq_two_mul, nonDiagonalMetric_trace]
    norm_num
  · intro x
    exact ⟨nonDiagonalMetric_top x, nonDiagonalMetric_mixed x⟩
  · intro f hf hfc
    refine ⟨integrable_mul_complexTrace g a f hf.contMDiff hfc, ?_⟩
    rw [nonDiagonalMetric_volume]
    have ht : ∀ x, complexTrace g a x = 8 := nonDiagonalMetric_trace
    calc
      _ = ∫ x, f x * (8 : ℝ) := integral_congr_ae
        (Filter.Eventually.of_forall (fun x => congrArg (f x * ·) (ht x)))
      _ = _ := by rw [integral_mul_const, mul_comm]
  · intro lam hlam
    let glam := scaledNonDiagonalMetric lam hlam
    have hscale := scaledNonDiagonalMetric_inner lam hlam
    have hJ : ∀ x v w, glam.inner x (ComplexManifold.canonicalRealTangentJ x v)
        (ComplexManifold.canonicalRealTangentJ x w) = glam.inner x v w := by
      intro x v w
      rw [hscale, hscale, nonDiagonalMetric_hermitian]
    have htrace (x : Model 2) : complexTrace glam a x = 8/lam := by
      rw [complexTrace_scaled g glam a lam hlam.ne' hscale, nonDiagonalMetric_trace]
    have htop (x : Model 2) :
        (((2 : ℕ).factorial : ℝ)⁻¹ • exteriorPower
          (ComplexManifold.canonicalFundamentalForm glam x) 2) (Kahler.realBasis 1) = lam ^ 2 := by
      have ht := volumeForm_apply_pairedBasis (by simp : Module.finrank ℂ (Model 2) = 1+1)
        glam hJ x (Kahler.realBasis 1).toBasis (realBasis_paired 1 x)
      rw [scaledNonDiagonalMetric_det, Real.sqrt_sq (sq_nonneg lam)] at ht
      exact ht
    refine ⟨glam, hscale, ?_, ?_⟩
    · intro x
      refine ⟨htrace x, ?_⟩
      have hm := congrArg (fun T => T (Kahler.realBasis 1))
        (complexTrace_smul_volumeForm (n := 1) (by simp : Module.finrank ℂ (Model 2) = 2)
          glam a hJ (fundamentalForm_invariant _ diagonalMetric_hermitian) x)
      change complexTrace glam a x *
        ((((2 : ℕ).factorial : ℝ)⁻¹ • exteriorPower
          (ComplexManifold.canonicalFundamentalForm glam x) 2) (Kahler.realBasis 1)) = _ at hm
      rw [htrace, htop] at hm
      calc
        _ = (8/lam)*(lam ^ 2) := hm.symm
        _ = 8*lam := by field_simp
    · exact modelVolume_of_gramDet 1 glam (lam ^ 2) (sq_nonneg lam)
        (scaledNonDiagonalMetric_det lam hlam)

end ModelConsumers

end DifferentialGeometry.ComplexDifferential.MixedTrace
