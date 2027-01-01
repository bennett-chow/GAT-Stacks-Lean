/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointambient
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Fixed adapted density and moving metric under the regular lift -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

/-- The fixed pluricanonical frames, discrepancies and adapted density in
preferred real coordinates. No evolving metric or velocity occurs here. -/
def nativeDiscPointStatic {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (χ : Form F Ω 2) (W : Ω → ℝ) : Prop :=
  ∃ (ℓ : ℕ) (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
  ∀ e : X.functionField →+* M.functionField,
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
  ∀ p : Y, ∃ (L : M.Opens) (f : M.functionField) (j : X) (A C : Y → ℝ) (b : Y → ℂ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      (∀ hp : p ∈ Ω, let x : Ω := ⟨p, hp⟩
        let R := fun z => ((extChartAt 𝓘(ℝ, F) x).symm z).val
        let G := fun z => Real.log (A (R z)) - (1 / (ℓ : ℝ)) * Real.log (C (R z))
        ∀ u w : TangentSpace 𝓘(ℝ, F) x,
          χ x ![u, w] = 2 * modelDdc G (extChartAt 𝓘(ℝ, F) x x) u w) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ b y ∧ b y ≠ 0 ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
          let x : Ω := ⟨y, hy'⟩
          |(tangentCoordChange 𝓘(ℝ, F) p y y : F →L[ℝ] F).det| * W x =
            A y * (‖ε y a * b y ^ ℓ‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- The algebraic parameters supply the dimension bound. At every clock the same
real Jacobian converts the physical density, so the original scalar speed and
a static frame identity imply the determinant law for the transported path. -/
def nativeDiscMarkingPointjacobianContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {X : Scheme.{0}} [IsIntegral X]
    (p₀ : M ⟶ X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (z : δ → M), Function.Injective z →
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) →
    (∀ p : Y, ∃ (t : Fin n → M.presheaf.stalk (m p)) (k : δ → Fin n),
      IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range t) ∧
      Set.InjOn k {i | z i ⤳ m p} ∧
      (∀ i, ∀ hi : z i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {t (k i)})) →
    nativeDiscPointDimension m n ∧
    ∀ {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      (j : Ω → V) (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Ω),
      nativeDiscPointTransport j h g →
      let L := fun x => |(mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) j x : F →L[ℝ] F).det|
      (∀ x, 0 < L x) ∧ (∀ t x, chartDensity (g t) x x =
        L x * chartDensity (h t) (j x) (j x)) ∧
      ∀ (χ : Form F Ω 2) (T : ℝ) (ν : ℝ → C^∞⟮𝓘(ℝ, F), Ω; ℝ⟯) (D : V → ℝ),
        (∀ y, 0 < D y) →
        nativeDiscPointStatic p₀ F m ε z α Ω χ (fun x => L x * D (j x)) →
        (∀ t ∈ Ioo 0 T, ∀ x, ν t x = 2 * Real.log
          ((n.factorial : ℝ) * chartDensity (h t) (j x) (j x) / D (j x))) →
        nativeDiscPointDet p₀ F m ε n D₀ α Ω χ T g ν

open DifferentialGeometry.Tensor.Coordinates
open Matrix

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] [ChartedSpace F U]
  [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)

private lemma jacobian_gram (g : SmoothRiemannianMetric II U) (x : U) :
    let G : F →L[ℝ] F →L[ℝ] ℝ := g.inner x
    chartGramMatrix g x x = G.toBilinForm.toMatrix (chartModelBasis F) := by
  intro G
  ext i j
  rw [chartGramMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
    chartBasisVecFiber_self, chartBasisVecFiber_self, centeredChartTangentBasis_apply,
    centeredChartTangentBasis_apply, centeredChartTangentEquiv_symm_apply,
    centeredChartTangentEquiv_symm_apply]
  rfl

private lemma jacobian_density (g : SmoothRiemannianMetric II U)
    (h : SmoothRiemannianMetric II V) (j : U → V) (hj : nativeDiscPointIsometry g h j)
    (x : U) : chartDensity g x x =
      |(mfderiv II II j x : F →L[ℝ] F).det| * chartDensity h (j x) (j x) := by
  let b := chartModelBasis F
  let K : F →L[ℝ] F := mfderiv II II j x
  let D : F →ₗ[ℝ] F := K.toLinearMap
  let A := LinearMap.toMatrix b b D
  have he : chartGramMatrix g x x = Aᵀ * chartGramMatrix h (j x) (j x) * A := by
    rw [jacobian_gram, jacobian_gram]
    unfold A b
    rw [← LinearMap.BilinForm.toMatrix_comp]
    ext i k
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
    exact hj x _ _
  have hd : (chartGramMatrix g x x).det =
      D.det ^ 2 * (chartGramMatrix h (j x) (j x)).det := by
    rw [he, det_mul, det_mul, det_transpose]
    unfold A
    rw [LinearMap.det_toMatrix]
    ring
  rw [chartDensity, hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

private lemma jacobian_pos (g : SmoothRiemannianMetric II U) (x : U) :
    0 < chartDensity g x x :=
  chartDensity_pos g x (by
    simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source F x)

private lemma jacobian_speed {a b c d k r : ℝ} (hb : 0 < b) (hd : 0 < d) (hk : 0 < k)
    (hr : r = 2 * Real.log (k * b / d)) :
    Real.exp (-(r / 2)) * (k * (a * (c * b))) = a * (c * d) := by
  rw [hr, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- Compare Gram densities first, independently of the gauge. The initial
algebraic parameters are reused in the same fixed frame at every clock. -/
theorem native_disc_marking_pointjacobian : nativeDiscMarkingPointjacobianContract := by
  intro M _ _ X _ p₀ F _ _ _ Y _ _ _ m ε n δ _ D₀ α Ω z hz hd hpar
  constructor
  · intro y
    obtain ⟨t, _, ht, -⟩ := hpar y
    exact ⟨t, ht⟩
  intro V _ _ _ j h g hj L
  have he (t : ℝ) (x : Ω) : chartDensity (g t) x x =
      L x * chartDensity (h t) (j x) (j x) := jacobian_density _ _ j (hj t) x
  refine ⟨?_, he, ?_⟩
  · intro x
    have hp := jacobian_pos (g 0) x
    rw [he] at hp
    exact pos_of_mul_pos_left hp (jacobian_pos _ _).le
  intro χ T ν D hD hW hv
  obtain ⟨ℓ, K, U, d, hℓ, hu, ht, H⟩ := hW
  refine ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, ?_⟩
  intro e he'
  obtain ⟨hdisc, hframe⟩ := H e he'
  refine ⟨hdisc, ?_⟩
  intro p
  obtain ⟨u, k, hu', hinj, hi⟩ := hpar p
  obtain ⟨O, f, i, A, C, b, ho, hi', hf, hk, hχ, hw⟩ := hframe p
  refine ⟨u, k, hu', hinj, hi, O, f, i, A, C, b, ho, hi', hf, hk, hχ, ?_⟩
  filter_upwards [hw] with y hy
  obtain ⟨ha, ha', hc, hc', hb, hb', hval⟩ := hy
  refine ⟨ha, ha', hc, hc', hb, hb', ?_⟩
  intro hy' a hq t htime x J₀
  rw [he]
  exact (jacobian_speed (a := J₀) (c := L x) (jacobian_pos (h t) (j x)) (hD _)
    (by exact_mod_cast Nat.factorial_pos n) (hv t htime x)).trans (hval hy' a hq)

end DifferentialGeometry.PDE.RicciFlow
end
