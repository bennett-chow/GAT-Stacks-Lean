/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameOneFormEnergy
import RicciFlow.Geometry.Hodge.FrameTorsion
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Direct torsion-only one-form coefficient Gaffney estimate

For an actual finite global smooth orthonormal frame made parallel by a supplied
connection, the coefficient curl/divergence energy controls all first frame
derivatives. The proof uses the actual scalar integration-by-parts identity,
the actual torsion/bracket and divergence formulas, a finite coefficient bound,
and Cauchy--Schwarz for actual Riemannian volume. No derivative of torsion enters.

The explicit, deliberately nonsharp dimensional constant is `3 * n^3`. Torsion
is measured in the ordered-slot norm, with no alternating factorial. Curl energy
has the factor `1/2` appropriate to normalized two-form norms. A companion result
allows any nonnegative constant rescaling of all energies, including probability
volume normalization without a volume-dependent estimate constant.

These are energies of actual smooth scalar coefficients in the supplied frame.
Identification with arbitrary-degree intrinsic form operators and covariant H1
spaces is not asserted here. The index type may be empty.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open Integral.Measure Integral.DivergenceTheorem Geometry.Connection
variable {ι : Type*} [Fintype ι]

private theorem abs_frame_remainder_le (u : ι → ℝ) (A : ι → ι → ℝ) (T : ι → ι → ι → ℝ)
    {t U V : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : ∀ i, |u i| ≤ U) (hA : ∀ i j, |A i j| ≤ V)
    (hT : ∀ i j k, |T i j k| ≤ t) :
    |∑ i, ∑ j, (u i * (∑ k, T i j k * A k j) +
      u i * A i j * (∑ k, T j k k) - u i * A j j * (∑ k, T i k k))| ≤
      3 * (Fintype.card ι : ℝ) ^ 3 * t * U * V := by
  have htrace (i : ι) : |∑ k, T i k k| ≤ (Fintype.card ι : ℝ) * t := by
    calc
      _ ≤ ∑ k, |T i k k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, t := Finset.sum_le_sum fun k _ => hT i k k
      _ = _ := by simp
  have hbr (i j : ι) : |∑ k, T i j k * A k j| ≤ (Fintype.card ι : ℝ) * t * V := by
    calc
      _ ≤ ∑ k, |T i j k * A k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, t * V := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hT i j k) (hA k j) (abs_nonneg _) ht
      _ = _ := by simp; ring
  have hlocal (i j : ι) :
      |u i * (∑ k, T i j k * A k j) +
        u i * A i j * (∑ k, T j k k) - u i * A j j * (∑ k, T i k k)| ≤
        3 * (Fintype.card ι : ℝ) * t * U * V := by
    calc
      _ ≤ |u i * (∑ k, T i j k * A k j)| +
          |u i * A i j * (∑ k, T j k k)| + |u i * A j j * (∑ k, T i k k)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ U * ((Fintype.card ι : ℝ) * t * V) +
          U * V * ((Fintype.card ι : ℝ) * t) + U * V * ((Fintype.card ι : ℝ) * t) := by
        simp only [abs_mul]
        exact add_le_add
          (add_le_add (mul_le_mul (hu i) (hbr i j) (abs_nonneg _) hU)
            (mul_le_mul (mul_le_mul (hu i) (hA i j) (abs_nonneg _) hU)
              (htrace j) (abs_nonneg _) (mul_nonneg hU hV)))
          (mul_le_mul (mul_le_mul (hu i) (hA j j) (abs_nonneg _) hU)
            (htrace i) (abs_nonneg _) (mul_nonneg hU hV))
      _ = _ := by ring
  calc
    _ ≤ ∑ i, |∑ j, (u i * (∑ k, T i j k * A k j) +
      u i * A i j * (∑ k, T j k k) - u i * A j j * (∑ k, T i k k))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |u i * (∑ k, T i j k * A k j) +
      u i * A i j * (∑ k, T j k k) - u i * A j j * (∑ k, T i k k)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, ∑ _ : ι, 3 * (Fintype.card ι : ℝ) * t * U * V :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlocal i j
    _ = _ := by simp; ring

private theorem abs_le_sqrt_sum_sq (u : ι → ℝ) (i : ι) : |u i| ≤ Real.sqrt (∑ j, (u j)^2) := by
  apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)).2
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)

private theorem abs_le_sqrt_sum_sq₂ (A : ι → ι → ℝ) (i j : ι) :
    |A i j| ≤ Real.sqrt (∑ k, ∑ l, (A k l)^2) := by
  apply (Real.le_sqrt (abs_nonneg _)
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _)).2
  rw [sq_abs]
  exact (Finset.single_le_sum (fun l _ => sq_nonneg (A i l)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (A k l))
      (Finset.mem_univ i))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Squared L2 norm of a finite smooth scalar coefficient array. -/
def coefficientEnergy (g : SmoothRiemannianMetric I M)
    (u : ι → C^∞⟮I, M; ℝ⟯) : ℝ := ∑ i, integralSmooth g ((u i)^2)

/-- Sum of squares of the actual first frame derivatives of one-form coefficients. -/
def oneFormDerivativeEnergy (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) : ℝ :=
  ∑ i, ∑ j, integralSmooth g ((directionalDerivative (X i) (u j))^2)

/-- Normalized coefficient curl energy plus coefficient divergence energy. -/
def oneFormPrimeEnergy (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, ∑ j, integralSmooth g
    ((directionalDerivative (X i) (u j) - directionalDerivative (X j) (u i))^2)) +
      integralSmooth g ((∑ i, directionalDerivative (X i) (u i))^2)


private theorem integralSmooth_sq_nonneg (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : 0 ≤ integralSmooth g (f^2) :=
  integral_nonneg fun x => sq_nonneg (f x)

/-- Coefficient energy is nonnegative. -/
theorem coefficientEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (u : ι → C^∞⟮I, M; ℝ⟯) : 0 ≤ coefficientEnergy g u :=
  Finset.sum_nonneg fun i _ => integralSmooth_sq_nonneg g (u i)

/-- First derivative energy is nonnegative. -/
theorem oneFormDerivativeEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) : 0 ≤ oneFormDerivativeEnergy g X u :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integralSmooth_sq_nonneg g (directionalDerivative (X i) (u j))

/-- Prime curl/divergence energy is nonnegative. -/
theorem oneFormPrimeEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) : 0 ≤ oneFormPrimeEnergy g X u :=
  add_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      integralSmooth_sq_nonneg g _)) (integralSmooth_sq_nonneg g _)

/-- The smooth mixed-derivative remainder; its torsion formula is first order. -/
def oneFormRemainder [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ∑ i, ∑ j,
    (u i * (directionalDerivative (X j) (directionalDerivative (X i) (u j)) -
      directionalDerivative (X i) (directionalDerivative (X j) (u j))) +
      u i * directionalDerivative (X i) (u j) * divergence g (X j) -
      u i * directionalDerivative (X j) (u j) * divergence g (X i))

/-- The exact integrated prime energy identity. -/
theorem oneFormPrimeEnergy_eq_derivative_add_remainder [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) :
    oneFormPrimeEnergy g X u = oneFormDerivativeEnergy g X u +
      integralSmooth g (oneFormRemainder g X u) := by
  unfold oneFormPrimeEnergy oneFormDerivativeEnergy oneFormRemainder
  rw [integralSmooth_curl_divergence_energy]
  simp only [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (directionalDerivative (X i) (u j))]
  exact integralSmooth_cross_derivatives g (X i) (X j) (u i) (u j)

private theorem integral_sqrt_sum_sq_mul_le {κ : Type*} [Fintype κ]
    (g : SmoothRiemannianMetric I M)
    (u : ι → C^∞⟮I, M; ℝ⟯) (v : κ → C^∞⟮I, M; ℝ⟯) :
    (∫ x, Real.sqrt (∑ i, (u i x)^2) * Real.sqrt (∑ j, (v j x)^2)
      ∂(riemannianVolumeMeasure I M g)) ≤
      Real.sqrt (∑ i, integralSmooth g ((u i)^2)) *
        Real.sqrt (∑ j, integralSmooth g ((v j)^2)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ : Measure M := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hu : Continuous (fun x => Real.sqrt (∑ i, (u i x)^2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (u i).contMDiff.continuous.pow 2)
  have hv : Continuous (fun x => Real.sqrt (∑ j, (v j x)^2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
      (v j).contMDiff.continuous.pow 2)
  have hmu : MemLp (fun x => Real.sqrt (∑ i, (u i x)^2)) (ENNReal.ofReal 2) μ :=
    hu.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hmv : MemLp (fun x => Real.sqrt (∑ j, (v j x)^2)) (ENNReal.ofReal 2) μ :=
    hv.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (∑ i, (u i x)^2))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (∑ j, (v j x)^2)) hmu hmv
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hcs
  have hiu (i : ι) : Integrable (fun x => (u i x)^2) μ :=
    ((u i).contMDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hiv (j : κ) : Integrable (fun x => (v j x)^2) μ :=
    ((v j).contMDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  rw [integral_finsetSum _ (fun i _ => hiu i),
    integral_finsetSum _ (fun j _ => hiv j)] at hcs
  exact hcs

variable [I.Boundaryless] [DecidableEq ι]

omit [CompactSpace M] in
/-- Parallelness rewrites the smooth remainder using torsion and first derivatives only. -/
theorem oneFormRemainder_eq_torsion
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (u : ι → C^∞⟮I, M; ℝ⟯) (x : M) :
    oneFormRemainder g X u x =
      ∑ i, ∑ j, (u i x * (∑ k,
          g.inner x (D.torsion x (X i x) (X j x)) (X k x) *
            directionalDerivative (X k) (u j) x) +
        u i x * directionalDerivative (X i) (u j) x *
          (∑ k, g.inner x (D.torsion x (X j x) (X k x)) (X k x)) -
        u i x * directionalDerivative (X j) (u j) x *
          (∑ k, g.inner x (D.torsion x (X i x) (X k x)) (X k x))) := by
  have hs (F : ι → C^∞⟮I, M; ℝ⟯) : (∑ i, F i) x = ∑ i, F i x :=
    map_sum (ContMDiffMap.evalRingHom x) F Finset.univ
  unfold oneFormRemainder
  simp only [hs]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change u i x * (directionalDerivative (X j) (directionalDerivative (X i) (u j)) x -
    directionalDerivative (X i) (directionalDerivative (X j) (u j)) x) +
      u i x * directionalDerivative (X i) (u j) x * divergence g (X j) x -
      u i x * directionalDerivative (X j) (u j) x * divergence g (X i) x = _
  rw [← neg_sub (directionalDerivative (X i) (directionalDerivative (X j) (u j)) x)
      (directionalDerivative (X j) (directionalDerivative (X i) (u j)) x),
    directionalDerivative_commutator,
    bracket_action_eq_neg_sum_torsion_of_parallel g D X hframe horth hD,
    neg_neg, divergence_eq_sum_torsion_of_parallel g D X hframe horth hD,
    divergence_eq_sum_torsion_of_parallel g D X hframe horth hD]


omit [CompactSpace M] in
/-- Pointwise torsion bound for the actual frame remainder. -/
theorem abs_oneFormRemainder_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (u : ι → C^∞⟮I, M; ℝ⟯) (x : M)
    (hT : ∀ i j k, |g.inner x (D.torsion x (X i x) (X j x)) (X k x)| ≤ t) :
    |oneFormRemainder g X u x| ≤
      3 * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (∑ i, (u i x)^2) *
        Real.sqrt (∑ i, ∑ j, (directionalDerivative (X i) (u j) x)^2) := by
  rw [oneFormRemainder_eq_torsion g D X hframe horth hD]
  exact abs_frame_remainder_le (fun i => u i x)
    (fun i j => directionalDerivative (X i) (u j) x)
    (fun i j k => g.inner x (D.torsion x (X i x) (X j x)) (X k x))
    ht (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (abs_le_sqrt_sum_sq _)
    (abs_le_sqrt_sum_sq₂ _) hT


/-- Cauchy--Schwarz bounds the integrated remainder by the two actual L2 energies. -/
theorem abs_integralSmooth_oneFormRemainder_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x i j k, |g.inner x (D.torsion x (X i x) (X j x)) (X k x)| ≤ t)
    (u : ι → C^∞⟮I, M; ℝ⟯) :
    |integralSmooth g (oneFormRemainder g X u)| ≤
      3 * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (coefficientEnergy g u) *
        Real.sqrt (oneFormDerivativeEnergy g X u) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ : Measure M := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let C := 3 * (Fintype.card ι : ℝ)^3 * t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let U : M → ℝ := fun x => Real.sqrt (∑ i, (u i x)^2)
  let V : M → ℝ := fun x =>
    Real.sqrt (∑ i, ∑ j, (directionalDerivative (X i) (u j) x)^2)
  have hu : Continuous U := Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (u i).contMDiff.continuous.pow 2)
  have hv : Continuous V := Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (directionalDerivative (X i) (u j)).contMDiff.continuous.pow 2)
  have hir : Integrable (fun x => |oneFormRemainder g X u x|) μ :=
    (oneFormRemainder g X u).contMDiff.continuous.abs.integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hiuv : Integrable (fun x => U x * V x) μ :=
    (hu.mul hv).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hcs := integral_sqrt_sum_sq_mul_le g u
    (fun p : ι × ι => directionalDerivative (X p.1) (u p.2))
  simp only [Fintype.sum_prod_type] at hcs
  calc
    |integralSmooth g (oneFormRemainder g X u)| ≤
        ∫ x, |oneFormRemainder g X u x| ∂μ := by
      simpa only [Real.norm_eq_abs, integralSmooth_apply, μ] using
        (norm_integral_le_integral_norm (μ := μ) (oneFormRemainder g X u))
    _ ≤ ∫ x, C * (U x * V x) ∂μ := by
      apply integral_mono hir (hiuv.const_mul C)
      intro x
      simpa only [C, U, V, mul_assoc] using
        abs_oneFormRemainder_le g D X hframe horth hD ht u x (hT x)
    _ = C * ∫ x, U x * V x ∂μ := integral_const_mul C _
    _ ≤ C * (Real.sqrt (coefficientEnergy g u) *
        Real.sqrt (oneFormDerivativeEnergy g X u)) := mul_le_mul_of_nonneg_left hcs hC
    _ = _ := by ring


/-- First derivative estimate from uniform actual torsion coefficient bounds. -/
theorem sqrt_oneFormDerivativeEnergy_le_of_coeff_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x i j k, |g.inner x (D.torsion x (X i x) (X j x)) (X k x)| ≤ t)
    (u : ι → C^∞⟮I, M; ℝ⟯) :
    Real.sqrt (oneFormDerivativeEnergy g X u) ≤ Real.sqrt (oneFormPrimeEnergy g X u) +
      3 * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (coefficientEnergy g u) := by
  let a := 3 * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (coefficientEnergy g u)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h := abs_integralSmooth_oneFormRemainder_le g D X hframe horth hD ht hT u
  have he := oneFormPrimeEnergy_eq_derivative_add_remainder g X u
  have hn := neg_le_abs (integralSmooth g (oneFormRemainder g X u))
  have hsqD := Real.sq_sqrt (oneFormDerivativeEnergy_nonneg g X u)
  have hsqP := Real.sq_sqrt (oneFormPrimeEnergy_nonneg g X u)
  have hD0 := Real.sqrt_nonneg (oneFormDerivativeEnergy g X u)
  have hP0 := Real.sqrt_nonneg (oneFormPrimeEnergy g X u)
  change |integralSmooth g (oneFormRemainder g X u)| ≤
    a * Real.sqrt (oneFormDerivativeEnergy g X u) at h
  change Real.sqrt (oneFormDerivativeEnergy g X u) ≤
    Real.sqrt (oneFormPrimeEnergy g X u) + a
  by_contra hneg
  have hpos : 0 <
      (Real.sqrt (oneFormDerivativeEnergy g X u) -
        Real.sqrt (oneFormPrimeEnergy g X u) - a) *
      (Real.sqrt (oneFormDerivativeEnergy g X u) +
        Real.sqrt (oneFormPrimeEnergy g X u)) := by
    apply mul_pos <;> linarith
  nlinarith [mul_nonneg ha hP0]


/-- Ordered-slot norm of the actual torsion tensor in the supplied tangent frame. -/
def orderedTorsionNorm (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ k, (g.inner x (D.torsion x (X i x) (X j x)) (X k x))^2)

omit [CompactSpace M] [T2Space M] [I.Boundaryless] [DecidableEq ι] in
/-- Every actual torsion coefficient is bounded by the ordered-slot norm. -/
theorem abs_torsionCoefficient_le_orderedTorsionNorm
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (i j k : ι) :
    |g.inner x (D.torsion x (X i x) (X j x)) (X k x)| ≤ orderedTorsionNorm g D X x := by
  have h := abs_le_sqrt_sum_sq (ι := ι × ι × ι)
    (fun p => g.inner x (D.torsion x (X p.1 x) (X p.2.1 x)) (X p.2.2 x)) (i, j, k)
  simpa only [Fintype.sum_prod_type, orderedTorsionNorm] using h

/-- Direct one-form coefficient Gaffney estimate with no derivative of torsion. -/
theorem sqrt_oneFormDerivativeEnergy_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (u : ι → C^∞⟮I, M; ℝ⟯) :
    Real.sqrt (oneFormDerivativeEnergy g X u) ≤ Real.sqrt (oneFormPrimeEnergy g X u) +
      3 * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (coefficientEnergy g u) :=
  sqrt_oneFormDerivativeEnergy_le_of_coeff_le g D X hframe horth hD ht
    (fun x i j k => (abs_torsionCoefficient_le_orderedTorsionNorm g D X x i j k).trans
      (hT x)) u

/-- The same estimate for any nonnegative constant rescaling of volume. -/
theorem sqrt_oneFormDerivativeEnergy_le_scaled
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) {c : ℝ} (hc : 0 ≤ c)
    (u : ι → C^∞⟮I, M; ℝ⟯) :
    Real.sqrt (c * oneFormDerivativeEnergy g X u) ≤
      Real.sqrt (c * oneFormPrimeEnergy g X u) +
        3 * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (c * coefficientEnergy g u) := by
  have h := mul_le_mul_of_nonneg_left
    (sqrt_oneFormDerivativeEnergy_le g D X hframe horth hD ht hT u)
    (Real.sqrt_nonneg c)
  simpa only [Real.sqrt_mul hc, mul_add, mul_left_comm (Real.sqrt c), mul_assoc] using h

end DifferentialGeometry.Geometry.Hodge.Frame
