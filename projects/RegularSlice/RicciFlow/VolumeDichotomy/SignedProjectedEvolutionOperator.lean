import RicciFlow.VolumeDichotomy.SignedProjectedEvolution
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian

/-! # The actual induced drift Laplacian in local test fields

`inducedTensorDriftLaplacian` differentiates the induced tensor connection
once more, including both the ambient derivative-direction correction and the
connection correction in every tensor slot. In particular it is not a scalar
Laplacian of moving matrix entries.

The exact synchronous Leibniz identity is proved downstream in
`SignedSynchronousDriftTrace` by twice applying the tensor-slot product rule.
The projection and connection conventions agree with Chow et al., GSM206,
`tex/Chapter-5-Hypersurfaces.tex`, equations `Tang Proj` and
`Induced Cov Deriv Embedded Hyp`, and its following tensor-connection recipe.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The induced tensor derivative on horizontal arguments, with all ambient
normal-slot corrections retained. -/
def inducedTensorJet {s : ℕ} (g : SmoothRiemannianMetric I M)
    (ν : ∀ x : M, TangentSpace I x) (A : Tensor0SField (I := I) (M := M) ∞ s)
    (x : M) (V : TangentSpace I x) (U : Fin s → TangentSpace I x) : ℝ :=
  totalNabla0SFun s (metricCov g) A x (Fin.cons V U) -
    ∑ i, g.inner x (U i) (metricCov g ν x V) *
      A x (Function.update U i (ν x))

/-- Ambient traced second derivative of the normal minus its weight derivative,
written using the same local orthonormal test frame as the tensor operator. -/
def normalDriftInFrame (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν : ∀ x : M, TangentSpace I x)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M) : TangentSpace I x :=
  (∑ a, (metricCov g (fun y => metricCov g ν y (e a y)) x (e a x) -
    metricCov g ν x (metricCov g (fun y => e a y) x (e a x)))) -
      metricCov g ν x (gradFun g f x)

/-- The trace of the induced second tensor derivative minus induced drift.
The leading derivative slot is corrected using the ambient Levi-Civita
connection; the tensor slots use the projected connection. -/
def inducedTensorDriftLaplacian {s : ℕ} (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (ν : ∀ x : M, TangentSpace I x)
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M) : ℝ :=
  (∑ a, (mvfderiv I (fun y => inducedTensorJet g ν A y (e a y) (fun i => U i y))
      x (e a x) -
    inducedTensorJet g ν A x (metricCov g (fun y => e a y) x (e a x)) (fun i => U i x) -
    ∑ i, inducedTensorJet g ν A x (e a x) (Function.update (fun j => U j x) i
      (normalComplementCov g ν (fun y => U i y) x (e a x))))) -
    inducedTensorJet g ν A x (gradFun g f x) (fun i => U i x)

/-- Exact normal-variation error in the induced tensor drift Laplacian. The
ordered unequal pairs encode both cross terms from the second product rule. -/
def inducedTensorDriftError {s : ℕ} (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (ν : ∀ x : M, TangentSpace I x)
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (x : M) (U : Fin s → TangentSpace I x) : ℝ :=
  -(∑ i, g.inner x (U i) (normalDriftInFrame g f ν e x) *
      A x (Function.update U i (ν x))) -
    2 * (∑ a, ∑ i, g.inner x (U i) (metricCov g ν x (e a x)) *
      totalNabla0SFun s (metricCov g) A x
        (Fin.cons (e a x) (Function.update U i (ν x)))) -
    (∑ a, ∑ i, g.inner x (U i) (metricCov g ν x (e a x)) *
      A x (Function.update U i (metricCov g ν x (e a x)))) +
    ∑ a, ∑ i, ∑ j ∈ Finset.univ.erase i,
      g.inner x (U i) (metricCov g ν x (e a x)) *
      g.inner x (U j) (metricCov g ν x (e a x)) *
      A x (Function.update (Function.update U i (ν x)) j (ν x))

omit [T2Space M] in
/-- A four-slot tensor has four drift terms, thirty-two first-jet terms,
and sixty-four quadratic normal-variation terms. All hypotheses concern
actual geometric tensor evaluations, not the asserted operator error. -/
theorem inducedTensorDriftError_abs_le
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν : ∀ x : M, TangentSpace I x)
    (A : Tensor0SField (I := I) (M := M) ∞ 4)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (x : M) (U : Fin 4 → TangentSpace I x)
    {L D R J K : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hDrift : ∀ i, |g.inner x (U i) (normalDriftInFrame g f ν e x)| ≤ L)
    (hNormal : ∀ a i, |g.inner x (U i) (metricCov g ν x (e a x))| ≤ D)
    (hRadial : ∀ i, |A x (Function.update U i (ν x))| ≤ R)
    (hJet : ∀ a i, |totalNabla0SFun 4 (metricCov g) A x
      (Fin.cons (e a x) (Function.update U i (ν x)))| ≤ J)
    (hShape : ∀ a i, |A x (Function.update U i (metricCov g ν x (e a x)))| ≤ D*K)
    (hDouble : ∀ i j, i ≠ j →
      |A x (Function.update (Function.update U i (ν x)) j (ν x))| ≤ K) :
    |inducedTensorDriftError g f ν A e x U| ≤ 4*L*R + 32*D*J + 64*D^2*K := by
  classical
  have h₁ : |∑ i, g.inner x (U i) (normalDriftInFrame g f ν e x) *
      A x (Function.update U i (ν x))| ≤ 4*(L*R) := by
    calc
      _ ≤ ∑ i : Fin 4, |g.inner x (U i) (normalDriftInFrame g f ν e x) *
          A x (Function.update U i (ν x))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, L*R := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hDrift i) (hRadial i) (abs_nonneg _) hL
      _ = _ := by simp
  have boundSum (T : Fin 4 → Fin 4 → ℝ) {B : ℝ}
      (h : ∀ a i, |T a i| ≤ B) : |∑ a, ∑ i, T a i| ≤ 16*B := by
    calc
      _ ≤ ∑ a : Fin 4, ∑ i : Fin 4, |T a i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a : Fin 4, ∑ _i : Fin 4, B := by
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => h a i
      _ = _ := by simp; ring
  have h₂ := boundSum (fun a i => g.inner x (U i) (metricCov g ν x (e a x)) *
      totalNabla0SFun 4 (metricCov g) A x
        (Fin.cons (e a x) (Function.update U i (ν x))))
    (fun a i => by rw [abs_mul]; exact mul_le_mul (hNormal a i) (hJet a i) (abs_nonneg _) hD)
  have h₃ := boundSum (fun a i => g.inner x (U i) (metricCov g ν x (e a x)) *
      A x (Function.update U i (metricCov g ν x (e a x))))
    (fun a i => by rw [abs_mul]; exact mul_le_mul (hNormal a i) (hShape a i) (abs_nonneg _) hD)
  have h₄ : |∑ a, ∑ i, ∑ j ∈ Finset.univ.erase i,
      g.inner x (U i) (metricCov g ν x (e a x)) *
      g.inner x (U j) (metricCov g ν x (e a x)) *
      A x (Function.update (Function.update U i (ν x)) j (ν x))| ≤ 48*(D*D*K) := by
    calc
      _ ≤ ∑ a : Fin 4, ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
          |g.inner x (U i) (metricCov g ν x (e a x)) *
          g.inner x (U j) (metricCov g ν x (e a x)) *
          A x (Function.update (Function.update U i (ν x)) j (ν x))| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro a _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 4, ∑ i : Fin 4, ∑ _j ∈ Finset.univ.erase i, D*D*K := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (hNormal a i) (hNormal a j) (abs_nonneg _) hD)
          (hDouble i j (Ne.symm (Finset.mem_erase.mp hj).1)) (abs_nonneg _) (mul_nonneg hD hD)
      _ = _ := by simp; ring
  unfold inducedTensorDriftError
  have hb := abs_add_le
    (-(∑ i, g.inner x (U i) (normalDriftInFrame g f ν e x) * A x (Function.update U i (ν x))) -
      2 * (∑ a, ∑ i, g.inner x (U i) (metricCov g ν x (e a x)) *
        totalNabla0SFun 4 (metricCov g) A x (Fin.cons (e a x) (Function.update U i (ν x)))) -
      (∑ a, ∑ i, g.inner x (U i) (metricCov g ν x (e a x)) *
        A x (Function.update U i (metricCov g ν x (e a x)))))
    (∑ a, ∑ i, ∑ j ∈ Finset.univ.erase i,
      g.inner x (U i) (metricCov g ν x (e a x)) *
      g.inner x (U j) (metricCov g ν x (e a x)) *
      A x (Function.update (Function.update U i (ν x)) j (ν x)))
  have hs := abs_sub
    (-(∑ i, g.inner x (U i) (normalDriftInFrame g f ν e x) * A x (Function.update U i (ν x))) -
      2 * (∑ a, ∑ i, g.inner x (U i) (metricCov g ν x (e a x)) *
        totalNabla0SFun 4 (metricCov g) A x (Fin.cons (e a x) (Function.update U i (ν x)))))
    (∑ a, ∑ i, g.inner x (U i) (metricCov g ν x (e a x)) *
        A x (Function.update U i (metricCov g ν x (e a x))))
  have ht := abs_sub
    (-(∑ i, g.inner x (U i) (normalDriftInFrame g f ν e x) * A x (Function.update U i (ν x))))
    (2 * (∑ a, ∑ i, g.inner x (U i) (metricCov g ν x (e a x)) *
        totalNabla0SFun 4 (metricCov g) A x (Fin.cons (e a x) (Function.update U i (ν x)))))
  simp only [abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  nlinarith

end RicciFlow.VolumeDichotomy
