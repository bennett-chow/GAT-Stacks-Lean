/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedQuotient
import RicciFlow.VolumeDichotomy.SignedReactionAlgebra

/-! # The signed test and its pointwise error budget in equation (signed-core) -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

/-- The manuscript's displayed signed-core upper bound before radial errors. -/
def signedCorePolynomial (w b c K N A α mixed Y₂ : ℝ) : ℝ :=
  -4*w^2*b + (N+1/2+2*w-b)*(b^2-c^2) - 4*α*w*c +
    A*(2*(b/w)*c^2-(b/w)^2*(b^2-c^2)/2) +
    (-2-4*w+4*b-2*N+2*α+A*(4*b/w+2*(b/w)^2))*K + 4*mixed-(2*A/w)*Y₂

private theorem mul_le_abs_error {s a e : ℝ} (he : |a| ≤ e) : s*a ≤ |s| * e := by
  exact (le_abs_self _).trans ((abs_mul s a).le.trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg s)))

private theorem signed_core_error {w b c K N A α S Qw Qb Qc mixed Y₂ ew eb ec eS : ℝ}
    (hw : w ≠ 0) (hα : 0 ≤ α)
    (hw' : |Qw - ((b ^ 2 - c ^ 2) / 2 - 2 * w * b - 2 * K)| ≤ ew)
    (hb : |Qb - (-b ^ 2 + c ^ 2 + 2 * K)| ≤ eb)
    (hc : Qc ≤ -4 * w * c + 2 * K + ec) (hs : |S - 2 * (w + b)| ≤ eS) :
    Qw-N*Qb-2*(w*Qb+b*Qw-(1-S)*w*b-2*mixed)+
      A*(2*(b/w)*Qb-(b/w)^2*Qw-(2/w)*Y₂)+α*Qc ≤
      signedCorePolynomial w b c K N A α mixed Y₂ +
        |1-2*b-A*(b/w)^2| * ew + |-N-2*w+2*A*(b/w)| * eb + α*ec + |-(2*w*b)| * eS := by
  let w₀ := (b^2-c^2)/2-2*w*b-2*K
  let b₀ := -b^2+c^2+2*K
  let c₀ := -4*w*c+2*K
  have hmain : w₀-N*b₀-2*(w*b₀+b*w₀-(1-2*(w+b))*w*b-2*mixed)+
      A*(2*(b/w)*b₀-(b/w)^2*w₀-(2/w)*Y₂)+α*c₀ =
      signedCorePolynomial w b c K N A α mixed Y₂ :=
    signed_core_reaction w b c K N A α mixed Y₂ hw
  have h₁ := mul_le_abs_error (s := 1-2*b-A*(b/w)^2) hw'
  have h₂ := mul_le_abs_error (s := -N-2*w+2*A*(b/w)) hb
  have h₃ := mul_le_abs_error (s := -(2*w*b)) hs
  have h₄ := mul_le_mul_of_nonneg_left (show Qc-c₀ ≤ ec by dsimp [c₀]; linarith) hα
  change _*(Qw-w₀) ≤ _ at h₁
  change _*(Qb-b₀) ≤ _ at h₂
  linarith only [hmain,h₁,h₂,h₃,h₄]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The curvature correction written using smooth representatives of the
eigenvalue germs and a globally nonzero representative of the top value. -/
def signedCoreTest (w b v : C^∞⟮I, M; ℝ⟯) (hw : ∀ y, w y ≠ 0) (N A α : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  let q : C^∞⟮I, M; ℝ⟯ := ⟨fun y => (b y)^2 / w y, (b.contMDiff.pow 2).div₀ w.contMDiff hw⟩
  w + (-N) • b + (-2:ℝ) • (w*b) + A • q + α • v

private theorem signedCoreTest_operator (g : SmoothRiemannianMetric I M) (f w b v : C^∞⟮I, M; ℝ⟯)
    (hw : ∀ y, w y ≠ 0) (N A α : ℝ) (x : M) :
    let Q := fun u : C^∞⟮I, M; ℝ⟯ => calibrationOperator g f u x
    let r := b x / w x
    let Z := gradFun g b x - r • gradFun g w x
    Q (signedCoreTest w b v hw N A α) =
      Q w-N*Q b-2*(w x*Q b+b x*Q w-(1-metricScalarAt g x)*w x*b x-
        2*g.inner x (gradFun g w x) (gradFun g b x))+
        A*(2*r*Q b-r^2*Q w-(2/w x)*g.inner x Z Z)+α*Q v := by
  intro Q r Z
  let q : C^∞⟮I, M; ℝ⟯ := ⟨fun y => (b y)^2 / w y, (b.contMDiff.pow 2).div₀ w.contMDiff hw⟩
  have hq : Q q = _ := calibrationOperator_square_div g f w b hw x
  have hadd (u v : C^∞⟮I, M; ℝ⟯) : Q (u+v) = Q u+Q v := by
    dsimp only [Q, calibrationOperator]
    rw [weightedLaplacian_add]
    change _*(u x+v x)-_ = _
    ring
  have hsmul (a : ℝ) (u : C^∞⟮I, M; ℝ⟯) : Q (a • u) = a * Q u := by
    dsimp only [Q, calibrationOperator]
    rw [weightedLaplacian_const_smul]
    change _*(a*u x)-_ = _
    ring
  have hmul : Q (w*b) = w x*Q b+b x*Q w-(1-metricScalarAt g x)*w x*b x-
        2*g.inner x (gradFun g w x) (gradFun g b x) := by
    dsimp only [Q, calibrationOperator]
    rw [weightedLaplacian_mul]
    change _*(w x*b x)-_ = _
    ring
  change Q (w + (-N) • b + (-2:ℝ) • (w*b) + A • q + α • v) = _
  simp only [hadd, hsmul, hmul, hq]
  dsimp only [r, Z]
  ring

/-- The actual calibration operator satisfies (signed-core) from the three
signed eigenvalue rows. The scalar trace defect and each row residual have
their explicit coefficient. The gap used in the test may be regularized. -/
theorem signedCoreTest_operator_le (g : SmoothRiemannianMetric I M) (f w b v : C^∞⟮I, M; ℝ⟯)
    (hw : ∀ y, w y ≠ 0) (x : M) {c K N A α ew eb ec eS : ℝ} (hα : 0 ≤ α)
    (hw' : |calibrationOperator g f w x - (((b x) ^ 2 - c ^ 2) / 2 - 2 * w x * b x - 2 * K)| ≤ ew)
    (hb : |calibrationOperator g f b x - (-(b x) ^ 2 + c ^ 2 + 2 * K)| ≤ eb)
    (hc : calibrationOperator g f v x ≤ -4 * w x * c + 2 * K + ec)
    (hs : |metricScalarAt g x - 2 * (w x + b x)| ≤ eS) :
    let r := b x / w x
    let Z := gradFun g b x - r • gradFun g w x
    calibrationOperator g f (signedCoreTest w b v hw N A α) x ≤
      signedCorePolynomial (w x) (b x) c K N A α
        (g.inner x (gradFun g w x) (gradFun g b x)) (g.inner x Z Z) +
        |1-2*b x-A*r^2| * ew + |-N-2*w x+2*A*r| * eb + α*ec + |-(2*w x*b x)| * eS := by
  intro r Z
  exact (signedCoreTest_operator g f w b v hw N A α x).le.trans
    (signed_core_error (hw x) hα hw' hb hc hs)

end RicciFlow.VolumeDichotomy
