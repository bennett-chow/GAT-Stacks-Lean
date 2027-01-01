import RicciFlow.VolumeDichotomy.SignedRadialDerivativeMovingNormal
import RicciFlow.VolumeDichotomy.SignedRadialBianchi
import RicciFlow.VolumeDichotomy.SignedDivergence

/-! # First-order horizontal Einstein comparison

Source: `VolumeDichotomy02.tex`, §4, preceding `eq:signed-projection`.
The differentiated Ricci trace is the genuine Levi-Civita tensor derivative.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] in
/-- Contracting the actual first curvature derivative gives the actual first
Ricci derivative, in any orthonormal four-basis. -/
theorem ricci_derivative_eq_orthonormal_rm_trace
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (D U V : TangentSpace I x) :
    iterCov g 2 (metricRicci g) 1 x ![D,U,V] =
      ∑ i : Fin 4, iterCov g 4 (metricRm04 g) 1 x ![D,b i,U,V,b i] := by
  have hinv : MetricInverseInBasis g x b (identityInvMetric (Idx := Fin 4)) :=
    metricInverseInBasis_identity_of_orthonormal g b hON
  have h := levi_civita_covariant_ricci_eq_riemann_trace g b _ hinv D U V
  have hv3 (A B C : TangentSpace I x) : vec3 A B C = ![A,B,C] := by
    funext k; fin_cases k <;> rfl
  have hv5 (A B C W Z : TangentSpace I x) : vec5 A B C W Z = ![A,B,C,W,Z] := by
    funext k; fin_cases k <;> rfl
  simp only [hv3,hv5] at h
  change iterCov g 2 (metricRicci g) 1 x ![D,U,V] =
    ∑ i : Fin 4, ∑ j : Fin 4, identityInvMetric i j *
      iterCov g 4 (metricRm04 g) 1 x ![D,b i,U,V,b j] at h
  simpa [identityInvMetric,diagonalInvMetric] using h

omit [I.Boundaryless] in
/-- The mixed radial Ricci derivative is a trace of four radial Rm derivatives. -/
theorem mixed_radial_ricci_derivative_abs_le_of_radial_rm
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (D n V : TangentSpace I x) (hV : g.inner x V V = 1) {B : ℝ}
    (hbound : ∀ X Y Z : TangentSpace I x,
      g.inner x X X = 1 → g.inner x Y Y = 1 → g.inner x Z Z = 1 →
      |iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,n]| ≤ B) :
    |iterCov g 2 (metricRicci g) 1 x ![D,n,V]| ≤ 4*B := by
  rw [ricci_derivative_eq_orthonormal_rm_trace g x b hON]
  have hsym : NablaRmSymmAt (iterCov g 4 (metricRm04 g) 1 x) :=
    levi_civita_covariant_riemann_symmetries g
  have hv5 (A B C W Z : TangentSpace I x) : vec5 A B C W Z = ![A,B,C,W,Z] := by
    funext k; fin_cases k <;> rfl
  calc
    _ ≤ ∑ i : Fin 4, |iterCov g 4 (metricRm04 g) 1 x ![D,b i,n,V,b i]| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, B := by
      apply Finset.sum_le_sum
      intro i _
      have hh := hsym.2.2 D (b i) n V (b i)
      simp only [hv5] at hh
      rw [hh]
      exact hbound V (b i) (b i) hV (by simpa using hON i i) (by simpa using hON i i)
    _ = _ := by simp

omit [I.Boundaryless] in
/-- Radial ∇Ric is controlled by four radial ∇Rm components. -/
theorem radial_ricci_derivative_abs_le_of_radial_rm
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (D n : TangentSpace I x) (hn : g.inner x n n = 1) {B : ℝ}
    (hbound : ∀ X Y Z : TangentSpace I x,
      g.inner x X X = 1 → g.inner x Y Y = 1 → g.inner x Z Z = 1 →
      |iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,n]| ≤ B) :
    |iterCov g 2 (metricRicci g) 1 x ![D,n,n]| ≤ 4*B := by
  exact mixed_radial_ricci_derivative_abs_le_of_radial_rm g x b hON D n n hn hbound

/-- The actual Hodge matrix differs from the negative Einstein tensor by
exactly two radial contractions; this is an equality, before estimates. -/
theorem horizontal_hodge_sub_negative_einstein_eq
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : Fin 3) :
    pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ) i j -
      negativeEinsteinTensor g x ![b i.succ,b j.succ] =
      -ricciTensor g x (b 0) (b 0) * g.inner x (b i.succ) (b j.succ) +
        metricRm04 g x ![b 0,b i.succ,b j.succ,b 0] := by
  rw [pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hON,
    negativeEinsteinTensor_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,metricRicci_apply,
    hON,Fin.succ_inj]
  have hRic : metricRicciAt g x ![b i.succ,b j.succ] =
      ricciTensor g x (b i.succ) (b j.succ) := by
    have hv : vec2 (b i.succ) (b j.succ) = ![b i.succ,b j.succ] := by
      ext k; fin_cases k <;> rfl
    simpa only [hv] using metricRicciAt_apply_eq_ricciTensor g x (b i.succ) (b j.succ)
  rw [hRic]
  ring

end RicciFlow.VolumeDichotomy
