import RicciFlow.VolumeDichotomy.SignedMovingThreePlane
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Differentiating a local top eigenline of the actual horizontal curvature

The matrix convention is the sectional-curvature Hodge convention of
`SignedMovingThreePlane`. Compare Chow et al., GSM235, `tex/GRS-Chap-5.tex`,
equation `eq:Rm equals Rg - 2Ric`; that book's curvature-operator normalization
must be distinguished from the sectional matrix used here.

Local differentiable eigenpairs are inputs. No eigenpair derivative identity is
assumed. These results do not construct a local eigenpair or a parallel gauge.
-/
noncomputable section
open Filter Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped BigOperators Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Differentiation of the local eigen-equation, including all moving-vector terms. -/
theorem eigen_equation_hasDerivAt
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → Fin 3 → ℝ}
    {valueFn : ℝ → ℝ} {D : Matrix (Fin 3) (Fin 3) ℝ} {w : Fin 3 → ℝ}
    {l t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (w j) t)
    (hvalue : HasDerivAt valueFn l t)
    (he : ∀ᶠ s in nhds t, ∀ i, ∑ j, A s i j * v s j = valueFn s * v s i) :
    ∀ i, ∑ j, (D i j * v t j + A t i j * w j) =
      l * v t i + valueFn t * w i := by
  intro i
  have hleft := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hA i j).mul (hv j))
  exact (hleft.congr_of_eventuallyEq (he.mono fun s hs => (hs i).symm)).unique
    (hvalue.mul (hv i))

/-- Off-diagonal derivative of a simple eigenline at a principal frame. -/
theorem eigenline_rotation_gap
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → Fin 3 → ℝ}
    {valueFn : ℝ → ℝ} {D : Matrix (Fin 3) (Fin 3) ℝ} {w μ : Fin 3 → ℝ}
    {l t : ℝ} (k : Fin 3)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (w j) t)
    (hvalue : HasDerivAt valueFn l t)
    (he : ∀ᶠ s in nhds t, ∀ i, ∑ j, A s i j * v s j = valueFn s * v s i)
    (hdiag : A t = Matrix.diagonal μ)
    (hv0 : v t = fun j => if j = k then 1 else 0)
    (hvalue0 : valueFn t = μ k) :
    ∀ j, j ≠ k → (μ k - μ j) * w j = D j k := by
  intro j hj
  have h := eigen_equation_hasDerivAt hA hv hvalue he j
  simp [hdiag,hv0,hvalue0,hj,Finset.sum_add_distrib,Matrix.diagonal_apply] at h
  linarith

/-- The first eigenvalue derivative is the principal diagonal curvature derivative.
No derivative of the eigen-equation is an input. -/
theorem eigenvalue_derivative_at_principal_frame
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → Fin 3 → ℝ}
    {valueFn : ℝ → ℝ} {D : Matrix (Fin 3) (Fin 3) ℝ} {w μ : Fin 3 → ℝ}
    {l t : ℝ} (k : Fin 3)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (w j) t)
    (hvalue : HasDerivAt valueFn l t)
    (he : ∀ᶠ s in nhds t, ∀ i, ∑ j, A s i j * v s j = valueFn s * v s i)
    (hdiag : A t = Matrix.diagonal μ)
    (hv0 : v t = fun j => if j = k then 1 else 0)
    (hvalue0 : valueFn t = μ k) : l = D k k := by
  have h := eigen_equation_hasDerivAt hA hv hvalue he k
  simp [hdiag,hv0,hvalue0,Finset.sum_add_distrib,Matrix.diagonal_apply] at h
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- The supplied gauge has zero genuine induced horizontal connection at
its center in every ambient direction. This is derived from `G.synchronous`,
not imposed as a formula for an eigenvector derivative. -/
theorem potentialSynchronousFrame_induced_cov_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (b : Fin 3 → TangentSpace I x)
    (G : PotentialSynchronousFrameAt g f x b)
    (V : TangentSpace I x) (i : Fin 3) :
    normalComplementCov g (fun y => G.normal y) (fun y => G.horizontal i y) x V = 0 := by
  have hn := (G.orthonormal_on x G.center_mem).1
  simp [normalComplementCov, normalComplementProjection, G.synchronous V i, hn]

/-- Weighted rotation of a local top eigenline of the actual horizontal Hodge
curvature along a curve in the genuine potential-synchronous frame `G`
constructed by the moving-three-plane theorem. `w` is the derivative of
eigenvector coefficients in this frame. The strict gap
is required only at the base point. -/
theorem horizontal_top_eigenline_weighted_rotation
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (c : ℝ → M)
    (t : ℝ) (_hc : ContinuousAt c t) (b : Fin 3 → TangentSpace I (c t))
    (G : PotentialSynchronousFrameAt g f (c t) b)
    (v : ℝ → Fin 3 → ℝ) (valueFn : ℝ → ℝ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) (w μ : Fin 3 → ℝ) (l : ℝ) (k : Fin 3)
    (hA : ∀ i j, HasDerivAt
      (fun s => pointwiseHorizontalHodgeMatrix g (c s)
        (fun i => G.horizontal i (c s)) i j) (D i j) t)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (w j) t)
    (hvalue : HasDerivAt valueFn l t)
    (he : ∀ᶠ s in nhds t, ∀ i,
      ∑ j, pointwiseHorizontalHodgeMatrix g (c s)
        (fun i => G.horizontal i (c s)) i j * v s j = valueFn s * v s i)
    (hdiag : pointwiseHorizontalHodgeMatrix g (c t) b = Matrix.diagonal μ)
    (hv0 : v t = fun j => if j = k then 1 else 0)
    (hvalue0 : valueFn t = μ k) (hgap : ∀ j, j ≠ k → μ j < μ k) :
    (∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (w j)^2) =
      ∑ j ∈ Finset.univ.erase k, (D j k)^2 / (μ k - μ j) ∧
    0 ≤ ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (w j)^2 := by
  classical
  have hd : pointwiseHorizontalHodgeMatrix g (c t)
      (fun i => G.horizontal i (c t)) = Matrix.diagonal μ := by
    simpa only [G.horizontal_center] using hdiag
  have hr := eigenline_rotation_gap k hA hv hvalue he hd hv0 hvalue0
  constructor
  · apply Finset.sum_congr rfl
    intro j hj
    have hjk := (Finset.mem_erase.mp hj).1
    have hg : μ k - μ j ≠ 0 := ne_of_gt (sub_pos.mpr (hgap j hjk))
    rw [← hr j hjk]
    field_simp [hg]
  · apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (sub_nonneg.mpr (hgap j (Finset.mem_erase.mp hj).1).le)
      (sq_nonneg _)

end RicciFlow.VolumeDichotomy
