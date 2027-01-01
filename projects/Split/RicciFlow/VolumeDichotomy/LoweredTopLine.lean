import RicciFlow.VolumeDichotomy.SimpleTopLine
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Product
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz

/-! # The lowered ambient top-line projection in a horizontal orthonormal frame -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace Mat Mat := chartedSpaceSelf Mat
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

private abbrev Field := ContMDiffSection I E ∞ (TangentSpace I : M → Type _)

private def entryMap (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem smooth_projection_entry (A : M → Mat)
    (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A) (hs : ∀ x, A x ∈ simpleTopProjectionDomain)
    (i j : Fin 3) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => topLineProjection (A x) i j) := by
  intro x
  have h := (interior_subset (hs x)).1.of_le (m := ∞) (by simp)
  exact (entryMap i j).contDiff.contDiffAt.contMDiffAt.comp x (h.contMDiffAt.comp x (hA x))

private def covectorPair (g : SmoothRiemannianMetric I M) (U V : Field (I := I) (M := M)) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  tensor0SFieldProduct ∞ (partialEval0SField (metricTensorField g) U)
    (partialEval0SField (metricTensorField g) V)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem covectorPair_apply (g : SmoothRiemannianMetric I M) (U V : Field (I := I) (M := M))
    (x : M) (X Y : TangentSpace I x) :
    covectorPair g U V x ![X, Y] = g.inner x (U x) X * g.inner x (V x) Y := by
  rw [covectorPair, tensor0SField_product_apply, partialEval0SField_apply, partialEval0SField_apply,
    tensor0S_curry_apply_cons, tensor0S_curry_apply_cons,
    metricTensorField_apply, metricTensorField_apply]
  rfl

/-- Lower a smooth horizontal coefficient matrix with the actual metric. -/
def lowerHorizontalCoefficients (g : SmoothRiemannianMetric I M)
    (e : Fin 3 → Field (I := I) (M := M)) (C : M → Fin 3 → Fin 3 → ℝ)
    (hC : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => C x i j)) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  ∑ i, ∑ j, tensor0SFieldSmulByFun ∞ (fun x => C x i j) (hC i j) (covectorPair g (e i) (e j))

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem lowerHorizontalCoefficients_apply (g : SmoothRiemannianMetric I M)
    (e : Fin 3 → Field (I := I) (M := M)) (C : M → Fin 3 → Fin 3 → ℝ)
    (hC : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => C x i j))
    (x : M) (X Y : TangentSpace I x) :
    lowerHorizontalCoefficients g e C hC x ![X,Y] =
      ∑ i, ∑ j, C x i j * (g.inner x (e i x) X * g.inner x (e j x) Y) := by
  simp [lowerHorizontalCoefficients, Fin.sum_univ_three, covectorPair_apply]

/-- On a local patch the base may itself be an open manifold. The spectral
matrix is taken in a smooth horizontal orthonormal frame. Lower each frame
vector with the actual metric and form the corresponding covariant tensor. -/
def loweredTopLine (g : SmoothRiemannianMetric I M) (e : Fin 3 → Field (I := I) (M := M))
    (A : M → Mat) (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A)
    (hs : ∀ x, A x ∈ simpleTopProjectionDomain) : Tensor0SField (I := I) (M := M) ∞ 2 :=
  lowerHorizontalCoefficients g e (fun x => topLineProjection (A x))
    (smooth_projection_entry A hA hs)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem loweredTopLine_apply (g : SmoothRiemannianMetric I M) (e : Fin 3 → Field (I := I) (M := M))
    (A : M → Mat) (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A)
    (hs : ∀ x, A x ∈ simpleTopProjectionDomain)
    (x : M) (X Y : TangentSpace I x) :
    loweredTopLine g e A hA hs x ![X,Y] =
      ∑ i, ∑ j, topLineProjection (A x) i j * (g.inner x (e i x) X * g.inner x (e j x) Y) := by
  exact lowerHorizontalCoefficients_apply _ _ _ _ _ _ _

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
/-- The horizontal block is exactly the selected spectral projection. -/
theorem loweredTopLine_horizontal (g : SmoothRiemannianMetric I M)
    (e : Fin 3 → Field (I := I) (M := M))
    (A : M → Mat) (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A)
    (hs : ∀ x, A x ∈ simpleTopProjectionDomain)
    (x : M) (ho : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) (k l : Fin 3) :
    loweredTopLine g e A hA hs x ![e k x,e l x] = topLineProjection (A x) k l := by
  simp [loweredTopLine_apply, ho, mul_ite]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
/-- Extending the horizontal projection annihilates the normal in either slot. -/
theorem loweredTopLine_normal (g : SmoothRiemannianMetric I M) (e : Fin 3 → Field (I := I) (M := M))
    (A : M → Mat) (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A)
    (hs : ∀ x, A x ∈ simpleTopProjectionDomain)
    (x : M) (v Y : TangentSpace I x) (ho : ∀ i, g.inner x (e i x) v = 0) :
    loweredTopLine g e A hA hs x ![v,Y] = 0 ∧ loweredTopLine g e A hA hs x ![Y,v] = 0 := by
  simp [loweredTopLine_apply, ho]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
/-- The lifted top-line tensor is intrinsically contractive on every pair
of tangent vectors in an orthonormal horizontal frame. -/
theorem loweredTopLine_contraction (g : SmoothRiemannianMetric I M)
    (e : Fin 3 → Field (I := I) (M := M))
    (A : M → Mat) (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A)
    (hs : ∀ x, A x ∈ simpleTopProjectionDomain)
    (x : M) (ho : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (X Y : TangentSpace I x) :
    |loweredTopLine g e A hA hs x ![X,Y]| ≤
      Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) := by
  obtain ⟨l, v, hv⟩ := (interior_subset (hs x)).2
  let V : TangentSpace I x := ∑ i, v i • e i x
  have hV (Z : TangentSpace I x) : g.inner x V Z = ∑ i, v i * g.inner x (e i x) Z := by
    simp [V, Fin.sum_univ_three, map_add, map_smul]
  have hn : g.inner x V V = ∑ i, v i ^ 2 := by
    rw [hV]
    simp [V, Fin.sum_univ_three, map_add, map_smul, ho, sq]
  have hpos : 0 < ∑ i, v i^2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv.nonzero
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩
  have hval : loweredTopLine g e A hA hs x ![X,Y] =
      (g.inner x V X * g.inner x V Y) / g.inner x V V := by
    rw [loweredTopLine_apply, hv.projection_eq, hn, hV X, hV Y]
    simp only [lineProjectionMatrix, Matrix.of_apply, Fin.sum_univ_three]
    ring
  rw [hval, abs_div, abs_of_pos (hn.trans_gt hpos), abs_mul]
  apply (div_le_iff₀ (hn.trans_gt hpos)).mpr
  have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
  calc
    _ ≤ (Real.sqrt (g.inner x V V) * Real.sqrt (g.inner x X X)) *
        (Real.sqrt (g.inner x V V) * Real.sqrt (g.inner x Y Y)) :=
      mul_le_mul (hcs V X) (hcs V Y) (abs_nonneg _) (by positivity)
    _ = _ := by
      calc
        _ = (Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) *
            (Real.sqrt (g.inner x V V))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hn.trans_gt hpos).le]

end RicciFlow.VolumeDichotomy
