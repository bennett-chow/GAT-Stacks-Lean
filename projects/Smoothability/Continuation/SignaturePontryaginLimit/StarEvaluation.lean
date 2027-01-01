import Continuation.SignaturePontryaginLimit.ExteriorBasis
import Continuation.SignaturePontryaginLimit.Polynomial

/-! Orthogonal-coordinate evaluation of the genuine fiber Hodge star. -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory
open CurvatureCoordinates4 Analysis
section Fibre
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- The metric star endomorphism preserves the exterior inner product in each
fibre, for arbitrary alternating covectors and not only values of smooth forms. -/
theorem metricExteriorInnerAt_hodgeStarTwoFormEndomorphism
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (a b : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (metricHodgeStarTwoFormEndomorphism g o x a)
      (metricHodgeStarTwoFormEndomorphism g o x b) = metricExteriorInnerAt g x a b := by
  obtain ⟨α, hα⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ) (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x a
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ) (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x b
  rw [← hα, ← hβ, metricHodgeStarTwoFormEndomorphism_apply_section,
    metricHodgeStarTwoFormEndomorphism_apply_section, metricExteriorInnerAt_hodgeStarTwoForm]

omit [T2Space M] in
/-- In an orthonormal tangent basis, the value of a two-covector on a pair of
distinct basis vectors is bounded by its exterior norm. -/
theorem sq_apply_orthonormal_pair_le_metricExteriorInnerAt
    (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {l r : ι} (hlr : l ≠ r) :
    (α ![b l, b r]) ^ 2 ≤ metricExteriorInnerAt g x α α := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h := factorial_mul_metricExteriorInnerAt g x b hb α α
  have hne : (![l, r] : Fin 2 → ι) ≠ ![r, l] := fun h => hlr (congrFun h 0)
  have e1 : α (fun i => b ((![l, r] : Fin 2 → ι) i)) = α ![b l, b r] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have e2 : α (fun i => b ((![r, l] : Fin 2 → ι) i)) = α ![b r, b l] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hskew : α ![b r, b l] = -α ![b l, b r] := by
    have hs := α.map_swap (v := ![b l, b r]) (i := (0 : Fin 2)) (j := 1) (by decide)
    have hv : (![b l, b r] ∘ Equiv.swap 0 1) = ![b r, b l] := by
      funext a
      fin_cases a <;> rfl
    rw [hv] at hs
    exact hs
  have hsum := Finset.add_le_sum (s := Finset.univ)
    (f := fun j : Fin 2 → ι => α (fun i => b (j i)) * α (fun i => b (j i)))
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ ![l, r]) (Finset.mem_univ ![r, l]) hne
  rw [← h] at hsum
  have hsum' : α ![b l, b r] * α ![b l, b r] + α ![b r, b l] * α ![b r, b l] ≤
      (Nat.factorial 2 : ℝ) * metricExteriorInnerAt g x α α := by
    rw [← e1, ← e2]
    exact hsum
  rw [hskew, show (Nat.factorial 2 : ℝ) = 2 by norm_num] at hsum'
  nlinarith [hsum']

/-- If a two-covector is small for the tensor fibre metric, then its metric
star takes small values on pairs of distinct orthonormal basis vectors. -/
theorem abs_metricHodgeStarTwoFormEndomorphism_apply_orthonormal_pair_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (R : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {l r : ι} (hlr : l ≠ r) {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : (twoFormMetricData g x).inner R R ≤ δ ^ 2) :
    |metricHodgeStarTwoFormEndomorphism g o x R ![b l, b r]| ≤ δ := by
  refine abs_le_of_sq_le_sq ?_ hδ
  have h1 := (sq_apply_orthonormal_pair_le_metricExteriorInnerAt g x b hb
    (metricHodgeStarTwoFormEndomorphism g o x R) hlr).trans_eq
    (metricExteriorInnerAt_hodgeStarTwoFormEndomorphism g o x R R)
  have h2 := ordered_twoForm_inner_exterior g x R R
  have h3 := metricExteriorInnerAt_self_nonneg g x R
  linarith

private def starEvalLinear (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun α => metricHodgeStarTwoFormEndomorphism g o x α v
    map_add' := by intro α β; simp only [_root_.map_add, ContinuousAlternatingMap.add_apply]
    map_smul' := by
      intro r α; simp only [_root_.map_smul, ContinuousAlternatingMap.smul_apply]; rfl }

/-- If a fibre element differs from a scaled finite sum `c • ∑ t ^ j • w j` by a
small amount for the tensor fibre metric, then the star-evaluations on a pair of
distinct orthonormal basis vectors differ by at most the same amount. -/
theorem abs_metricHodgeStarTwoFormEndomorphism_apply_sub_scaled_sum_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (k : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (w : ℕ → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (s : Finset ℕ) (c t : ℝ) {l r : ι} (hlr : l ≠ r) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : (twoFormMetricData g x).inner (k - c • ∑ j ∈ s, t ^ j • w j)
      (k - c • ∑ j ∈ s, t ^ j • w j) ≤ δ ^ 2) :
    |metricHodgeStarTwoFormEndomorphism g o x k ![b l, b r] -
      c * ∑ j ∈ s, t ^ j * metricHodgeStarTwoFormEndomorphism g o x (w j) ![b l, b r]| ≤ δ :=
  abs_functional_remainder_le (starEvalLinear g o x ![b l, b r]) k w s c t
    (abs_metricHodgeStarTwoFormEndomorphism_apply_orthonormal_pair_le g o x b hb _ hlr hδ h)

end Fibre

end IndexTheory
