import IndexTheory.Geometry.UnitSphereFrameSmoothness
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
open Bundle Manifold DifferentialGeometry Module Set Metric
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.MetricUnitTangent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] {n : ℕ}

/-- The actual coefficients of a vector field in the supplied frame. -/
def frameCoordinates {q : P → M}
    (b : (y : P) → Basis (Fin n) ℝ (TangentSpace I (q y)))
    (W : (y : P) → TangentSpace I (q y)) (y : P) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((b y).equivFun (W y))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace P] in
/-- The coordinate coefficients reconstruct the same vector field. -/
theorem sum_frameCoordinates {q : P → M}
    (b : (y : P) → Basis (Fin n) ℝ (TangentSpace I (q y)))
    (W : (y : P) → TangentSpace I (q y)) (y : P) :
    ∑ i, frameCoordinates b W y i • b y i = W y :=
  (b y).sum_repr (W y)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace P] in
/-- Nonvanishing of the vector is exactly nonvanishing of its frame coordinates. -/
theorem frameCoordinates_ne_zero {q : P → M}
    (b : (y : P) → Basis (Fin n) ℝ (TangentSpace I (q y)))
    (W : (y : P) → TangentSpace I (q y)) {y : P} (hW : W y ≠ 0) :
    frameCoordinates b W y ≠ 0 := by
  intro h
  apply hW
  rw [← sum_frameCoordinates b W y, h]
  simp

omit [FiniteDimensional ℝ E] [TopologicalSpace P] in
private theorem frameCoordinates_eq_inner
    (g : SmoothRiemannianMetric I M) (q : P → M)
    (b : (y : P) → Basis (Fin n) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (W : (y : P) → TangentSpace I (q y)) (y : P) (i : Fin n) :
    frameCoordinates b W y i = g.inner (q y) (b y i) (W y) := by
  calc
    _ = g.inner (q y) (b y i) (∑ j, frameCoordinates b W y j • b y j) := by
      simp only [map_sum, map_smul, hb, smul_eq_mul]
      simp
    _ = _ := by rw [sum_frameCoordinates]

omit [FiniteDimensional ℝ E] in
/-- Smooth orthonormal frames give smooth coordinates for the actual smooth
vector field, with respect to the specified metric. -/
theorem contMDiff_frameCoordinates
    (g : SmoothRiemannianMetric I M) (q : ContMDiffMap IP I P M ∞)
    (b : (y : P) → Basis (Fin n) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff IP I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : P) → TangentSpace I (q y))
    (hW : ContMDiff IP I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M))) :
    ContMDiff IP 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ (frameCoordinates b W) := by
  have hi (i : Fin n) : ContMDiff IP 𝓘(ℝ) ∞ (fun y => frameCoordinates b W y i) := by
    have ht : ContMDiff IP (I.prod 𝓘(ℝ)) ∞ (fun y =>
        TotalSpace.mk' ℝ (E := fun _ : M => ℝ) (q y) (g.inner (q y) (b y i) (W y))) :=
      ContMDiff.clm_bundle_apply₂ (E₁ := TangentSpace I) (E₂ := TangentSpace I)
        (E₃ := fun _ : M => ℝ) (b := q) (ψ := fun y => g.inner (q y))
        (v := fun y => b y i) (w := W) (g.contMDiff.comp q.contMDiff) (hs i) hW
    have hc : ContMDiff IP 𝓘(ℝ) ∞ (fun y => g.inner (q y) (b y i) (W y)) :=
      fun y => (contMDiffAt_totalSpace.mp (ht y)).2
    exact hc.congr (fun y => frameCoordinates_eq_inner g q b hb W y i)
  have hv : ContMDiff IP 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞
      (fun y => ∑ i, frameCoordinates b W y i • EuclideanSpace.single i (1 : ℝ)) :=
    ContMDiff.sum (fun i _ => (hi i).smul contMDiff_const)
  apply hv.congr
  intro y
  ext i
  simp [Pi.single_apply]

/-- Normalizing the actual frame coordinates of a nowhere-zero smooth field
produces a smooth sphere map. -/
def normalizedFrameCoordinates [IsManifold IP ∞ P]
    (g : SmoothRiemannianMetric I M) (q : ContMDiffMap IP I P M ∞)
    (b : (y : P) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff IP I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : P) → TangentSpace I (q y))
    (hW : ContMDiff IP I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ y, W y ≠ 0) :
    ContMDiffMap IP (𝓡 n) P (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) ∞ := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩
  let c := frameCoordinates b W
  have hc := contMDiff_frameCoordinates g q b hb hs W hW
  have hcne (y : P) : c y ≠ 0 := frameCoordinates_ne_zero b W (hne y)
  let f : P → sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := fun y =>
    ⟨‖c y‖⁻¹ • c y, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hcne y))⟩
  have hn : ContMDiff IP 𝓘(ℝ) ∞ (fun y => ‖c y‖) :=
    fun y => (contDiffAt_norm ℝ (hcne y)).contMDiffAt.comp y (hc y)
  exact ⟨f, ((hn.inv₀ (fun y => norm_ne_zero_iff.mpr (hcne y))).smul hc).codRestrict_sphere _⟩

omit [FiniteDimensional ℝ E] in
/-- The normalized coordinate map reconstructs the same vector field with its
coordinate norm as the normalization factor. -/
theorem normalizedFrameCoordinates_reconstruct [IsManifold IP ∞ P]
    (g : SmoothRiemannianMetric I M) (q : ContMDiffMap IP I P M ∞)
    (b : (y : P) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff IP I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : P) → TangentSpace I (q y))
    (hW : ContMDiff IP I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ y, W y ≠ 0) (y : P) :
    ∑ i, (normalizedFrameCoordinates g q b hb hs W hW hne y).val i • b y i =
      ‖frameCoordinates b W y‖⁻¹ • W y := by
  change (∑ i, (‖frameCoordinates b W y‖⁻¹ • frameCoordinates b W y).ofLp i • b y i) = _
  simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, sum_frameCoordinates]

omit [FiniteDimensional ℝ E] [TopologicalSpace P] in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Orthonormal coordinates compute the actual metric norm, rather than an
auxiliary background norm on the tangent model. -/
theorem frameCoordinates_norm_sq
    (g : SmoothRiemannianMetric I M) (q : P → M)
    (b : (y : P) → Basis (Fin n) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (W : (y : P) → TangentSpace I (q y)) (y : P) :
    ‖frameCoordinates b W y‖ ^ 2 = g.inner (q y) (W y) (W y) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := (b y).toOrthonormalBasis (orthonormal_iff_ite.mpr (hb y))
  have h := e.repr.norm_map (W y)
  change ‖frameCoordinates b W y‖ = ‖W y‖ at h
  rw [h]
  exact (real_inner_self_eq_norm_sq (W y)).symm

end DifferentialGeometry.MetricUnitTangent
