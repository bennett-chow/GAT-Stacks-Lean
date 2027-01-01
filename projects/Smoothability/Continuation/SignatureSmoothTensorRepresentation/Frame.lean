import Continuation.SignatureComponentTests.Fields
import Continuation.SignatureScalarProduct.Frame

/-! Local reconstruction of an ordered tensor from fixed globally smooth metric test fields. -/
noncomputable section
open Bundle Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

omit [T2Space M] in
private theorem exists_basis_of_metric_frame (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hv : ∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x), ∀ i, b i = v i := by
  classical
  have hi : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro t c hsum i hi
    have h := congrArg (fun z => g.inner x (v i) z) hsum
    change g.inner x (v i) (∑ j ∈ t, c j • v j) = g.inner x (v i) 0 at h
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul, hv, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, ite_eq_left hi] using h
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v hi hc, fun i => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']⟩

/-- Around each original point a fixed finite family of global smooth fields is an
orthonormal basis for the ordered tensor metric in every fiber and recovers every tensor. -/
theorem exists_local_metric_tensor_frame (g : SmoothRiemannianMetric I M) (k : ℕ) (a : M) :
    ∃ W : Opens M, a ∈ W ∧
      ∃ C : (Fin k → Fin (Module.finrank ℝ E)) → Tensor0SField ∞ k (I := I) (M := M),
        (∀ x ∈ W, ∀ A : Tensor0SSpace k I x,
          (∑ σ, inner0S g x k A (C σ x) • C σ x) = A) ∧
        ∀ x ∈ W, ∀ σ τ, inner0S g x k (C σ x) (C τ x) = if σ = τ then 1 else 0 := by
  classical
  let W : Opens M := ⟨smoothOrthoOpen (I := I) a, smoothOrthoOpen_open (I := I) a⟩
  let X := smoothOrthoFrame (I := I) g a
  have hX (i : Fin (Module.finrank ℝ E)) : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x (X i x)) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_smooth g a i
  let C := fun σ : Fin k → Fin (Module.finrank ℝ E) =>
    metricEvaluationTestField g (fun j => X (σ j)) (fun j => hX (σ j))
  have hv (x : M) (hx : x ∈ W) (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (X i x) (X j x) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal g a (interior_subset hx) i j
  have eval (x : M) (A : Tensor0SSpace k I x) (σ) :
      inner0S g x k A (C σ x) = A (fun j => X (σ j) x) :=
    inner0S_metricEvaluationTest g A _
  refine ⟨W, mem_smoothOrthoOpen (I := I) a, C, ?_, ?_⟩
  · intro x hx A
    obtain ⟨b, hb⟩ := exists_basis_of_metric_frame g x (fun i => X i x) (hv x hx)
    have hc (w : TangentSpace I x) (i : Fin (Module.finrank ℝ E)) :
        b.repr w i = g.inner x (X i x) w := by
      have h := congrArg (fun z => g.inner x (X i x) z) (b.sum_repr w)
      simpa only [map_sum, map_smul, smul_eq_mul, hb, hv x hx, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
    ext v
    rw [Tensor0SSpace.sum_apply]
    let L := A.toMultilinearMap
    have h := L.map_sum (fun j i => b.repr (v j) i • b i)
    simp only [b.sum_repr, MultilinearMap.map_smul_univ, smul_eq_mul] at h
    rw [show A v = L v from rfl, h]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Tensor0SSpace.smul_apply, eval]
    change A (fun j => X (σ j) x) * metricEvaluationTest g (fun j => X (σ j) x) v = _
    rw [metricEvaluationTest_apply, mul_comm]
    simp only [hc, hb]
    rfl
  · intro x hx σ τ
    rw [eval]
    change metricEvaluationTest g (fun j => X (σ j) x) (fun j => X (τ j) x) = _
    simp only [metricEvaluationTest_apply, hv x hx, Fintype.prod_boole, ← funext_iff]

end DifferentialGeometry.Tensor0SBundle
