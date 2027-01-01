/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConnectionJetSmall
import DifferentialGeometry.Geometry.Curvature.Bounds.ReferenceDerivatives

/-! The curvature connection formula with its model term cancelled exactly. -/
noncomputable section
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor (metricTraceFirstTwoField)
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Tensor
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private theorem exists_iter_cov_metric_trace_first_two_bound (r k : ℕ) :
    ∃ C > 0, ∀ (G : SmoothRiemannianMetric I M)
      (T : Tensor0SField (I := I) (M := M) ∞ (r + 2)) (x : M),
      Real.sqrt (normSq0S G x (r + k)
        (iterCov G r (metricTraceFirstTwoField G T) k x)) ≤
      C * Real.sqrt (normSq0S G x ((r + 2) + k)
        (iterCov G (r + 2) T k x)) := by
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ ((r + k) + 2)
  refine ⟨1 + Real.sqrt D, by positivity, ?_⟩
  intro G T x
  have h := Real.sqrt_le_sqrt (norm_sq_iter_cov_metric_trace_first_two_le G T k x)
  change _ ≤ Real.sqrt (D * normSq0S G x ((r + 2) + k)
    (iterCov G (r + 2) T k x)) at h
  rw [Real.sqrt_mul (by dsimp only [D]; positivity : 0 ≤ D)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg D])
    (Real.sqrt_nonneg _))

private theorem jet_add_le (G : SmoothRiemannianMetric I M)
    {r : ℕ} (T V : Tensor0SField (I := I) (M := M) ∞ r) (j : ℕ) (x : M) :
    Real.sqrt (normSq0S G x (r + j) (iterCov G r (T + V) j x)) ≤
      Real.sqrt (normSq0S G x (r + j) (iterCov G r T j x)) +
        Real.sqrt (normSq0S G x (r + j) (iterCov G r V j x)) := by
  rw [iterCov_add]
  exact DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_add_le G x (r + j) _ _

private theorem jet_sub_le (G : SmoothRiemannianMetric I M)
    {r : ℕ} (T V : Tensor0SField (I := I) (M := M) ∞ r) (j : ℕ) (x : M) :
    Real.sqrt (normSq0S G x (r + j) (iterCov G r (T - V) j x)) ≤
      Real.sqrt (normSq0S G x (r + j) (iterCov G r T j x)) +
        Real.sqrt (normSq0S G x (r + j) (iterCov G r V j x)) := by
  rw [iterCov_sub]
  exact DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_sub_le G x (r + j) _ _


/-- The difference of the lowered connection curvatures is controlled by
connection-difference derivatives, with no additive model-curvature term. -/
theorem exists_iterCov_connection_curvature_difference_bound [BoundarylessManifold I M]
    (j : ℕ) :
    ∃ C > 0, ∀ (G g : SmoothRiemannianMetric I M) (x : M),
      let L := metricLoweredConnectionDifferenceField G g
      let S := CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)
      Real.sqrt (normSq0S G x (4+j) (iterCov G 4 (S-metricRm04 G) j x)) ≤
        2*Real.sqrt (normSq0S G x (3+(j+1)) (iterCov G 3 L (j+1) x)) +
        2*C*∑ c ∈ Finset.range (j+1), (j.choose c : ℝ)*
          Real.sqrt (normSq0S G x (3+c) (iterCov G 3 L c x))*
          Real.sqrt (normSq0S G x (3+(j-c)) (iterCov G 3 L (j-c) x)) := by
  obtain ⟨C,hC,htrace⟩ := exists_iter_cov_metric_trace_first_two_bound (I := I) (M := M) 4 j
  refine ⟨C,hC,?_⟩
  intro G g x
  dsimp only
  obtain ⟨e₁,e₂,e₃,e₄,he⟩ := exists_rm04Section_connection_difference (I := I) (M := M)
  let L := metricLoweredConnectionDifferenceField G g
  let D := covStep G 3 L
  let P := tensor0SFieldProduct ∞ L L
  let Q := metricTraceFirstTwoField G (Tensor0SField.domDomCongr ∞ e₄ P)
  let T₁ := Tensor0SField.domDomCongr ∞ e₁ D
  let T₂ := Tensor0SField.domDomCongr ∞ e₂ D
  let T₃ := Tensor0SField.domDomCongr ∞ e₃ Q
  let N (T : Tensor0SField (I := I) (M := M) ∞ 4) :=
    Real.sqrt (normSq0S G x (4+j) (iterCov G 4 T j x))
  obtain ⟨b,hb⟩ := exists_orthonormal_basis G x
  have hi := metricInverseInBasis_identity_of_orthonormal G b hb
  have hperm (e : Fin 4 ≃ Fin 4) (T : Tensor0SField (I := I) (M := M) ∞ 4) :
      N (Tensor0SField.domDomCongr ∞ e T) = N T := by
    dsimp only [N]
    rw [normSq0S_iterCov_domDomCongr G e T j x b hi]
  have h₁ : N T₁ = N D := hperm e₁ D
  have h₂ : N T₂ = N D := hperm e₂ D
  have h₃ : N T₃ = N Q := hperm e₃ Q
  have hD : N D = Real.sqrt (normSq0S G x (3+(j+1)) (iterCov G 3 L (j+1) x)) := by
    dsimp only [N,D]
    rw [← normSq0S_iterCov_shift G L j x b hi]
  have hQ := htrace G (Tensor0SField.domDomCongr ∞ e₄ P) x
  rw [normSq0S_iterCov_domDomCongr G e₄ P j x b hi] at hQ
  have hP := iterCov_product_sqrtNormSq_le G x b hi j L L
  have hQ' := hQ.trans (mul_le_mul_of_nonneg_left hP hC.le)
  have h₀ := jet_sub_le G T₁ T₂ j x
  have h₄ := jet_add_le G (T₁-T₂) Q j x
  have h₅ := jet_sub_le G (T₁-T₂+Q) T₃ j x
  change N (T₁-T₂) ≤ N T₁+N T₂ at h₀
  change N (T₁-T₂+Q) ≤ N (T₁-T₂)+N Q at h₄
  change N (T₁-T₂+Q-T₃) ≤ N (T₁-T₂+Q)+N T₃ at h₅
  have hout : N (T₁-T₂+Q-T₃) ≤ 2*N D+2*N Q := by
    rw [h₁,h₂] at h₀
    rw [h₃] at h₅
    linarith only [h₀,h₄,h₅]
  have heq : CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g) -
      metricRm04 G = T₁-T₂+Q-T₃ := by
    rw [he G g]
    dsimp only [T₁,T₂,T₃,Q,D,P,L]
    abel
  rw [heq]
  rw [hD] at hout
  change N Q ≤ _ at hQ'
  dsimp only [N] at hout hQ'
  linarith only [hout,hQ']

/-- The reference derivatives of the actual connection curvature converge
uniformly, with their reference-model term cancelled as a tensor. -/
theorem eventually_connection_curvature_jet_difference_lt [I.Boundaryless]
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ)
    (hconv : ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ j in Filter.atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C k (G j t) (g t) R < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in Filter.atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      Real.sqrt (normSq0S (g t) x (4+p) (iterCov (g t) 4
        (CovariantDerivative.rm04Section (g t) (metricCov (G j t)) (metricCov_smooth (G j t)) -
          metricRm04 (g t)) p x)) < ε := by
  obtain ⟨K,hK,hbound⟩ := exists_iterCov_connection_curvature_difference_bound
    (I := I) (M := M) p
  let N : ℝ := ∑ c ∈ Finset.range (p+1), (p.choose c : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let A : ℝ := 2+2*K*N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let η := min (1/2) (ε/(A+1))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hbudget : A*η < ε := by
    have h := (le_div_iff₀ (by positivity : 0 < A+1)).mp
      (min_le_right (1/2) (ε/(A+1)))
    change η*(A+1) ≤ ε at h
    nlinarith
  have hconn (k : Fin (p+2)) := eventually_connection_difference_jet_lt R g G hab hg hC
    k.val (hconv (k.val+1)) hη
  filter_upwards [Filter.eventually_all.mpr hconn] with j hj
  intro t ht x hx
  let L := metricLoweredConnectionDifferenceField (g t) (G j t)
  have hjet (k : ℕ) (hk : k ≤ p+1) :
      Real.sqrt (normSq0S (g t) x (3+k) (iterCov (g t) 3 L k x)) ≤ η :=
    (hj ⟨k,by omega⟩ t ht x hx).le
  have hs : (∑ c ∈ Finset.range (p+1), (p.choose c : ℝ)*
      Real.sqrt (normSq0S (g t) x (3+c) (iterCov (g t) 3 L c x))*
      Real.sqrt (normSq0S (g t) x (3+(p-c)) (iterCov (g t) 3 L (p-c) x))) ≤ N*η^2 := by
    calc
      _ ≤ ∑ c ∈ Finset.range (p+1), (p.choose c : ℝ)*η*η := by
        apply Finset.sum_le_sum
        intro c hc
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hjet c (by
          have := Finset.mem_range.mp hc; omega)) (Nat.cast_nonneg _))
          (hjet (p-c) (by omega)) (Real.sqrt_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hη.le)
      _ = N*η^2 := by dsimp [N]; simp_rw [mul_assoc]; rw [← Finset.sum_mul]; ring
  have hb := hbound (g t) (G j t) x
  dsimp only at hb
  have he : 2*Real.sqrt (normSq0S (g t) x (3+(p+1)) (iterCov (g t) 3 L (p+1) x)) +
      2*K*(∑ c ∈ Finset.range (p+1), (p.choose c : ℝ)*
        Real.sqrt (normSq0S (g t) x (3+c) (iterCov (g t) 3 L c x))*
        Real.sqrt (normSq0S (g t) x (3+(p-c)) (iterCov (g t) 3 L (p-c) x))) ≤ A*η := by
    have ht0 := hjet (p+1) le_rfl
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*K)
    have heps : η^2 ≤ η := by nlinarith
    have he := mul_le_mul_of_nonneg_left heps (mul_nonneg (by positivity : 0 ≤ 2*K) hN)
    dsimp [A]
    nlinarith
  exact hb.trans_lt (he.trans_lt hbudget)

end RicciFlow.VolumeDichotomy
