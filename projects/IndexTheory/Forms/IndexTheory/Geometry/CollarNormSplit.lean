import IndexTheory.Geometry.CollarSignatureOperator
import IndexTheory.Geometry.CollarProductStarOdd
import IndexTheory.Geometry.MetricFormPairing
import IndexTheory.Integration.MetricVolumeForm

/-!
# The norm of a form on a product collar splits into tangential and normal parts

* `frameSum_succ_eq`: for an alternating `(n+1)`-form `A` and vectors `f : Fin 4 → V`,
  `Σ_{j : Fin (n+1) → Fin 4} A(f∘j)² = Σ_{j → Fin 3} A(f∘succ∘j)² + (n+1) Σ_{j → Fin 3} (ι_{f 0}A)(f∘succ∘j)²`
  (induction on the degree via `curryLeft`).
* `Collar.normSq_eq_slice_add_normal`: `|w|²_{h + dt²} = |w|_t|²_h + |(ι_{∂t} w)|_t|²_h`.
* `Collar.sum_normSq_minus`: for `ψ ∈ Ω⁻` of the product collar, `Σ_k |ψ_k|² = 2 Σ_{k ≤ 3} |ψ_k|_t|²`.
-/

noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

section FrameSums

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Fin 4 → V)

/-- `Σ_{j : Fin n → Fin 4} A(f∘j)²`. -/
def frameSumAll (n : ℕ) (A : V [⋀^Fin n]→L[ℝ] ℝ) : ℝ :=
  ∑ j : Fin n → Fin 4, A (fun i => f (j i)) * A (fun i => f (j i))

/-- `Σ_{j : Fin n → Fin 3} A(f∘succ∘j)²`. -/
def frameSumTan (n : ℕ) (A : V [⋀^Fin n]→L[ℝ] ℝ) : ℝ :=
  ∑ j : Fin n → Fin 3, A (fun i => f (j i).succ) * A (fun i => f (j i).succ)

private theorem fs_sum_cons {m n : ℕ} (F : (Fin (n + 1) → Fin m) → ℝ) :
    ∑ j, F j = ∑ a : Fin m, ∑ j' : Fin n → Fin m, F (Fin.cons a j') := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin m)).sum_comp, Fintype.sum_prod_type]
  rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem fs_cons_comp {m n : ℕ} (g : Fin m → V) (a : Fin m) (j' : Fin n → Fin m) :
    (fun i => g ((Fin.cons a j' : Fin (n + 1) → Fin m) i)) = Fin.cons (g a) (fun i => g (j' i)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · rfl

theorem frameSumAll_succ (n : ℕ) (A : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    frameSumAll f (n + 1) A = ∑ a : Fin 4, frameSumAll f n (A.curryLeft (f a)) := by
  unfold frameSumAll
  rw [fs_sum_cons]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [fs_cons_comp f a j', ContinuousAlternatingMap.curryLeft_apply_apply]
  rfl

theorem frameSumTan_succ (n : ℕ) (A : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    frameSumTan f (n + 1) A = ∑ i : Fin 3, frameSumTan f n (A.curryLeft (f i.succ)) := by
  unfold frameSumTan
  rw [fs_sum_cons]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [fs_cons_comp (fun i : Fin 3 => f i.succ) a j', ContinuousAlternatingMap.curryLeft_apply_apply]
  rfl

theorem frameSumAll_zero (A : V [⋀^Fin 0]→L[ℝ] ℝ) : frameSumAll f 0 A = frameSumTan f 0 A := by
  unfold frameSumAll frameSumTan
  rw [Fintype.sum_unique, Fintype.sum_unique]
  congr 1 <;> exact congrArg A (funext fun i => Fin.elim0 i)

theorem frameSumTan_neg (n : ℕ) (A : V [⋀^Fin n]→L[ℝ] ℝ) :
    frameSumTan f n (-A) = frameSumTan f n A := by
  unfold frameSumTan
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousAlternatingMap.neg_apply]
  ring

theorem frameSumTan_zero_form (n : ℕ) : frameSumTan f n (0 : V [⋀^Fin n]→L[ℝ] ℝ) = 0 := by
  unfold frameSumTan
  simp

private theorem fs_curryLeft_same (n : ℕ) (A : V [⋀^Fin (n + 2)]→L[ℝ] ℝ) (v : V) :
    (A.curryLeft v).curryLeft v = 0 := by
  ext x
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  exact A.map_eq_zero_of_eq _ (i := (0 : Fin (n + 2))) (j := 1) (by simp) (by simp)

private theorem fs_curryLeft_swap (n : ℕ) (A : V [⋀^Fin (n + 2)]→L[ℝ] ℝ) (v w : V) :
    (A.curryLeft w).curryLeft v = -(A.curryLeft v).curryLeft w := by
  ext x
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  have h : A ((Fin.cons v (Fin.cons w x) : Fin (n + 2) → V) ∘ Equiv.swap 0 1) =
      -A (Fin.cons v (Fin.cons w x) : Fin (n + 2) → V) :=
    A.map_swap _ (by simp)
  have e : ((Fin.cons w (Fin.cons v x) : Fin (n + 2) → V)) =
      (Fin.cons v (Fin.cons w x) : Fin (n + 2) → V) ∘ Equiv.swap 0 1 := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · have h0 : (k.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
        have h1 : (k.succ.succ : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, Fin.cons_succ]
  exact (congrArg A e).trans h

/-- **Splitting the frame sum.** -/
theorem frameSum_succ_eq (n : ℕ) (A : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    frameSumAll f (n + 1) A =
      frameSumTan f (n + 1) A + (n + 1) * frameSumTan f n (A.curryLeft (f 0)) := by
  induction n with
  | zero =>
    rw [frameSumAll_succ, Fin.sum_univ_succ, frameSumTan_succ]
    simp only [frameSumAll_zero]
    push_cast
    ring
  | succ n ih =>
    rw [frameSumAll_succ, Fin.sum_univ_succ, ih, fs_curryLeft_same, frameSumTan_zero_form]
    have hi : ∀ i : Fin 3, frameSumAll f (n + 1) (A.curryLeft (f i.succ)) =
        frameSumTan f (n + 1) (A.curryLeft (f i.succ)) +
          (n + 1) * frameSumTan f n ((A.curryLeft (f 0)).curryLeft (f i.succ)) := by
      intro i
      rw [ih, fs_curryLeft_swap, frameSumTan_neg]
    simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← frameSumTan_succ, ← frameSumTan_succ]
    push_cast
    ring

end FrameSums

namespace Collar

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

omit [T2Space Y] in
private theorem nd_slice_frame {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (y : Y) (t : ℝ)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)) (j : Fin k → Fin 3) :
    slice t w y (fun i => b (j i)) = w (y, t) (fun i => productFrame b t (j i).succ) := by
  rw [slice_apply_apply]
  congr 1
  funext i
  rw [productFrame_succ]
  rfl

omit [T2Space Y] in
private theorem nd_factorial_slice {k : ℕ} (h : SmoothRiemannianMetric (𝓡 3) Y)
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (y : Y) (t : ℝ)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y))
    (hb : ∀ i j, h.inner y (b i) (b j) = if i = j then 1 else 0) :
    (k.factorial : ℝ) * metricExteriorInnerAt h y (slice t w y) (slice t w y) =
      frameSumTan (productFrame b t) k (w (y, t)) := by
  rw [factorial_mul_metricExteriorInnerAt h y b hb]
  unfold frameSumTan
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nd_slice_frame w y t b j]

/-- **The product norm splits** into the tangential and normal parts:
`|w(y,t)|²_{h + dt²} = |w|_t (y)|²_h + |(ι_{∂t} w)|_t (y)|²_h`. -/
theorem normSq_eq_slice_add_normal {n : ℕ} (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (n + 1)) (y : Y) (t : ℝ) :
    metricExteriorInnerAt (productMetric h) (y, t) (w (y, t)) (w (y, t)) =
      metricExteriorInnerAt h y (slice t w y) (slice t w y) +
        metricExteriorInnerAt h y (slice t (normal w) y) (slice t (normal w) y) := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis h oY y (by norm_num)
  have h1 := factorial_mul_metricExteriorInnerAt (productMetric h) (y, t) (productFrame b t)
    (productFrame_orthonormal h b hb t) (w (y, t)) (w (y, t))
  have h2 := nd_factorial_slice h w y t b hb
  have h3 := nd_factorial_slice h (normal w) y t b hb
  have hsplit := frameSum_succ_eq (productFrame b t) n (w (y, t))
  have hn : (normal w) (y, t) = (w (y, t)).curryLeft (productFrame b t 0) := by
    rw [normal_apply, productFrame_zero]
  rw [hn] at h3
  have hA : frameSumAll (productFrame b t) (n + 1) (w (y, t)) =
      ((n + 1).factorial : ℝ) * metricExteriorInnerAt (productMetric h) (y, t) (w (y, t))
        (w (y, t)) := by
    rw [h1]
    rfl
  rw [hA, ← h2, ← h3, Nat.factorial_succ] at hsplit
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  push_cast at hsplit
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * (n.factorial : ℝ) := by positivity
  apply mul_left_cancel₀ hpos.ne'
  linear_combination hsplit

/-- For functions the norm is the norm of the slice. -/
theorem normSq_eq_slice_zero (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) (y : Y) (t : ℝ) :
    metricExteriorInnerAt (productMetric h) (y, t) (w (y, t)) (w (y, t)) =
      metricExteriorInnerAt h y (slice t w y) (slice t w y) := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis h oY y (by norm_num)
  have h1 := factorial_mul_metricExteriorInnerAt (productMetric h) (y, t) (productFrame b t)
    (productFrame_orthonormal h b hb t) (w (y, t)) (w (y, t))
  have h2 := nd_factorial_slice h w y t b hb
  have hA : frameSumAll (productFrame b t) 0 (w (y, t)) =
      ((0 : ℕ).factorial : ℝ) * metricExteriorInnerAt (productMetric h) (y, t) (w (y, t))
        (w (y, t)) := by
    rw [h1]
    rfl
  have h0 := frameSumAll_zero (productFrame b t) (w (y, t))
  rw [hA, ← h2] at h0
  simpa using h0

omit [T2Space Y] in
private theorem nd_neg {k : ℕ} (h : SmoothRiemannianMetric (𝓡 3) Y) (y : Y)
    (a : TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt h y ((-1 : ℝ) • a) ((-1 : ℝ) • a) = metricExteriorInnerAt h y a a := by
  rw [metricExteriorInnerAt_smul_left,
    metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]
  ring

/-- **Pointwise norm of an `Ω⁻` form on the product collar**: the normal parts are stars of the
tangential parts, so `Σ_k |ψ_k|² = 2 Σ_{k ≤ 3} |ψ_k|_t|²`. -/
theorem sum_normSq_minus (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus)
    (y : Y) (t : ℝ) :
    metricExteriorInnerAt (productMetric h) (y, t) (ψ.1 (y, t)) (ψ.1 (y, t)) +
      metricExteriorInnerAt (productMetric h) (y, t) (ψ.2.1 (y, t)) (ψ.2.1 (y, t)) +
      metricExteriorInnerAt (productMetric h) (y, t) (ψ.2.2.1 (y, t)) (ψ.2.2.1 (y, t)) +
      metricExteriorInnerAt (productMetric h) (y, t) (ψ.2.2.2.1 (y, t)) (ψ.2.2.2.1 (y, t)) +
      metricExteriorInnerAt (productMetric h) (y, t) (ψ.2.2.2.2 (y, t)) (ψ.2.2.2.2 (y, t)) =
    2 * (metricExteriorInnerAt h y (slice t ψ.1 y) (slice t ψ.1 y) +
      metricExteriorInnerAt h y (slice t ψ.2.1 y) (slice t ψ.2.1 y) +
      metricExteriorInnerAt h y (slice t ψ.2.2.1 y) (slice t ψ.2.2.1 y) +
      metricExteriorInnerAt h y (slice t ψ.2.2.2.1 y) (slice t ψ.2.2.2.1 y)) := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨-, hB, hC, -, hE⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  simp only
  -- normal slices are stars of tangential slices
  have nb : slice t (normal b) = metricHodgeStar3Three h oY (slice t e) := by
    have hb' : b = -metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY) e := by
      rw [hB, neg_neg]
    rw [hb', normal_neg, slice_neg, slice_normal_hodgeStarThreeForm_product, neg_neg]
  have nc : slice t (normal c) = -metricHodgeStar3Two h oY (slice t c) := by
    have hc' : c = -metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY) c := by
      rw [hC, neg_neg]
    conv_lhs => rw [hc']
    rw [normal_neg, slice_neg, slice_normal_hodgeStarTwoForm_product]
  have he' : e = metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY) b := by
    obtain ⟨-, -, -, hD, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
    exact (neg_inj.mp hD).symm
  have ne : slice t (normal e) = -metricHodgeStar3One h oY (slice t b) := by
    rw [he', slice_normal_hodgeStarOneForm_product]
  have hf' : f = metricHodgeStarZeroForm4 (productMetric h) (timeFirstOrientation h oY) a :=
    (neg_inj.mp hE).symm
  have nf : slice t (normal f) = metricHodgeStar3Zero h oY (slice t a) := by
    rw [hf', slice_normal_hodgeStarZeroForm4_product]
  rw [normSq_eq_slice_zero h oY a y t,
    normSq_eq_slice_add_normal h oY b y t,
    normSq_eq_slice_add_normal h oY c y t,
    normSq_eq_slice_add_normal h oY e y t,
    normSq_eq_slice_add_normal h oY f y t, slice_eq_zero_of_four f t, nb, nc, ne, nf]
  have s1 : ∀ x, metricExteriorInnerAt h y ((0 : DifferentialForm (𝓡 3) Y 4) y)
      ((0 : DifferentialForm (𝓡 3) Y 4) y) = 0 * x := fun x => by
    rw [zero_mul]
    exact metricExteriorInnerAt_zero_left h y _
  rw [s1 0]
  simp only [DifferentialForm.neg_apply]
  rw [nd_neg, nd_neg, metricExteriorInnerAt_metricHodgeStar3Three,
    metricExteriorInnerAt_metricHodgeStar3Two, metricExteriorInnerAt_metricHodgeStar3One,
    metricExteriorInnerAt_metricHodgeStar3Zero]
  ring

end Collar

end IndexTheory
