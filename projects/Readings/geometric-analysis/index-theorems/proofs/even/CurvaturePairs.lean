import IndexTheory.Geometry.VolumeCurvatureTensor

/-! Repeated contraction of the oriented volume with curvature.
The ordered pair (i,j) contributes ⟨R(X,Y)eⱼ,eᵢ⟩. The contraction
uses the two metric traces of IndexTheory.Geometry.VolumeCurvatureTensor. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.EvenRank

variable {d : ℕ}

set_option maxHeartbeats 1400000
private def place (l : ℕ) (h : l+1 < d) (a : Fin (d+4)) : Fin (d+4) := ⟨if a.val < d then
    if a.val = l then 0 else if a.val = l+1 then 2 else a.val+4
    else if a.val = d then l+4 else if a.val = d+1 then l+5 else
    if a.val = d+2 then 3 else 1, by split_ifs <;> omega⟩

private def slots (l : ℕ) (h : l+1 < d) : Equiv.Perm (Fin (d+4)) :=
  Equiv.ofBijective (place l h) (Finite.injective_iff_bijective.mp (by
    intro a b he
    apply Fin.ext
    have hv := congrArg Fin.val he
    simp only [place] at hv
    split_ifs at hv <;> omega))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "Tensor" => Tensor0SField (I := I) (M := M) (n := ∞)

/-- Replace slots l,l+1 by the first curvature pair. -/
def insertCurvature (g : SmoothRiemannianMetric I M) (l : ℕ) (h : l+1 < d)
    (A : Tensor d) : Tensor d :=
  metricTraceFirstTwoField g (metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞ (slots l h)
      (tensor0SFieldProduct ∞ A (metricRm04 g))))

/-- Start after s free slots. Each iteration takes two more slots.
Only the range s+2k ≤ d is used. Outside it the tensor is zero. -/
def pairedVolume [NeZero d] (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (s : ℕ) : ℕ → Tensor d
  | 0 => by
    letI : Nontrivial E := Module.nontrivial_of_finrank_pos
      (by rw [o.dimension_eq]; exact Nat.pos_of_ne_zero (NeZero.ne d))
    exact AlternatingSection.toMultilinearSection (metricVolumeForm g o)
  | k+1 => if h : s+2*k+1 < d then
      insertCurvature g (s+2*k) h (pairedVolume g o s k) else 0
omit [T2Space M] in
private theorem traceFirstTwo_apply_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwoField g A x v =
      ∑ i, A x (Fin.cons (b i) (Fin.cons (b i) v)) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  rfl


/-- In a metric frame each trace supplies one summation. In the Riemann
tensor the order j,i is essential for the sign. -/
theorem insertCurvature_apply (g : SmoothRiemannianMetric I M) (l : ℕ)
    (h : l+1 < d) (A : Tensor d) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin d → TangentSpace I x) :
    insertCurvature g l h A x v =
      ∑ j, ∑ i, A x (fun a => if a.val = l then b i else
        if a.val = l+1 then b j else v a) *
        metricRm04At g x (vec4 (v ⟨l,by omega⟩) (v ⟨l+1,h⟩) (b j) (b i)) := by
  rw [insertCurvature, traceFirstTwo_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [traceFirstTwo_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  let w : Fin (d+4) → TangentSpace I x :=
    Fin.cons (b i) (Fin.cons (b i) (Fin.cons (b j) (Fin.cons (b j) v)))
  have hw (a : Fin d) : w a.succ.succ.succ.succ = v a := by
    simp [w]
  have h0 : w 0 = b i := rfl
  have h1 : w (Fin.succ 0) = b i := rfl
  have h2 : w (Fin.succ (Fin.succ 0)) = b j := rfl
  have h3 : w (Fin.succ (Fin.succ (Fin.succ 0))) = b j := rfl
  congr 1
  · apply congrArg (A x)
    funext a
    change w (place l h (Fin.castAdd 4 a)) = _
    split_ifs with hA hB
    · rw [show place l h (Fin.castAdd 4 a) = 0 by
        ext; simp [place, hA, show l < d by omega], h0]
    · rw [show place l h (Fin.castAdd 4 a) = Fin.succ (Fin.succ 0) by
        ext; simp [place, hB, h, Nat.mod_eq_of_lt (show 2 < d+4 by omega)], h2]
    · rw [show place l h (Fin.castAdd 4 a) = a.succ.succ.succ.succ by
        ext; simp [place, a.isLt, hA, hB], hw]
  · change metricRm04At g x (fun r => w (place l h (Fin.natAdd d r))) = _
    apply congrArg (metricRm04At g x)
    funext a
    fin_cases a
    · exact (congrArg w (show place l h (Fin.natAdd d 0) =
        (⟨l,by omega⟩ : Fin d).succ.succ.succ.succ by
        ext; simp [place])).trans (hw _)
    · exact (congrArg w (show place l h (Fin.natAdd d 1) =
        (⟨l+1,h⟩ : Fin d).succ.succ.succ.succ by
        ext; simp [place])).trans (hw _)
    · exact (congrArg w (show place l h (Fin.natAdd d (2 : Fin 4)) =
        Fin.succ (Fin.succ (Fin.succ 0)) by
        ext; simp [place])).trans h3
    · exact (congrArg w (show place l h (Fin.natAdd d (3 : Fin 4)) =
        Fin.succ 0 by ext; simp [place])).trans h1

end IndexTheory.EvenRank
