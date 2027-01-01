import CurvaturePairs
import IndexTheory.Geometry.VolumeCurvatureDerivative
/-! The covariant derivative of an arbitrary curvature insertion.
The proof follows the metric compatibility argument in the four-dimensional
case in IndexTheory.Geometry.VolumeCurvatureDerivative. -/
noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.EvenRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
private theorem totalNabla_trace_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    totalNabla0SFun s (LeviCivita g) (metricTraceFirstTwoField g A) x (Fin.cons X v) =
      ∑ i, totalNabla0SFun (s + 2) (LeviCivita g) A x
        (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) v))) := by
  rw [nabla_metricTraceFirstTwo0S (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) A b _
    (metricInverseInBasis_of_orthonormal g b hb)]
  simp [identityInvMetric, diagonalInvMetric]
  rfl

variable {d : ℕ}
local notation "Tensor" => Tensor0SField (I := I) (M := M) (n := ∞)

set_option maxHeartbeats 1400000
private def tracePosition (l : ℕ) (h : l+1 < d) (a : Fin (d+4)) : Fin (d+4) := ⟨if a.val < d then
    if a.val = l then 0 else if a.val = l+1 then 2 else a.val+4
    else if a.val = d then l+4 else if a.val = d+1 then l+5 else
    if a.val = d+2 then 3 else 1, by split_ifs <;> omega⟩

omit [I.Boundaryless] in
/-- The two curvature slots are replaced in the same order as in insertCurvature. -/
theorem nabla_insert (g : SmoothRiemannianMetric I M) (l : ℕ)
    (h : l+1 < d) (A : Tensor d) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin d → TangentSpace I x) :
    totalNabla0SFun d (LeviCivita g) (insertCurvature g l h A) x (Fin.cons X v) =
      ∑ j, ∑ i, let u : Fin d → TangentSpace I x := fun a => if a.val = l then b i else
                    if a.val = l+1 then b j else v a
                let w := vec4 (v ⟨l,by omega⟩) (v ⟨l+1,h⟩) (b j) (b i)
                totalNabla0SFun d (LeviCivita g) A x (Fin.cons X u) * metricRm04At g x w +
                  A x u * totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x (Fin.cons X w) := by
  rw [insertCurvature, totalNabla_trace_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [totalNabla_trace_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  let w : Fin (d+4) → TangentSpace I x :=
    Fin.cons (b i) (Fin.cons (b i) (Fin.cons (b j) (Fin.cons (b j) v)))
  have hw (a : Fin d) : w a.succ.succ.succ.succ = v a := by
    simp [w]
  have h0 : w 0 = b i := rfl
  have h1 : w (Fin.succ 0) = b i := rfl
  have h2 : w (Fin.succ (Fin.succ 0)) = b j := rfl
  have h3 : w (Fin.succ (Fin.succ (Fin.succ 0))) = b j := rfl

  conv_lhs =>
    arg 2
    equals Fin.cons X (fun r => w (tracePosition l h r)) =>
      funext r
      exact Fin.cases rfl (fun _ => rfl) r
  erw [totalNabla0SFun_product_apply (s := d) (q := 4)
    (LeviCivita g) (metricCov_smooth g)]
  have ha : (fun r => w (tracePosition l h r)) ∘ Fin.castAdd 4 =
      fun a : Fin d => if a.val = l then b i else if a.val = l+1 then b j else v a := by
    funext a
    change w (tracePosition l h (Fin.castAdd 4 a)) = _
    split_ifs with hA hB
    · rw [show tracePosition l h (Fin.castAdd 4 a) = 0 by
        ext; simp [tracePosition, hA, show l < d by omega], h0]
    · rw [show tracePosition l h (Fin.castAdd 4 a) = Fin.succ (Fin.succ 0) by
        ext; simp [tracePosition, hB, h, Nat.mod_eq_of_lt (show 2 < d+4 by omega)], h2]
    · rw [show tracePosition l h (Fin.castAdd 4 a) = a.succ.succ.succ.succ by
        ext; simp [tracePosition, a.isLt, hA, hB], hw]

  have he : (fun r => w (tracePosition l h r)) ∘ Fin.natAdd d =
      vec4 (v ⟨l,by omega⟩) (v ⟨l+1,h⟩) (b j) (b i) := by
    funext a
    fin_cases a
    · exact (congrArg w (show tracePosition l h (Fin.natAdd d 0) =
        (⟨l,by omega⟩ : Fin d).succ.succ.succ.succ by
        ext; simp [tracePosition])).trans (hw _)
    · exact (congrArg w (show tracePosition l h (Fin.natAdd d 1) =
        (⟨l+1,h⟩ : Fin d).succ.succ.succ.succ by
        ext; simp [tracePosition])).trans (hw _)
    · exact (congrArg w (show tracePosition l h (Fin.natAdd d (2 : Fin 4)) =
        Fin.succ (Fin.succ (Fin.succ 0)) by
        ext; simp [tracePosition])).trans h3
    · exact (congrArg w (show tracePosition l h (Fin.natAdd d (3 : Fin 4)) =
        Fin.succ 0 by ext; simp [tracePosition])).trans h1

  rw [ha, he]
  rfl
end IndexTheory.EvenRank
