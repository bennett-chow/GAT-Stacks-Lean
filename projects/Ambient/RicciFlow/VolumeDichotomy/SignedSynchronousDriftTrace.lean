import RicciFlow.VolumeDichotomy.SignedAmbientDriftTrace
import RicciFlow.VolumeDichotomy.SignedDriftTraceAlgebra
import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionCorrection

/-! # Exact projected drift commutator in induced synchronous test fields -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private theorem induced_jet_zero_slot {s : ℕ} (g : SmoothRiemannianMetric I M)
    (ν : ∀ y : M, TangentSpace I y) (A : Tensor0SField (I := I) (M := M) ∞ s)
    (x : M) (X : TangentSpace I x) (u : Fin s → TangentSpace I x) (i : Fin s) (h : u i = 0) :
    inducedTensorJet g ν A x X u = 0 := by
  classical
  have hz {k : ℕ} (T : Tensor0SSpace k I x) (u' : Fin k → TangentSpace I x)
      (j : Fin k) (hu : u' j = 0) : T u' = 0 := by
    have heq : Function.update u' j (0 : TangentSpace I x) = u' :=
      Function.update_eq_self_iff.mpr hu.symm
    simpa only [zero_smul,heq] using T.map_update_smul u' j (0 : ℝ) (u' j)
  unfold inducedTensorJet
  apply sub_eq_zero.mpr
  apply Eq.trans (hz (totalNabla0SFun s (metricCov g) A x) (Fin.cons X u) i.succ
    (by simpa only [Fin.cons_succ] using h))
  symm
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : i = j
  · subst j; simp [h]
  · apply mul_eq_zero_of_right
    exact hz (A x) _ i (by simpa only [Function.update_of_ne hj] using h)

/-- Exact second derivative comparison for an arbitrary smooth covariant tensor on a
moving hyperplane in an induced synchronous frame, traced in all four ambient directions. -/
theorem inducedTensorDriftLaplacian_eq_ambient_add_error_synchronous [I.Boundaryless] {s : ℕ}
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M)
    (hdim : Module.finrank ℝ E = 4)
    (he : ∀ a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (hunit : (fun y => g.inner y (ν y) (ν y)) =ᶠ[nhds x] fun _ => 1)
    (hsync : ∀ a i, metricCov g (fun y => U i y) x (e a x) =
      (-g.inner x (U i x) (metricCov g (fun y => ν y) x (e a x))) • ν x) :
    inducedTensorDriftLaplacian g f (fun y => ν y) A e U x =
      weightedRoughLaplacian0S g f A x (fun i => U i x) +
      inducedTensorDriftError g f (fun y => ν y) A e x (fun i => U i x) := by
  classical
  let n := fun y => ν y
  let W := fun i => U i x
  let N := fun (y : M) (v : TangentSpace I y) (u : Fin s → TangentSpace I y) =>
    totalNabla0SFun s (metricCov g) A y (Fin.cons v u)
  let S := fun a : Fin 4 => metricCov g n x (e a x)
  let V := fun a : Fin 4 => metricCov g (fun y => e a y) x (e a x)
  let w := gradFun g f x
  let d := fun a : Fin 4 => mvfderiv I (fun y => N y (e a y) (fun i => U i y)) x (e a x)
  let k := fun a : Fin 4 => N x (V a) W
  let α := fun a i => g.inner x (W i) (S a)
  let J := fun a i => N x (e a x) (Function.update W i (ν x))
  let H := fun a i => A x (Function.update W i (S a))
  let γ := fun a i => g.inner x (W i) (metricCov g (fun y => metricCov g n y (e a y)) x (e a x))
  let β := fun a i => g.inner x (W i) (metricCov g n x (V a))
  let R := fun i => A x (Function.update W i (ν x))
  let weightCoeff := fun i => g.inner x (W i) (metricCov g n x w)
  let Q := fun i j => A x (Function.update (Function.update W i (ν x)) j (ν x))
  have hd (a : Fin 4) : mvfderiv I (fun y => inducedTensorJet g n A y (e a y) (fun i => U i y))
      x (e a x) = d a - ∑ i, (α a i *
        (J a i + H a i - ∑ j ∈ Finset.univ.erase i, α a j * Q i j) + R i * γ a i) := by
    rw [inducedTensorJet_derivative_split g ν (e a) A U x,
      normalCorrection_derivative_synchronous g ν (e a) A U x hunit (hsync a)]
  have hz (a : Fin 4) (i : Fin s) : normalComplementCov g n (fun y => U i y) x (e a x) = 0 := by
    unfold normalComplementCov normalComplementProjection
    rw [hsync a i]
    simp [n,hunit.self_of_nhds]
  have hW (a : Fin 4) (i : Fin s) : N x (e a x)
      (Function.update W i (metricCov g (fun y => U i y) x (e a x))) = -(α a i * J a i) := by
    rw [hsync]
    dsimp only [N,J,α,S,n]
    rw [Fin.cons_update,Fin.cons_update]
    rw [Tensor0SSpace.map_update_smul, smul_eq_mul, neg_mul]
  have hLap (i : Fin s) : g.inner x (W i) (normalDriftInFrame g f n e x) =
      (∑ a, (γ a i - β a i)) - weightCoeff i := by
    simp only [normalDriftInFrame,map_sub,map_sum,γ,β,weightCoeff,V,w]
  have hAmb := ambientTensorDrift_eval_derivative_sub_slots g f A e U x hdim he
  change (∑ a, (d a - k a - ∑ i, N x (e a x)
    (Function.update W i (metricCov g (fun y => U i y) x (e a x))))) -
      N x w W = _ at hAmb
  simp only [hW] at hAmb
  rw [← hAmb]
  unfold inducedTensorDriftLaplacian
  change (∑ a, (mvfderiv I (fun y => inducedTensorJet g n A y (e a y) (fun i => U i y))
    x (e a x) - inducedTensorJet g n A x (V a) W -
    ∑ i, inducedTensorJet g n A x (e a x)
      (Function.update W i (normalComplementCov g n (fun y => U i y) x (e a x))))) -
    inducedTensorJet g n A x w W = _
  have hz' (a : Fin 4) (i : Fin s) :
      inducedTensorJet g n A x (e a x) (Function.update W i 0) = 0 :=
    induced_jet_zero_slot g n A x _ _ i (Function.update_self ..)
  simp only [hd,hz,hz',Finset.sum_const_zero,sub_zero]
  unfold inducedTensorDriftError
  change _ = _ + (-(∑ i, g.inner x (W i) (normalDriftInFrame g f n e x) * R i) - _ - _ + _)
  simp only [hLap]
  exact synchronous_trace_algebra d k (N x w W) α J H γ β R weightCoeff Q

end RicciFlow.VolumeDichotomy
