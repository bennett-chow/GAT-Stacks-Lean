/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.SteadyOperator
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong
import DifferentialGeometry.Geometry.VectorField.Product
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback

/-! # Transport of a stable tensor by the complete steady soliton flow

We differentiate both the tensor and the two differentials of the canonical
diffeomorphism. The variational equation for the flow and the steady soliton
identity turn these three terms into the full Lichnerowicz operator.
-/

noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open BryantBlueprint
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2
local notation "RT" => 𝓘(ℝ, ℝ)
local notation "Q" => ModelWithCorners.prod 𝓘(ℝ, ℝ) I

omit [I.Boundaryless] in
private theorem flow_pushforward_diff (F : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hF : ContMDiff Q I ∞ (fun q : ℝ × M => F q.1 q.2))
    (x : M) (v : TangentSpace I x) (t : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := I) (fun r => F r x)
      (fun r => mfderiv I I (F r : M → M) x v) t) t := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  let U := productVectorField (0 : ContMDiffSection RT ℝ ∞ (TangentSpace RT : ℝ → Type _)) Y
  let G := fun q : ℝ × M => F q.1 q.2
  have hslot : ContMDiff RT (ModelWithCorners.tangent Q) ∞ (fun s : ℝ =>
      (⟨(s, x), U (s, x)⟩ : TangentBundle Q (ℝ × M))) :=
    U.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hd := (hF.contMDiff_tangentMap (m := (2 : ℕ)) (by simp)).comp (hslot.of_le (by simp))
  apply differentiableAt_chartRepAt_of_contMDiffAt_two
  apply hd.contMDiffAt.congr_of_eventuallyEq
  filter_upwards with r
  apply congrArg (fun u : TangentSpace I (F r x) => (⟨F r x, u⟩ : TangentBundle I M))
  change mfderiv I I (F r : M → M) x v = mfderiv Q I G (r, x) (U (r, x))
  have hi : HasMFDerivAt I Q (fun y : M => (r, y)) x
      ((0 : TangentSpace I x →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) :=
    (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id ..)
  have hD := (hF.mdifferentiable (by simp) (r, x)).hasMFDerivAt.comp x hi
  rw [show mfderiv I I (F r : M → M) x = _ from hD.mfderiv]
  change mfderiv Q I G (r, x) (0, v) = mfderiv Q I G (r, x) (U (r, x))
  apply congrArg (mfderiv Q I G (r, x))
  change (0, v) = (0, Y x)
  rw [hY]

/-- The actual canonical pullback of a smooth covariant two-tensor. -/
def canonicalTensorPullback [CompleteSpace E] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g p 0)
    (A : Two) (t : ℝ) : Two :=
  pullbackTensor02FieldCross (canonicalFlowDiffeomorph g p 0 hc hs t) A

/-- Time derivative of the canonical pullback, expressed by the full geometric
Lichnerowicz operator at the image point on the original soliton. -/
theorem canonicalTensorPullback_evolution [CompleteSpace E] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g p 0)
    (A : Two) (hA : BryantBlueprint.SteadyStabilityEquation g p A) (t : ℝ) (ht : 0 < t)
    (x : M) {n : ℕ} (b : Module.Basis (Fin n) ℝ
      (TangentSpace I (canonicalFlowDiffeomorph g p 0 hc hs t x)))
    (hb : ∀ i j, g.inner _ (b i) (b j) = if i = j then 1 else 0) (v w : TangentSpace I x) :
    let F := canonicalFlowDiffeomorph g p 0 hc hs
    HasDerivAt (fun r => canonicalTensorPullback g p hc hs A r x (vec2 (I := I) v w))
      (frameLichnerowicz g A b (mfderiv I I (F t : M → M) x v)
        (mfderiv I I (F t : M → M) x w)) t := by
  let F := canonicalFlowDiffeomorph g p 0 hc hs
  let γ (r : ℝ) := F r x
  let V (u : TangentSpace I x) (r : ℝ) : TangentSpace I (γ r) := mfderiv I I (F r : M → M) x u
  have htime (r) : r ∈ canonicalTimeDomain 0 := by rw [canonicalTimeDomain_zero_eq_univ]; trivial
  have hF : ContMDiff Q I ∞ (fun q : ℝ × M => F q.1 q.2) := by
    rintro ⟨r, y⟩
    simpa only [F, canonicalFlowDiffeomorph_apply, canonicalFlowParameter_of_zero] using
      canonicalFlowMap_contMDiffAt g p 0 hc hs (htime r) y
  have hode (r : ℝ) (y : M) : HasMFDerivAt RT I (fun s => F s y) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g p (F r y))) := by
    have hh := canonicalFlowDiffeomorph_hasMFDerivAt g p 0 hc hs (htime r) y
    have hpar : canonicalFlowParameter 0 = id := funext (fun _ => canonicalFlowParameter_of_zero)
    rw [hpar, show (1 / (1 - 0 * r) : ℝ) = 1 by ring] at hh
    apply hh.congr_mfderiv
    change (1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ) • gradFun g p (F r y)) = _
    rw [one_smul]
  let X := gradG g p
  let T := t + 1
  have htT : t ∈ Ioo 0 T := ⟨ht, by dsimp [T]; linarith⟩
  have hvar (u) : covDerivAlong g γ (V u) t = (LeviCivita g) X (γ t) (V u t) := by
    have h := flow_cov_variation g (fun _ => -X) T F (fun y r _ => by
      have hneg : -(-X) (F r y) = gradFun g p (F r y) := neg_neg _
      rw [hneg]
      exact (hode r y).hasMFDerivWithinAt) hF.contMDiffOn t htT x u
    exact h.trans (by
      change -((LeviCivita g) (fun y => -(X y)) (γ t) (V u t)) = _
      have hneg : (fun y => -(X y)) = (-1 : ℝ) • (fun y => X y) := by
        funext y
        exact (neg_one_smul ℝ (X y)).symm
      rw [hneg, (LeviCivita g).isCovariantDerivativeOnUniv.smul_const _
        ((X.contMDiff (γ t)).mdifferentiableAt (by simp))]
      change -((-1 : ℝ) • ((LeviCivita g) X (γ t) (V u t))) = _
      rw [neg_one_smul, neg_neg])
  let Z : Fin 2 → (r : ℝ) → TangentSpace I (γ r) := ![V v, V w]
  have hdiff (i : Fin 2) : DifferentiableAt ℝ (chartRepAt γ (Z i) t) t := by
    fin_cases i
    · exact flow_pushforward_diff F hF x v t
    · exact flow_pushforward_diff F hF x w t
  have hd := tensor_eval_deriv g A γ Z t (hode t x).mdifferentiableAt hdiff
  have hZ (r) : (fun i => Z i r) = vec2 (I := I) (V v r) (V w r) := by
    funext i
    fin_cases i <;> rfl
  have hspeed : mfderiv RT I γ t 1 = gradFun g p (γ t) := by
    rw [show mfderiv RT I γ t = _ from (hode t x).mfderiv]
    change (1 : ℝ) • gradFun g p (γ t) = _
    exact one_smul ..
  simp only [hZ, Fin.sum_univ_two] at hd
  have h₀ : Function.update (vec2 (I := I) (V v t) (V w t)) 0 (covDerivAlong g γ (Z 0) t) =
      vec2 (I := I) ((LeviCivita g) X (γ t) (V v t)) (V w t) := by
    rw [show covDerivAlong g γ (Z 0) t = _ from hvar v]
    funext i
    fin_cases i <;> rfl
  have h₁ : Function.update (vec2 (I := I) (V v t) (V w t)) 1 (covDerivAlong g γ (Z 1) t) =
      vec2 (I := I) (V v t) ((LeviCivita g) X (γ t) (V w t)) := by
    rw [show covDerivAlong g γ (Z 1) t = _ from hvar w]
    funext i
    fin_cases i <;> rfl
  rw [h₀, h₁, ← add_assoc] at hd
  have heq := steady_lie_equals_lichnerowicz hs hA (γ t) b hb (V v t) (V w t)
  rw [show totalNabla0SFun 2 (LeviCivita g) A (γ t) = covStep g 2 A (γ t) from rfl] at hd
  let qdir (D : TangentSpace I (γ t)) :=
    covStep g 2 A (γ t) (Fin.cons D (vec2 (I := I) (V v t) (V w t)))
  have hslot : qdir (mfderiv RT I γ t 1) = qdir (gradFun g p (γ t)) := congrArg qdir hspeed
  change HasDerivAt _ (qdir (mfderiv RT I γ t 1) + _ + _) t at hd
  rw [hslot] at hd
  have hLie : qdir (gradFun g p (γ t)) + _ + _ = frameLichnerowicz g A b (V v t) (V w t) := heq
  rw [hLie] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with r
  exact pullbackTensor02FieldCross_apply (F r) A x (vec2 (I := I) v w) |>.trans (by
    apply congrArg (fun vs => A (γ r) vs)
    funext i
    fin_cases i <;> rfl)

end BryantLaw
