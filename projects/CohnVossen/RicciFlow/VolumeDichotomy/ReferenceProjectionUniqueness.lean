/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.IntrinsicProjectionCoordinates
import RicciFlow.VolumeDichotomy.IntrinsicRankOneDerivatives

/-! Intrinsic uniqueness of the reference top projection in dimension four,
and independence of its first covariant jet from its smooth representative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem normal_frame_orthonormal
    (g : SmoothRiemannianMetric I M) (v : SmoothTangentField (I := I) (M := M))
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (h : HorizontalOrthonormalFrameAt g v Y x) :
    ∀ i j : Fin 4, g.inner x (normalHorizontalFrame v Y i x)
      (normalHorizontalFrame v Y j x) = if i = j then 1 else 0 := by
  have hv (i : Fin 3) : g.inner x (v x) (Y i x) = 0 :=
    (g.symm x _ _).trans (h.2.1 i)
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact h.1
    · have h0 : (0 : Fin 4) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simpa only [normalHorizontalFrame, Fin.cons_zero, Fin.cons_succ,
        h0, ite_false] using hv j
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [normalHorizontalFrame, Fin.cons_zero, Fin.cons_succ,
        Fin.succ_ne_zero, ite_false] using h.2.1 i
    · simpa only [normalHorizontalFrame, Fin.cons_succ, Fin.succ_inj] using h.2.2 i j

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem unscaled_inner_eq
    (g : SmoothRiemannianMetric I M) (q : ℝ) (hq : 0 < q)
    (x : M) (u w : TangentSpace I x) :
    g.inner x (Real.sqrt q • u) (Real.sqrt q • w) = (scaleMetric q hq g).inner x u w := by
  calc
    _ = (Real.sqrt q)^2 * g.inner x u w := by
      simp only [map_smul,smul_apply,smul_eq_mul]
      ring
    _ = q * g.inner x u w := by rw [Real.sq_sqrt hq.le]
    _ = _ := (scaleMetric_inner q hq g x u w).symm

/-- Every adapted-frame representation gives the same actual tensor germ.
Dimension four is essential: four orthonormal vectors must span the tangent space. -/
theorem IsReferenceTopProjectionGerm.unique
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (q : ℝ) (hq : 0 < q) (x : M) (hdim : Module.finrank ℝ E = 4)
    {P Q : Tensor0SField (I := I) (M := M) ∞ 2}
    (hP : IsReferenceTopProjectionGerm g f q hq x P)
    (hQ : IsReferenceTopProjectionGerm g f q hq x Q) :
    ∀ᶠ y in 𝓝 x, P y = Q y := by
  obtain ⟨v,Y,hv⟩ := hP
  obtain ⟨w,Z,hw⟩ := hQ
  filter_upwards [hv,hw] with y hy hz
  obtain ⟨hnv,hY,_,hPeval⟩ := hy
  obtain ⟨hnw,hZ,_,hQeval⟩ := hz
  let b : Fin 4 → TangentSpace I y := fun i =>
    Real.sqrt q • normalHorizontalFrame v Y i y
  let c : Fin 4 → TangentSpace I y := fun i =>
    Real.sqrt q • normalHorizontalFrame w Z i y
  have hb (i j : Fin 4) : g.inner y (b i) (b j) = if i = j then 1 else 0 := by
    rw [show g.inner y (b i) (b j) = (scaleMetric q hq g).inner y
      (normalHorizontalFrame v Y i y) (normalHorizontalFrame v Y j y) from
        unscaled_inner_eq g q hq y _ _]
    exact normal_frame_orthonormal _ v Y y hY i j
  have hc (i j : Fin 4) : g.inner y (c i) (c j) = if i = j then 1 else 0 := by
    rw [show g.inner y (c i) (c j) = (scaleMetric q hq g).inner y
      (normalHorizontalFrame w Z i y) (normalHorizontalFrame w Z j y) from
        unscaled_inner_eq g q hq y _ _]
    exact normal_frame_orthonormal _ w Z y hZ i j
  have hn : b 0 = c 0 := congrArg (fun u : TangentSpace I y => Real.sqrt q • u)
    (hnv.trans hnw.symm)
  apply ContinuousMultilinearMap.ext
  intro U
  have hU : U = ![U 0,U 1] := by funext i; fin_cases i <;> rfl
  rw [hU,hPeval,hQeval]
  exact horizontalHodge_top_projection_pairing_eq_of_orthonormal_four
    g y hdim b c hb hc hn (U 0) (U 1)

section CovariantJet

omit [I.Boundaryless] in
/-- Covariant differentiation of actual smooth tensors depends only on their
local germs. This is proved directly from the native chart formula. -/
theorem metricNabla0S_eq_of_tensor_germ {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (P Q : Tensor0SField (I := I) (M := M) ∞ s) (x : M)
    (h : ∀ᶠ y in 𝓝 x, P y = Q y) : metricNabla0S g P x = metricNabla0S g Q x := by
  have hx := h.self_of_nhds
  have he : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have ht : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa only [he] using (continuousAt_extChartAt_symm (I := I) x).tendsto
  have hchart : tensor0SModelInChart s x (fun y => P y) =ᶠ[𝓝 (extChartAt I x x)]
      tensor0SModelInChart s x (fun y => Q y) := by
    filter_upwards [ht.eventually h] with z hz
    dsimp only [tensor0SModelInChart]
    rw [hz]
  have hd := hchart.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := range I)
  rw [metricNabla0S_apply,metricNabla0S_apply]
  unfold totalNabla0SFun
  rw [hd,hx]

/-- The actual first covariant jet of the top projector is independent of
its adapted frame and its smooth extension away from the reference point. -/
theorem IsReferenceTopProjectionGerm.metricNabla_eq
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (q : ℝ) (hq : 0 < q) (x : M) (hdim : Module.finrank ℝ E = 4)
    {P Q : Tensor0SField (I := I) (M := M) ∞ 2}
    (hP : IsReferenceTopProjectionGerm g f q hq x P)
    (hQ : IsReferenceTopProjectionGerm g f q hq x Q) :
    metricNabla0S g P x = metricNabla0S g Q x :=
  metricNabla0S_eq_of_tensor_germ g P Q x
    (IsReferenceTopProjectionGerm.unique g f q hq x hdim hP hQ)

/-- The normalized projection derivative decays for every actual smooth
representative, with no choice of orientation or frame made by the caller. -/
theorem IntrinsicRankOneDerivativeDecay.representative_derivative_tendsto_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {p : ℕ → ScalarSectionalFrame g f} (hdecay : IntrinsicRankOneDerivativeDecay p)
    (P : ℕ → Tensor0SField (I := I) (M := M) ∞ 2)
    (hP : ∀ᶠ n in atTop, IsReferenceTopProjectionGerm g f (metricScalarAt g (p n).center)
      (p n).scalar_pos (p n).center (P n)) :
    Tendsto (fun n => Real.sqrt (normSq0S g (p n).center 3
      (metricNabla0S g (P n) (p n).center)) / Real.sqrt (metricScalarAt g (p n).center))
      atTop (𝓝 0) := by
  have hdim : Module.finrank ℝ E = 4 := by
    change Module.finrank ℝ (TangentSpace I (p 0).center) = 4
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (p 0).basis
  obtain ⟨_,Q,hQ,hlim⟩ := hdecay
  apply hlim.congr'
  filter_upwards [hP,hQ] with n hnP hnQ
  rw [IsReferenceTopProjectionGerm.metricNabla_eq g f _ (p n).scalar_pos (p n).center
    hdim hnQ hnP]
end CovariantJet
end RicciFlow.VolumeDichotomy
