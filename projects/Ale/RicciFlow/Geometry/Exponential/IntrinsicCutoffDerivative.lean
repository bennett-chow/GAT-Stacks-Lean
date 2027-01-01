/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicCutoffCoframe
import RicciFlow.Geometry.Metric.InverseBranchFrameDerivative
import RicciFlow.Geometry.Metric.InverseBranchCutoff

/-! # Derivative bound for the same actual cutoff branch coframes

The local right inverse and literal projected frame identity identify the
actual Levi-Civita derivative. The lower pullback metric controls its inverse
differential. All norms in the conclusion use the original metric explicitly.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
  (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)


namespace IntrinsicCutoffChart
variable {g hEnorm p}
variable {r c : ℝ} {q : M} (C : IntrinsicCutoffChart g hEnorm p r c q) (hrR : r ≤ R)

/-- Every retained actual branch frame satisfies the radial derivative estimate
in any metric-contracting tangent parametrization. The factor two comes from
the proved inverse differential bound, and the source point lies in ball `r`. -/
theorem sqrt_inner_covariantDerivative_coframe_le
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    {K : ℝ} (hK : 0 ≤ K)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hlower : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v)
    (i : C.branches) {x : M} (hx : x ∈ C.domain)
    (T : E →L[ℝ] TangentSpace I x)
    (hT : ∀ v : E, g.inner x (T v) (T v) ≤ ‖v‖^2) (v w : E) :
    let Z := (LeviCivita g)
      (fun y => (C.coframe hloc G e ho hmetric hrR i y).symm w) x (T v)
    Real.sqrt (g.inner x Z Z) ≤ 36 * K * r * ‖v‖ * ‖w‖ := by
  let b : M → E := fun y => ((C.inverseChart i).symm y : E)
  have hb : ContMDiffOn I 𝓘(ℝ, E) ∞ b C.domain := (C.branch_data i i.property).2.2
  have hbR (y : M) : b y ∈ Metric.ball (0 : E) R :=
    Metric.ball_subset_ball hrR ((C.inverseChart i).symm y).property
  have hright : EqOn (intrinsicFramedExp g hEnorm p ∘ b) id C.domain :=
    fun _ hy => C.point_image i hy
  have hm (y : E) (hy : y ∈ Metric.ball (0 : E) R)
      (v w : TangentSpace 𝓘(ℝ, E) y) :
      G.inner y v w = g.inner (intrinsicFramedExp g hEnorm p y)
        (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y v)
        (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y w) := by
    exact (hmetric y hy (show E from v) (show E from w)).trans
      (intrinsicFrameMetric_apply g hEnorm p y v w)
  have hid := inner_leviCivita_inverseBranch_eq G g C.isOpen_domain hloc hb
    (fun y _ => hbR y) hright hm
    ((he w).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contMDiffOn Metric.isOpen_ball
    ((C.contMDiffOn_coframe_symm hloc G e ho hmetric hrR he i w).of_le (by simp))
    (fun y hy => C.coframe_symm_apply hloc G e ho hmetric hrR i hy w) hx (T v)
  dsimp only
  rw [hid]
  have hbi : MDifferentiableAt I 𝓘(ℝ, E) b x :=
    ((hb x hx).contMDiffAt (C.isOpen_domain.mem_nhds hx)).mdifferentiableAt (by simp)
  have hbound : ‖(mvfderiv I b x).comp T‖ ≤ 2 :=
    norm_mvfderiv_rightInverse_comp_le_two g
      (eventuallyEq_of_mem (C.isOpen_domain.mem_nhds hx) hright)
      ((hloc ⟨b x, hbR x⟩).mdifferentiableAt (by simp)) hbi
      (fun u => (hlower (b x) (hbR x) u).trans_eq (hm (b x) (hbR x) u u)) T hT
  have hdv : ‖mvfderiv I b x (T v)‖ ≤ 2 * ‖v‖ :=
    (((mvfderiv I b x).comp T).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg v))
  have hbr : ‖b x‖ ≤ r := by
    have hh : ‖b x‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using ((C.inverseChart i).symm x).property
    exact hh.le
  have hr : 0 ≤ r := (norm_nonneg (b x)).trans hbr
  have hh := hframe (b x) (hbR x) (mvfderiv I b x (T v)) w
  change Real.sqrt (G.inner (b x)
    ((LeviCivita G) (fun y => e y w) (b x) (mfderiv I 𝓘(ℝ, E) b x (T v)))
    ((LeviCivita G) (fun y => e y w) (b x) (mfderiv I 𝓘(ℝ, E) b x (T v)))) ≤ _ at hh
  refine hh.trans ?_
  calc
    18 * K * ‖b x‖ * ‖mvfderiv I b x (T v)‖ * ‖w‖ ≤
        18 * K * r * (2 * ‖v‖) * ‖w‖ := by gcongr
    _ = _ := by ring

/-- The same derivative bound survives the locally constant finite-group
correction. This uses the actual corrected sample and the same retained branch. -/
theorem sqrt_inner_covariantDerivative_corrected_coframe_le
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    {K : ℝ} (hK : 0 ≤ K)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hlower : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v)
    (i : C.branches) (J : Subgroup (E ≃ₗᵢ[ℝ] E)) (L : M → J)
    (hL : IsLocallyConstant (fun x : C.domain => L x))
    {x : M} (hx : x ∈ C.domain) (T : E →L[ℝ] TangentSpace I x)
    (hT : ∀ v : E, g.inner x (T v) (T v) ≤ ‖v‖^2) (v w : E) :
    let Z := (LeviCivita g) (fun y =>
      ((C.coframe hloc G e ho hmetric hrR i y).trans (L y : E ≃ₗᵢ[ℝ] E)).symm w) x (T v)
    Real.sqrt (g.inner x Z Z) ≤ 36 * K * r * ‖v‖ * ‖w‖ := by
  have hl : ∀ᶠ y in 𝓝 x, L y = L x := by
    have hh : ∀ᶠ y in 𝓝[C.domain] x, L y = L x := by
      rw [nhdsWithin_eq_map_subtype_coe hx]
      exact hL.eventually_eq ⟨x, hx⟩
    simpa only [nhdsWithin_eq_nhds.mpr (C.isOpen_domain.mem_nhds hx)] using hh
  let W (y : M) := (C.coframe hloc G e ho hmetric hrR i y).symm
    ((L x : E ≃ₗᵢ[ℝ] E).symm w)
  let Z (y : M) :=
    ((C.coframe hloc G e ho hmetric hrR i y).trans (L y : E ≃ₗᵢ[ℝ] E)).symm w
  have hZW : Z =ᶠ[𝓝 x] W := by
    filter_upwards [hl] with y hy
    simp only [Z, W, hy, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
    rfl
  have hW : MDifferentiableAt I I.tangent (T% W) x :=
    ((C.contMDiffOn_coframe_symm hloc G e ho hmetric hrR he i
      ((L x : E ≃ₗᵢ[ℝ] E).symm w) x hx).contMDiffAt
        (C.isOpen_domain.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZ : MDifferentiableAt I I.tangent (T% Z) x :=
    hW.congr_of_eventuallyEq (hZW.mono fun y hy => congrArg (TotalSpace.mk y) hy)
  have hd := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hZ hW univ_mem hZW
  dsimp only
  change Real.sqrt (g.inner x ((LeviCivita g) Z x (T v))
    ((LeviCivita g) Z x (T v))) ≤ _
  rw [hd]
  simpa only [W, LinearIsometryEquiv.norm_map] using
    C.sqrt_inner_covariantDerivative_coframe_le hloc G e ho hmetric hrR
      he hK hframe hlower i hx T hT v ((L x : E ≃ₗᵢ[ℝ] E).symm w)

end IntrinsicCutoffChart
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
