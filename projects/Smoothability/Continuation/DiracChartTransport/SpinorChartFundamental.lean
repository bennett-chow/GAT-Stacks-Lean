import Continuation.DiracChartTransport.ChartFundamental
import Continuation.DiracAlongCurve.SpinorNaturality
import Continuation.DiracAlongCurve.SpinorUniqueness
import Smoothability.Topology.TangentSpinConnectionRegularity

/-! # Smooth parallel spinor fields in an original spinor chart

The original smooth spin connection supplies the coefficient of the real fundamental
operator on the original model `Fin 4 → ℂ`. Its original chart lifts preserve the
original Hermitian pairing and commute with constant complex scalars.
-/

noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
private local instance spinorComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance spinorComplexVector :
    VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle

private theorem spinorConnectionChart_symm_complex_smul (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (z : ℂ) (w : S) :
    (s.spinorConnectionChart a).symmL ℝ x (z • w) =
      z • (s.spinorConnectionChart a).symmL ℝ x w := by
  let e := s.spinorConnectionChart a
  have h (u : S) : e.symmL ℝ x u = e.symmL ℂ x u := by
    rw [Bundle.Trivialization.symmL_apply (R := ℝ) e hx,
      Bundle.Trivialization.symmL_apply (R := ℂ) e hx]
  exact (h (z • w)).trans (((e.symmL ℂ x).map_smul z w).trans
    (congrArg (fun t : s.spinorCore.Fiber x => z • t) (h w).symm))

private theorem spinorHermitianFiber_chart_symm (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (v w : S) :
    s.spinorHermitianFiber x ((s.spinorConnectionChart a).symmL ℝ x v)
      ((s.spinorConnectionChart a).symmL ℝ x w) = spinorHermitian v w := by
  let e := s.spinorConnectionChart a
  have hpair : spinorHermitian
      (e.continuousLinearMapAt ℝ x (e.symmL ℝ x v))
      (e.continuousLinearMapAt ℝ x (e.symmL ℝ x w)) =
      s.spinorHermitianFiber x (e.symmL ℝ x v) (e.symmL ℝ x w) := by
    rw [e.continuousLinearMapAt_apply_of_mem ℝ hx,
      e.continuousLinearMapAt_apply_of_mem ℝ hx]
    exact s.spinorHermitianFiber_connectionChart a x hx _ _
  rw [e.continuousLinearMapAt_symmL hx, e.continuousLinearMapAt_symmL hx] at hpair
  exact hpair.symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [T2Space M]

/-- A smooth curve family contained in one original spinor chart has a jointly smooth
real fundamental operator with smooth inverse. The original lifted fields are parallel,
preserve the original Hermitian pairing of their initial chart vectors, and commute
with constant complex scalars. Smoothness of the original connection and finite
dimensionality of its manifold model are derived from the given tangent spin lift. -/
theorem exists_contDiffOn_spinor_chart_parallel_fundamental (a : M)
    {U : Set P} (hU : IsOpen U) {α β t₀ : ℝ} (ht₀ : t₀ ∈ Ioo α β)
    {γ : P → ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (uncurry γ) (U ×ˢ Ioo α β))
    (he : MapsTo (uncurry γ) (U ×ˢ Ioo α β) (s.smoothFrameLiftCover.cover a)) :
    ∃ Φ : P → ℝ → S →L[ℝ] S,
      ContDiffOn ℝ ∞ (uncurry Φ) (U ×ˢ Ioo α β) ∧
      (∀ p ∈ U, Φ p t₀ = ContinuousLinearMap.id ℝ S) ∧
      (∀ p ∈ U, ∀ t ∈ Ioo α β, (Φ p t).IsInvertible) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ => (Φ q.1 q.2).inverse) (U ×ˢ Ioo α β) ∧
      ContMDiffOn 𝓘(ℝ, (P × ℝ) × S) (I.prod 𝓘(ℝ, S)) ∞
        (fun q => (⟨γ q.1.1 q.1.2,
          (s.spinorConnectionChart a).symmL ℝ (γ q.1.1 q.1.2)
            (Φ q.1.1 q.1.2 q.2)⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
        ((U ×ˢ Ioo α β) ×ˢ univ) ∧
      (∀ p ∈ U, ∀ v : S, ∀ t ∈ Ioo α β,
        s.spinConnection.derivAlongWithin (γ p)
          (fun r => (s.spinorConnectionChart a).symmL ℝ (γ p r) (Φ p r v))
          (Ioo α β) t = 0) ∧
      (∀ p ∈ U, ∀ v w : S, ∀ t ∈ Ioo α β,
        s.spinorHermitianFiber (γ p t)
          ((s.spinorConnectionChart a).symmL ℝ (γ p t) (Φ p t v))
          ((s.spinorConnectionChart a).symmL ℝ (γ p t) (Φ p t w)) =
            spinorHermitian v w) ∧
      ∀ p ∈ U, ∀ z : ℂ, ∀ v : S, ∀ t ∈ Ioo α β,
        (s.spinorConnectionChart a).symmL ℝ (γ p t) (Φ p t (z • v)) =
          z • (s.spinorConnectionChart a).symmL ℝ (γ p t) (Φ p t v) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  obtain ⟨Φ, hΦ, hΦ₀, hinv, hinvs, hlift, hpar⟩ :=
    s.spinConnection.exists_contDiffOn_chart_parallel_fundamental
      s.spinConnection_contMDiff (s.spinorConnectionChart a) hU ht₀ hγ he
  let Z (p : P) (v : S) (r : ℝ) : s.spinorCore.Fiber (γ p r) :=
    (s.spinorConnectionChart a).symmL ℝ (γ p r) (Φ p r v)
  have hZd (p : P) (hp : p ∈ U) (v : S) :
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
        (fun r => (⟨γ p r, Z p v r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
        (Ioo α β) := by
    have hpath : ContDiff ℝ ∞ (fun r : ℝ => ((p, r), v)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    intro t ht
    exact ((hlift.comp hpath.contMDiff.contMDiffOn
      (fun r hr => ⟨⟨hp, hr⟩, mem_univ v⟩)) t ht).mdifferentiableWithinAt (by simp)
  have hZpar (p : P) (hp : p ∈ U) (v : S) :
      ∀ t ∈ Ioo α β, s.spinConnection.derivAlongWithin (γ p) (Z p v) (Ioo α β) t = 0 :=
    hpar p hp v
  have hinit (p : P) (hp : p ∈ U) (v : S) :
      Z p v t₀ = (s.spinorConnectionChart a).symmL ℝ (γ p t₀) v :=
    congrArg (fun u : S => (s.spinorConnectionChart a).symmL ℝ (γ p t₀) u)
      (congrArg (fun A : S →L[ℝ] S => A v) (hΦ₀ p hp))
  refine ⟨Φ, hΦ, hΦ₀, hinv, hinvs, hlift, hpar, ?_, ?_⟩
  · intro p hp v w t ht
    have hpair := s.spinorHermitianFiber_eq_of_parallel (convex_Ioo α β)
      (hZd p hp v) (hZd p hp w) (hZpar p hp v) (hZpar p hp w) ht ht₀
    rw [hinit p hp v, hinit p hp w] at hpair
    exact hpair.trans (s.spinorHermitianFiber_chart_symm a (γ p t₀)
      (he (show (p, t₀) ∈ U ×ˢ Ioo α β from ⟨hp, ht₀⟩)) v w)
  · intro p hp z v t ht
    have hWd : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
        (fun r => (⟨γ p r, z • Z p v r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
        (Ioo α β) := fun r hr =>
      s.mdifferentiableWithinAt_spinor_complex_smul_along z (hZd p hp v r hr)
    have hWp : ∀ r ∈ Ioo α β,
        s.spinConnection.derivAlongWithin (γ p) (fun r => z • Z p v r) (Ioo α β) r = 0 := by
      intro r hr
      rw [s.spinConnection_derivAlongWithin_complex_smul z (hZd p hp v r hr),
        hZpar p hp v r hr, smul_zero]
    have hi : Z p (z • v) t₀ = z • Z p v t₀ := by
      rw [hinit p hp (z • v), hinit p hp v]
      exact s.spinorConnectionChart_symm_complex_smul a (γ p t₀)
        (he (show (p, t₀) ∈ U ×ˢ Ioo α β from ⟨hp, ht₀⟩)) z v
    exact s.spinor_parallel_eq_of_initial (convex_Ioo α β)
      (hZd p hp (z • v)) hWd (hZpar p hp (z • v)) hWp ht₀ hi t ht

end Smoothability.TangentSpinLift
