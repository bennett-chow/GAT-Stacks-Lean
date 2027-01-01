/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.DiagonalExponential
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit
import HarmonicMaps.Data.Bundle.DependentLift

/-! # One smooth logarithm on the full prescribed normal window

The actual diagonal exponential is inverted on its exact open tangent domain.
Both inverse laws, the original metric length and the full radius are retained.
Source: Chow--Jiang--Naber, Chapter4, common_short_logarithm, V184.
-/
noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- One smooth raw diagonal inverse on all short pairs over the supplied open
center set. Its actual inverse vector has the original metric distance as
length and lies in the actual exponential existence domain. -/
theorem exists_rawDiagonal_partialDiffeomorph_on_normal_window
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty)
    {R : ℝ} (hR : 0 < R)
    (hinj : ∀ p ∈ U, InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : ∀ p ∈ U, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R)) :
    ∃ Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞,
      Φ.source = {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R} ∧
      Φ.target = {b | b.1 ∈ U ∧ riemannianEDistOf g b.1 b.2 < ENNReal.ofReal R} ∧
      Φ.toFun = (fun v => (v.proj, expMap (I := I) g v.proj v.snd)) ∧
      (∀ b ∈ Φ.target, (Φ.symm b).proj = b.1 ∧
        expMap (I := I) g (Φ.symm b).proj (Φ.symm b).snd = b.2 ∧
        (Φ.symm b).snd ∈ expDomain (I := I) g (Φ.symm b).proj ∧
        Real.sqrt (g.inner (Φ.symm b).proj (Φ.symm b).snd (Φ.symm b).snd) =
          (riemannianEDistOf g b.1 b.2).toReal) := by
  classical
  let S : Set (TangentBundle I M) :=
    {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R}
  let T : Set (M × M) :=
    {b | b.1 ∈ U ∧ riemannianEDistOf g b.1 b.2 < ENNReal.ofReal R}
  let D : TangentBundle I M → M × M := fun v => (v.proj, expMap g v.proj v.snd)
  have hS : IsOpen S :=
    (hU.preimage (FiberBundle.continuous_proj E (TangentSpace I))).inter
      (isOpen_lt (metricQuad_cont g).sqrt continuous_const)
  have hSne : S.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    refine ⟨⟨p, 0⟩, hp, ?_⟩
    simpa only [map_zero, Real.sqrt_zero] using hR
  have hcoord (v : TangentBundle I M) (hv : v ∈ S) :
      (normalFrame g v.proj).symm v.snd ∈ Metric.ball (0 : E) R := by
    have hn := normalFrame_sqrt g v.proj ((normalFrame g v.proj).symm v.snd)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hn
    simpa only [Metric.mem_ball, dist_zero_right, ← hn] using hv.2
  have hdom (v : TangentBundle I M) (hv : v ∈ S) :
      v.snd ∈ expDomain (I := I) g v.proj := by
    have h := exp_dom_of_inj g v.proj (hinj v.proj hv.1) (hcoord v hv)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  have hlocal : IsLocalDiffeomorphOn I.tangent (I.prod I) ∞ D S := by
    rintro ⟨v, hv⟩
    apply isLocalDiffeomorphAt_rawDiagExp_of_injective_fiber g v.proj v.snd (hdom v hv)
    let a := (normalFrame g v.proj).symm v.snd
    have hinjective : Injective (mfderiv 𝓘(ℝ, E) I (framedExpMap g v.proj) a) := by
      rw [← (hloc v.proj hv.1 ⟨a, hcoord v hv⟩).mfderivToContinuousLinearEquiv_coe
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)]
      exact ((hloc v.proj hv.1 ⟨a, hcoord v hv⟩).mfderivToContinuousLinearEquiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).injective
    have heq := mfderiv_framedExpMap g v.proj
      (exp_dom_of_inj g v.proj (hinj v.proj hv.1) (hcoord v hv))
    rw [ContinuousLinearEquiv.apply_symm_apply] at heq
    intro u w huw
    obtain ⟨u', rfl⟩ := (normalFrame g v.proj).surjective u
    obtain ⟨w', rfl⟩ := (normalFrame g v.proj).surjective w
    apply congrArg (normalFrame g v.proj)
    apply hinjective
    rw [heq]
    exact huw
  have hinjective : InjOn D S := by
    rintro ⟨p, u⟩ hpu ⟨q, v⟩ hqv h
    have hpq : p = q := congrArg Prod.fst h
    subst q
    have huv := (injOn_framedExpMap_iff g p R).mp (hinj p hpu.1)
      hpu.2 hqv.2 (congrArg Prod.snd h)
    cases huv
    rfl
  have himage : D '' S = T := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨hv.1, ?_⟩
      exact (riemannianEDistOf_expMap_le g v.proj (hdom v hv)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hv.2)
    · rintro ⟨p, q⟩ ⟨hp, hq⟩
      have hi := image_framedExpMap_ball_eq_riemannianBallOf g p hR
        (fun z hz => exp_dom_of_inj g p (hinj p hp) hz) (hloc p hp)
      have hq' : q ∈ riemannianBallOf g p R := hq
      rw [← hi] at hq'
      obtain ⟨z, hz, he⟩ := hq'
      refine ⟨⟨p, normalFrame g p z⟩, ⟨hp, ?_⟩, ?_⟩
      · rw [normalFrame_sqrt]
        simpa only [Metric.mem_ball, dist_zero_right] using hz
      · exact Prod.ext rfl he
  obtain ⟨Φ, hsrc, htgt, hΦ⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      hlocal hS hSne hinjective
  refine ⟨Φ, hsrc, htgt.trans himage, hΦ, ?_⟩
  intro b hb
  have hv : Φ.symm b ∈ S := hsrc ▸ Φ.map_target hb
  have hend : D (Φ.symm b) = b := by rw [← hΦ]; exact Φ.right_inv hb
  have hbase := congrArg Prod.fst hend
  have hexp := congrArg Prod.snd hend
  change (Φ.symm b).proj = b.1 at hbase
  change expMap g (Φ.symm b).proj (Φ.symm b).snd = b.2 at hexp
  refine ⟨hbase, hexp, hdom _ hv, ?_⟩
  have hn := norm_eq_riemannianEDist_framedExpMap g (Φ.symm b).proj
    (hinj _ hv.1) (hloc _ hv.1) (hcoord _ hv)
  have hframe := normalFrame_sqrt g (Φ.symm b).proj
    ((normalFrame g (Φ.symm b).proj).symm (Φ.symm b).snd)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hframe
  rw [← hframe] at hn
  change Real.sqrt (g.inner (Φ.symm b).proj (Φ.symm b).snd (Φ.symm b).snd) =
    (riemannianEDistOf g (Φ.symm b).proj
      (expMap g (Φ.symm b).proj
        (normalFrame g (Φ.symm b).proj ((normalFrame g (Φ.symm b).proj).symm
          (Φ.symm b).snd)))).toReal at hn
  rw [ContinuousLinearEquiv.apply_symm_apply, hexp] at hn
  exact hn.trans (congrArg (fun p => (riemannianEDistOf g p b.2).toReal) hbase)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual inverse exponential is jointly smooth on the entire prescribed
normal window, and has the original distance as its metric length. -/
theorem exists_log_family_on_normal_window
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty)
    {R : ℝ} (hR : 0 < R)
    (hinj : ∀ p ∈ U, InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : ∀ p ∈ U, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R)) :
    ∃ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (p : M) → M → TangentSpace I p),
      Φ.source = {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R} ∧
      Φ.target = {b | b.1 ∈ U ∧ riemannianEDistOf g b.1 b.2 < ENNReal.ofReal R} ∧
      Φ.toFun = (fun v => (v.proj, expMap g v.proj v.snd)) ∧
      ContMDiffOn (I.prod I) I.tangent ∞
        (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target ∧
      (∀ b ∈ Φ.target, (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b) ∧
      (∀ b ∈ Φ.target, L b.1 b.2 ∈ expDomain g b.1 ∧
        expMap g b.1 (L b.1 b.2) = b.2 ∧
        Real.sqrt (g.inner b.1 (L b.1 b.2) (L b.1 b.2)) =
          (riemannianEDistOf g b.1 b.2).toReal) ∧
      (∀ (p : M) (v : TangentSpace I p), p ∈ U →
        Real.sqrt (g.inner p v v) < R → L p (expMap g p v) = v) := by
  obtain ⟨Φ, hsrc, htgt, hΦ, hinverse⟩ :=
    exists_rawDiagonal_partialDiffeomorph_on_normal_window g hU hne hR hinj hloc
  obtain ⟨l, hl⟩ := Bundle.TotalSpace.exists_lift_eqOn_of_proj_eqOn
    (fun b : M × M => b.1) (fun b => Φ.symm b)
    (W := Φ.target) (fun b hb => (hinverse b hb).1)
  let L : (x : M) → M → TangentSpace I x := fun x y => l (x, y)
  have htotal (b : M × M) (hb : b ∈ Φ.target) :
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b := hl hb
  have hL : ContMDiffOn (I.prod I) I.tangent ∞
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target :=
    Φ.symm.contMDiffOn.congr htotal
  refine ⟨Φ, L, hsrc, htgt, hΦ, hL, htotal, ?_, ?_⟩
  · intro b hb
    have hd := (hinverse b hb).2.2.1
    have he := (hinverse b hb).2.1
    have hn := (hinverse b hb).2.2.2
    rw [← htotal b hb] at hd he hn
    exact ⟨hd, he, hn⟩
  · intro p v hp hv
    have hsource : (⟨p, v⟩ : TangentBundle I M) ∈ Φ.source := hsrc.symm ▸ ⟨hp, hv⟩
    have hforward : Φ (⟨p, v⟩ : TangentBundle I M) = (p, expMap g p v) :=
      congrFun hΦ _
    have htarget : (p, expMap g p v) ∈ Φ.target := hforward ▸ Φ.map_source hsource
    apply TotalSpace.mk_injective (F := E) p
    calc
      (⟨p, L p (expMap g p v)⟩ : TangentBundle I M) =
          Φ.symm (p, expMap g p v) := htotal _ htarget
      _ = Φ.symm (Φ (⟨p, v⟩ : TangentBundle I M)) := congrArg Φ.symm hforward.symm
      _ = (⟨p, v⟩ : TangentBundle I M) := Φ.left_inv hsource

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
