/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.OriginalNormalFrameAlgebra

/-! # Joint original normal coordinates from a genuine original exponential inverse -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold BigOperators InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace RicciFlow.Geometry.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Smooth original tangent vectors from genuine Euclidean frame coefficients. -/
theorem originalNormalVector_contMDiffOn
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (e : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    {A : Set (ℝ × M)}
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) A) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I.tangent ∞
      (fun q : (ℝ × M) × F => (⟨q.1.2, originalNormalVector b e q.1 q.2⟩ : TangentBundle I M))
      (A ×ˢ univ) := by
  have hb : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I ∞
      (fun q : (ℝ × M) × F => q.1.2) (A ×ˢ univ) := contMDiff_fst.snd.contMDiffOn
  apply hb.sum_bundle (Finset.univ : Finset (Fin (Module.finrank ℝ F)))
  intro i _
  have hc : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × F => ⟪b i, q.2⟫_ℝ) :=
    (innerSL ℝ (b i)).contDiff.contMDiff.comp contMDiff_snd
  exact hc.contMDiffOn.smul_bundle ((he i).comp contMDiff_fst.contMDiffOn (fun _ h => h.1))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Smooth actual metric coordinates on the original tangent bundle. -/
theorem originalNormalCoordinates_contMDiffOn
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (e : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {A : Set (ℝ × M)}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) A)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) A) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, F) ∞
      (fun q : ℝ × TangentBundle I M =>
        originalNormalCoordinates b e g (q.1, q.2.proj) q.2.snd)
      {q | (q.1, q.2.proj) ∈ A} := by
  have hbase : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × TangentBundle I M => (q.1, q.2.proj)) :=
    contMDiff_fst.prodMk ((contMDiff_proj (TangentSpace I)).comp contMDiff_snd)
  have hmetric := hg.comp hbase.contMDiffOn (fun _ hq => hq)
  have hi (i : Fin (Module.finrank ℝ F)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × TangentBundle I M =>
          (g q.1).inner q.2.proj (e i (q.1, q.2.proj)) q.2.snd)
        {q | (q.1, q.2.proj) ∈ A} := by
    have htotal := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
      (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
      (b := fun q : ℝ × TangentBundle I M => q.2.proj)
      (ψ := fun q => (g q.1).inner q.2.proj)
      (v := fun q => e i (q.1, q.2.proj)) (w := fun q => q.2.snd)
      hmetric ((he i).comp hbase.contMDiffOn (fun _ hq => hq)) contMDiff_snd.contMDiffOn
    intro q hq
    have h := htotal q hq
    rw [contMDiffWithinAt_totalSpace] at h
    exact h.2
  exact contMDiffOn_finsetSum fun i _ => (hi i).smul (contMDiffOn_const (c := b i))

/-- An actual retained-base exponential graph and smooth full frame produce a
joint normal-coordinate partial diffeomorphism on the whole common fiber ball.
The inverse uses the actual graph inverse and explicit metric frame coefficients. -/
theorem exists_original_joint_normal_frame_diffeomorph (eModel : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {A V : Set (ℝ × M)} (hA : IsOpen A) (hAV : A ⊆ V)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) A)
    (e : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) A)
    (horth : ∀ p ∈ A, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (r : ℝ)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd))) :
    ∃ Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × F) (ℝ × (M × M)) ∞,
      Ψ.source = A ×ˢ Metric.ball 0 r ∧
      Ψ.target = {q | q ∈ Φ.target ∧ (q.1, q.2.1) ∈ A} ∧
      Ψ.toFun = (fun q : (ℝ × M) × F =>
        (q.1.1, q.1.2, expMap (g q.1.1) q.1.2 (originalNormalVector b e q.1 q.2))) ∧
      Ψ.invFun = (fun q : ℝ × (M × M) =>
        let z := Φ.invFun q
        ((z.1, z.2.proj), originalNormalCoordinates b e g (z.1, z.2.proj) z.2.snd)) := by
  let forwardFrame : (ℝ × M) × F → ℝ × TangentBundle I M :=
    fun q => (q.1.1, ⟨q.1.2, originalNormalVector b e q.1 q.2⟩)
  let H : ℝ × TangentBundle I M → (ℝ × M) × F :=
    fun z => ((z.1, z.2.proj), originalNormalCoordinates b e g (z.1, z.2.proj) z.2.snd)
  let Y : (ℝ × M) × F → ℝ × (M × M) :=
    fun q => (q.1.1, q.1.2, expMap (g q.1.1) q.1.2 (originalNormalVector b e q.1 q.2))
  let Z : ℝ × (M × M) → (ℝ × M) × F := H ∘ Φ.invFun
  let S : Set ((ℝ × M) × F) := A ×ˢ Metric.ball 0 r
  let T : Set (ℝ × (M × M)) := {q | q ∈ Φ.target ∧ (q.1, q.2.1) ∈ A}
  have hforward (q : (ℝ × M) × F) : Φ.toFun (forwardFrame q) = Y q := by rw [hF]
  have hbase (q : ℝ × (M × M)) (hq : q ∈ Φ.target) :
      ((Φ.invFun q).1, (Φ.invFun q).2.proj) = (q.1, q.2.1) := by
    have h := Φ.right_inv hq
    change Φ.toFun (Φ.invFun q) = q at h
    rw [hF] at h
    exact congrArg (fun z : ℝ × (M × M) => (z.1, z.2.1)) h
  have hHF (q : (ℝ × M) × F) (hq : q.1 ∈ A) : H (forwardFrame q) = q := by
    apply Prod.ext
    · rfl
    · exact originalNormalCoordinates_vector b e g q.1 (horth q.1 hq) q.2
  have hFH (z : ℝ × TangentBundle I M) (hz : (z.1, z.2.proj) ∈ A) : forwardFrame (H z) = z := by
    apply Prod.ext
    · rfl
    · apply TotalSpace.ext
      · rfl
      · exact heq_of_eq
          (originalNormalVector_coordinates eModel b e g (z.1, z.2.proj) (horth _ hz) z.2.snd)
  have hFS : MapsTo forwardFrame S Φ.source := by
    intro q hq
    rw [hsrc]
    refine ⟨hAV hq.1, ?_⟩
    change Real.sqrt ((g q.1.1).inner q.1.2 (originalNormalVector b e q.1 q.2)
      (originalNormalVector b e q.1 q.2)) < r
    rw [originalNormalVector_inner b e g q.1 (horth _ hq.1), real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
    simpa only [Metric.mem_ball, dist_zero_right] using hq.2
  have hYS : MapsTo Y S T := by
    intro q hq
    refine ⟨?_, hq.1⟩
    rw [← hforward]
    exact Φ.map_source (hFS hq)
  have hZT : MapsTo Z T S := by
    intro q hq
    have hz := Φ.map_target hq.1
    have hb : ((Φ.invFun q).1, (Φ.invFun q).2.proj) ∈ A := by
      rw [hbase q hq.1]
      exact hq.2
    refine ⟨hb, ?_⟩
    rw [hsrc] at hz
    have hi := originalNormalVector_inner b e g ((Φ.invFun q).1, (Φ.invFun q).2.proj) (horth _ hb)
      (Z q).2 (Z q).2
    have hinv := originalNormalVector_coordinates eModel b e g ((Φ.invFun q).1, (Φ.invFun q).2.proj)
      (horth _ hb) (Φ.invFun q).2.snd
    change originalNormalVector b e ((Φ.invFun q).1, (Φ.invFun q).2.proj) (Z q).2 =
      (Φ.invFun q).2.snd at hinv
    rw [hinv, real_inner_self_eq_norm_sq] at hi
    rw [Metric.mem_ball, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (Z q).2), ← hi]
    exact hz.2
  have hleft (q : (ℝ × M) × F) (hq : q ∈ S) : Z (Y q) = q := by
    change H (Φ.invFun (Y q)) = q
    have hi : Φ.invFun (Φ.toFun (forwardFrame q)) = forwardFrame q := Φ.left_inv (hFS hq)
    rw [← hforward q, hi]
    exact hHF q hq.1
  have hright (q : ℝ × (M × M)) (hq : q ∈ T) : Y (Z q) = q := by
    rw [← hforward]
    have hb : ((Φ.invFun q).1, (Φ.invFun q).2.proj) ∈ A := by
      rw [hbase q hq.1]
      exact hq.2
    change Φ.toFun (forwardFrame (H (Φ.invFun q))) = q
    rw [hFH _ hb]
    exact Φ.right_inv hq.1
  have hFs : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F))
      (𝓘(ℝ, ℝ).prod I.tangent) ∞ forwardFrame S :=
    ((contMDiff_fst.fst.contMDiffOn).prodMk (originalNormalVector_contMDiffOn b e he)).mono
      (prod_mono_right (subset_univ _))
  have hYs : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ Y S :=
    (Φ.contMDiffOn_toFun.comp hFs hFS).congr (fun q _ => (hforward q).symm)
  have hHs : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞ H {q | (q.1, q.2.proj) ∈ A} :=
    (contMDiff_fst.prodMk ((contMDiff_proj (TangentSpace I)).comp contMDiff_snd)).contMDiffOn.prodMk
      (originalNormalCoordinates_contMDiffOn b e g hg he)
  have hZs : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I))
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞ Z T := by
    apply hHs.comp (Φ.contMDiffOn_invFun.mono (fun _ hq => hq.1))
    intro q hq
    change ((Φ.invFun q).1, (Φ.invFun q).2.proj) ∈ A
    rw [hbase q hq.1]
    exact hq.2
  let Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × F) (ℝ × (M × M)) ∞ :=
    { toFun := Y, invFun := Z, source := S, target := T,
      map_source' := hYS, map_target' := hZT, left_inv' := hleft, right_inv' := hright,
      open_source := hA.prod Metric.isOpen_ball,
      open_target := Φ.open_target.inter (hA.preimage (continuous_fst.prodMk continuous_snd.fst)),
      contMDiffOn_toFun := hYs, contMDiffOn_invFun := hZs }
  exact ⟨Ψ, rfl, rfl, rfl, rfl⟩

end RicciFlow.Geometry.Exponential
