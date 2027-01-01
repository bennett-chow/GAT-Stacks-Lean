/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalDensity

/-!
# Joint inverse coordinates in an actual smooth normal frame

The inverse is the actual exponential-graph inverse followed by explicit
metric frame coordinates. Its time and pole are retained. No selection of
separately smooth slice inverses is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold BigOperators InnerProductSpace
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual inverse frame coefficients, obtained by metric evaluation. -/
def orthonormalFrameCoordinates
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (w : TangentSpace I p.2) : E :=
  ∑ i, (g p.1).inner p.2 (e i p) w • b i

omit [FiniteDimensional ℝ E] in
/-- Actual metric coordinates undo the full orthonormal frame map. -/
theorem orthonormalFrameCoordinates_vector
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0) (v : E) :
    orthonormalFrameCoordinates b e g p (orthonormalFrameVector b e p v) = v := by
  simp only [orthonormalFrameCoordinates, orthonormalFrameVector, map_sum, map_smul,
    smul_eq_mul, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact b.sum_repr' v

/-- The full frame map reconstructs every actual tangent vector from its metric coordinates. -/
theorem orthonormalFrameVector_coordinates
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (w : TangentSpace I p.2) :
    orthonormalFrameVector b e p (orthonormalFrameCoordinates b e g p w) = w := by
  let L : E →L[ℝ] E := ∑ i, (innerSL ℝ (b i)).smulRight (show E from e i p)
  have hL (v : E) : L v = (orthonormalFrameVector b e p v : E) := by
    simp only [L, sum_apply, orthonormalFrameVector]
    rfl
  have hi : Function.Injective L := by
    intro v u hvu
    have h := congrArg (orthonormalFrameCoordinates b e g p) hvu
    simpa only [hL, orthonormalFrameCoordinates_vector b e g p he] using h
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap) hi (show E from w)
  change L v = (w : E) at hv
  rw [hL] at hv
  rw [← hv, orthonormalFrameCoordinates_vector b e g p he]

omit [FiniteDimensional ℝ E] in
/-- The actual full frame map is an isometry for the explicitly supplied metric. -/
theorem orthonormalFrameVector_inner
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (v w : E) :
    (g p.1).inner p.2 (orthonormalFrameVector b e p v) (orthonormalFrameVector b e p w) =
      ⟪v, w⟫_ℝ := by
  simp only [orthonormalFrameVector, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, he, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [real_inner_comm v, mul_comm] using b.sum_inner_mul_inner v w

omit [FiniteDimensional ℝ E] in
private theorem vector_smooth
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    {A : Set (ℝ × M)}
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) A) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I.tangent ∞
      (fun q : (ℝ × M) × E => (⟨q.1.2, orthonormalFrameVector b e q.1 q.2⟩ : TangentBundle I M))
      (A ×ˢ univ) := by
  have hb : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
      (fun q : (ℝ × M) × E => q.1.2) (A ×ˢ univ) := contMDiff_fst.snd.contMDiffOn
  apply hb.sum_bundle (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
  intro i _
  have hc : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × E => ⟪b i, q.2⟫_ℝ) :=
    (innerSL ℝ (b i)).contDiff.contMDiff.comp contMDiff_snd
  exact hc.contMDiffOn.smul_bundle ((he i).comp contMDiff_fst.contMDiffOn (fun _ h => h.1))

omit [FiniteDimensional ℝ E] in
private theorem coordinates_smooth
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {A : Set (ℝ × M)}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) A)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) A) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, E) ∞
      (fun q : ℝ × TangentBundle I M =>
        orthonormalFrameCoordinates b e g (q.1, q.2.proj) q.2.snd)
      {q | (q.1, q.2.proj) ∈ A} := by
  have hbase : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × TangentBundle I M => (q.1, q.2.proj)) :=
    contMDiff_fst.prodMk ((contMDiff_proj (TangentSpace I)).comp contMDiff_snd)
  have hmetric := hg.comp hbase.contMDiffOn (fun _ hq => hq)
  have hi (i : Fin (Module.finrank ℝ E)) :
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
theorem exists_joint_normal_frame_diffeomorph
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {A V : Set (ℝ × M)} (hA : IsOpen A) (hAV : A ⊆ V)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) A)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) A)
    (horth : ∀ p ∈ A, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (r : ℝ)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd))) :
    ∃ Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞,
      Ψ.source = A ×ˢ Metric.ball 0 r ∧
      Ψ.target = {q | q ∈ Φ.target ∧ (q.1, q.2.1) ∈ A} ∧
      Ψ.toFun = (fun q : (ℝ × M) × E =>
        (q.1.1, q.1.2, expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))) ∧
      Ψ.invFun = (fun q : ℝ × (M × M) =>
        let z := Φ.invFun q
        ((z.1, z.2.proj), orthonormalFrameCoordinates b e g (z.1, z.2.proj) z.2.snd)) := by
  let F : (ℝ × M) × E → ℝ × TangentBundle I M :=
    fun q => (q.1.1, ⟨q.1.2, orthonormalFrameVector b e q.1 q.2⟩)
  let H : ℝ × TangentBundle I M → (ℝ × M) × E :=
    fun z => ((z.1, z.2.proj), orthonormalFrameCoordinates b e g (z.1, z.2.proj) z.2.snd)
  let Y : (ℝ × M) × E → ℝ × (M × M) :=
    fun q => (q.1.1, q.1.2, expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
  let Z : ℝ × (M × M) → (ℝ × M) × E := H ∘ Φ.invFun
  let S : Set ((ℝ × M) × E) := A ×ˢ Metric.ball 0 r
  let T : Set (ℝ × (M × M)) := {q | q ∈ Φ.target ∧ (q.1, q.2.1) ∈ A}
  have hforward (q : (ℝ × M) × E) : Φ.toFun (F q) = Y q := by rw [hF]
  have hbase (q : ℝ × (M × M)) (hq : q ∈ Φ.target) :
      ((Φ.invFun q).1, (Φ.invFun q).2.proj) = (q.1, q.2.1) := by
    have h := Φ.right_inv hq
    change Φ.toFun (Φ.invFun q) = q at h
    rw [hF] at h
    exact congrArg (fun z : ℝ × (M × M) => (z.1, z.2.1)) h
  have hHF (q : (ℝ × M) × E) (hq : q.1 ∈ A) : H (F q) = q := by
    apply Prod.ext
    · rfl
    · exact orthonormalFrameCoordinates_vector b e g q.1 (horth q.1 hq) q.2
  have hFH (z : ℝ × TangentBundle I M) (hz : (z.1, z.2.proj) ∈ A) : F (H z) = z := by
    apply Prod.ext
    · rfl
    · apply TotalSpace.ext
      · rfl
      · exact heq_of_eq
          (orthonormalFrameVector_coordinates b e g (z.1, z.2.proj) (horth _ hz) z.2.snd)
  have hFS : MapsTo F S Φ.source := by
    intro q hq
    rw [hsrc]
    refine ⟨hAV hq.1, ?_⟩
    change Real.sqrt ((g q.1.1).inner q.1.2 (orthonormalFrameVector b e q.1 q.2)
      (orthonormalFrameVector b e q.1 q.2)) < r
    rw [orthonormalFrameVector_inner b e g q.1 (horth _ hq.1), real_inner_self_eq_norm_sq,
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
    have hi := orthonormalFrameVector_inner b e g ((Φ.invFun q).1, (Φ.invFun q).2.proj) (horth _ hb)
      (Z q).2 (Z q).2
    have hinv := orthonormalFrameVector_coordinates b e g ((Φ.invFun q).1, (Φ.invFun q).2.proj)
      (horth _ hb) (Φ.invFun q).2.snd
    change orthonormalFrameVector b e ((Φ.invFun q).1, (Φ.invFun q).2.proj) (Z q).2 =
      (Φ.invFun q).2.snd at hinv
    rw [hinv, real_inner_self_eq_norm_sq] at hi
    rw [Metric.mem_ball, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (Z q).2), ← hi]
    exact hz.2
  have hleft (q : (ℝ × M) × E) (hq : q ∈ S) : Z (Y q) = q := by
    change H (Φ.invFun (Y q)) = q
    have hi : Φ.invFun (Φ.toFun (F q)) = F q := Φ.left_inv (hFS hq)
    rw [← hforward q, hi]
    exact hHF q hq.1
  have hright (q : ℝ × (M × M)) (hq : q ∈ T) : Y (Z q) = q := by
    rw [← hforward]
    have hb : ((Φ.invFun q).1, (Φ.invFun q).2.proj) ∈ A := by
      rw [hbase q hq.1]
      exact hq.2
    change Φ.toFun (F (H (Φ.invFun q))) = q
    rw [hFH _ hb]
    exact Φ.right_inv hq.1
  have hFs : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod I.tangent) ∞ F S :=
    ((contMDiff_fst.fst.contMDiffOn).prodMk (vector_smooth b e he)).mono
      (prod_mono_right (subset_univ _))
  have hYs : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ Y S :=
    (Φ.contMDiffOn_toFun.comp hFs hFS).congr (fun q _ => (hforward q).symm)
  have hHs : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) ∞ H {q | (q.1, q.2.proj) ∈ A} :=
    (contMDiff_fst.prodMk ((contMDiff_proj (TangentSpace I)).comp contMDiff_snd)).contMDiffOn.prodMk
      (coordinates_smooth b e g hg he)
  have hZs : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I))
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) ∞ Z T := by
    apply hHs.comp (Φ.contMDiffOn_invFun.mono (fun _ hq => hq.1))
    intro q hq
    change ((Φ.invFun q).1, (Φ.invFun q).2.proj) ∈ A
    rw [hbase q hq.1]
    exact hq.2
  let Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞ :=
    { toFun := Y, invFun := Z, source := S, target := T,
      map_source' := hYS, map_target' := hZT, left_inv' := hleft, right_inv' := hright,
      open_source := hA.prod Metric.isOpen_ball,
      open_target := Φ.open_target.inter (hA.preimage (continuous_fst.prodMk continuous_snd.fst)),
      contMDiffOn_toFun := hYs, contMDiffOn_invFun := hZs }
  exact ⟨Ψ, rfl, rfl, rfl, rfl⟩

/-- Actual normal distance data give a joint frame inverse with exact distance-ball,
retained-base and center laws. All inverse regularity is constructed. -/
theorem exists_joint_normal_frame_diffeomorph_with_distance
    [I.Boundaryless] [T2Space (TangentBundle I M)]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {A V : Set (ℝ × M)} (hA : IsOpen A) (hAV : A ⊆ V)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) A)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) A)
    (horth : ∀ p ∈ A, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (r : ℝ) (hr : 0 < r)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (htgt : Φ.target = {q | (q.1, q.2.1) ∈ V ∧
      q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r})
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd))) :
    ∃ Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞,
      Ψ.source = A ×ˢ Metric.ball 0 r ∧
      Ψ.target = {q | (q.1, q.2.1) ∈ A ∧ q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r} ∧
      Ψ.toFun = (fun q : (ℝ × M) × E =>
        (q.1.1, q.1.2, expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))) ∧
      Ψ.invFun = (fun q : ℝ × (M × M) =>
        let z := Φ.invFun q
        ((z.1, z.2.proj), orthonormalFrameCoordinates b e g (z.1, z.2.proj) z.2.snd)) ∧
      (∀ q ∈ Ψ.target, (Ψ.invFun q).1 = (q.1, q.2.1) ∧
        ‖(Ψ.invFun q).2‖ = (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal) ∧
      (∀ p ∈ A, Ψ.invFun (p.1, p.2, p.2) = (p, 0)) := by
  obtain ⟨Ψ, hS, hT, hY, hZ⟩ := exists_joint_normal_frame_diffeomorph
    b g hA hAV hg e he horth r Φ hsrc hF
  have hT' : Ψ.target = {q | (q.1, q.2.1) ∈ A ∧
      q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r} := by
    rw [hT, htgt]
    ext q
    constructor
    · intro h
      exact ⟨h.2, h.1.2⟩
    · intro h
      exact ⟨⟨hAV h.1, h.2⟩, h.1⟩
  refine ⟨Ψ, hS, hT', hY, hZ, ?_, ?_⟩
  · intro q hq
    let z := Ψ.invFun q
    have hz : z ∈ A ×ˢ Metric.ball 0 r := by
      rw [← hS]
      exact Ψ.map_target hq
    have hy : (z.1.1, z.1.2,
        expMap (g z.1.1) z.1.2 (orthonormalFrameVector b e z.1 z.2)) = q := by
      have h := Ψ.right_inv hq
      change Ψ.toFun z = q at h
      rwa [hY] at h
    have hb : z.1 = (q.1, q.2.1) :=
      congrArg (fun p : ℝ × (M × M) => (p.1, p.2.1)) hy
    refine ⟨hb, ?_⟩
    have hzs : (z.1.1, (⟨z.1.2, orthonormalFrameVector b e z.1 z.2⟩ : TangentBundle I M)) ∈
        Φ.source := by
      rw [hsrc]
      refine ⟨hAV hz.1, ?_⟩
      change Real.sqrt ((g z.1.1).inner z.1.2 (orthonormalFrameVector b e z.1 z.2)
        (orthonormalFrameVector b e z.1 z.2)) < r
      rw [orthonormalFrameVector_inner b e g z.1 (horth _ hz.1), real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
      simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    have hd' := hd _ hzs
    change riemannianEDistOf (g z.1.1) z.1.2
      (expMap (g z.1.1) z.1.2 (orthonormalFrameVector b e z.1 z.2)) =
      ENNReal.ofReal (Real.sqrt ((g z.1.1).inner z.1.2
        (orthonormalFrameVector b e z.1 z.2) (orthonormalFrameVector b e z.1 z.2))) at hd'
    rw [orthonormalFrameVector_inner b e g z.1 (horth _ hz.1), real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)] at hd'
    have heq := congrArg (fun p : ℝ × (M × M) =>
      (riemannianEDistOf (g p.1) p.2.1 p.2.2).toReal) hy
    rw [hd', ENNReal.toReal_ofReal (norm_nonneg _)] at heq
    exact heq
  · intro p hp
    have hpS : (p, (0 : E)) ∈ Ψ.source := by
      rw [hS]
      exact ⟨hp, by simpa only [Metric.mem_ball, dist_self] using hr⟩
    have h := Ψ.left_inv hpS
    change Ψ.invFun (Ψ.toFun (p, 0)) = (p, 0) at h
    have hz : orthonormalFrameVector b e p (0 : E) = 0 := by
      by_contra hn
      have hi := orthonormalFrameVector_inner b e g p (horth _ hp) (0 : E) 0
      have hpos := (g p.1).pos p.2 (orthonormalFrameVector b e p 0) hn
      exact (ne_of_gt hpos) (by simpa only [inner_zero_left] using hi)
    rw [hY] at h
    change Ψ.invFun (p.1, p.2, expMap (g p.1) p.2 (orthonormalFrameVector b e p 0)) = (p, 0) at h
    rw [hz, expMap_zero] at h
    exact h


end DifferentialGeometry.Geometry.Riemannian.Exponential
