import Continuation.SignatureJacobiEquation.SurfaceCoordinates

/-! The intrinsic curvature commutator along a locally smooth parametrized surface. -/
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem derivAlongWithin_comp_of_coord_germ
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (cov : CovariantDerivative I F B) {f : V → M} {Z : ∀ x, B (f x)}
    {c : ℝ → V} {t : ℝ} {w : V → F}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f (c t)) (hc : DifferentiableAt ℝ c t)
    (hw : DifferentiableAt ℝ w (c t))
    (hz : (fun x => (trivializationAt F B (f (c t))).continuousLinearMapAt ℝ (f x) (Z x))
      =ᶠ[𝓝 (c t)] w) :
    cov.derivAlongWithin (fun s => f (c s)) (fun s => Z (c s)) univ t =
      (trivializationAt F B (f (c t))).symmL ℝ (f (c t))
        (connectionFormCovDeriv (chartConnectionForm cov (trivializationAt F B (f (c t))) f)
          w (deriv c t) (c t)) := by
  have hzc := hz.comp_tendsto hc.continuousAt.tendsto
  have hd := (hw.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv
  have hm := mfderiv_comp t hf hc.mdifferentiableAt
  simp only [Function.comp_def] at hd hm hzc
  have hz0 : (trivializationAt F B (f (c t))).continuousLinearMapAt ℝ (f (c t)) (Z (c t)) =
      w (c t) := hz.self_of_nhds
  unfold derivAlongWithin
  dsimp only
  rw [derivWithin_univ, mfderivWithin_univ, hzc.deriv_eq, hd, hz0]
  simp only [connectionFormCovDeriv, chartConnectionForm, ContinuousLinearMap.comp_apply]
  rw [hm, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
  rfl

/-- Covariant derivatives in the two parameter directions commute up to the
original curvature, without an immersion or global smoothness hypothesis. -/
theorem derivAlongWithin_surface_commutator [I.Boundaryless]
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    {f : ℝ × ℝ → M} {Z : ∀ q, B (f q)} {p : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f p)
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, F)) 2
      (fun q => (⟨f q, Z q⟩ : TotalSpace F B)) p) :
    cov.derivAlongWithin (fun s => f (s, p.2))
        (fun s => cov.derivAlongWithin (fun t => f (s, t))
          (fun t => Z (s, t)) univ p.2) univ p.1 -
      cov.derivAlongWithin (fun t => f (p.1, t))
        (fun t => cov.derivAlongWithin (fun s => f (s, t))
          (fun s => Z (s, t)) univ p.1) univ p.2 =
      riemannOp cov (f p)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => f (s, p.2)) p.1 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun t => f (p.1, t)) p.2 (1 : ℝ)) (Z p) := by
  let e := trivializationAt F B (f p)
  let A := chartConnectionForm cov e f
  let z : ℝ × ℝ → F := fun q => e.continuousLinearMapAt ℝ (f q) (Z q)
  let X : ℝ × ℝ := (1, 0)
  let Y : ℝ × ℝ := (0, 1)
  have he : f p ∈ e.baseSet := mem_baseSet_trivializationAt F B (f p)
  have hbase : ∀ᶠ q in 𝓝 p, f q ∈ e.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  have hz : ContDiffAt ℝ 2 z p := by
    apply ContMDiffAt.contDiffAt
    apply (contMDiffAt_totalSpace.mp hZ).2.congr_of_eventuallyEq
    filter_upwards [hbase] with q hq
    exact e.continuousLinearMapAt_apply_of_mem ℝ hq (Z q)
  have hA : ContDiffAt ℝ ∞ A p := contDiffAt_chartConnectionForm cov hcov e hf he
  have hDz (v : ℝ × ℝ) : DifferentiableAt ℝ (connectionFormCovDeriv A z v) p :=
    ((hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.clm_apply (differentiableAt_const v)).add
      (((hA.differentiableAt (by simp)).clm_apply (differentiableAt_const v)).clm_apply
        (hz.differentiableAt (by norm_num)))
  have hnear : ∀ᶠ q in 𝓝 p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, F))
      (fun q => (⟨f q, Z q⟩ : TotalSpace F B)) q := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mp
      (hZ.of_le (by norm_num))] with q hq
    exact hq.mdifferentiableAt (by simp)
  have hc₁ (q : ℝ × ℝ) : HasDerivAt (fun s : ℝ => (s, q.2)) X q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hc₂ (q : ℝ × ℝ) : HasDerivAt (fun t : ℝ => (q.1, t)) Y q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have h₁ : (fun q => e.continuousLinearMapAt ℝ (f q)
      (cov.derivAlongWithin (fun s => f (s, q.2)) (fun s => Z (s, q.2)) univ q.1))
      =ᶠ[𝓝 p] connectionFormCovDeriv A z X := by
    filter_upwards [hbase, hnear] with q hq hZq
    simpa only [(hc₁ q).deriv] using cov.derivAlongWithin_comp_coord e hq hZq
      (hc₁ q).differentiableAt
  have h₂ : (fun q => e.continuousLinearMapAt ℝ (f q)
      (cov.derivAlongWithin (fun t => f (q.1, t)) (fun t => Z (q.1, t)) univ q.2))
      =ᶠ[𝓝 p] connectionFormCovDeriv A z Y := by
    filter_upwards [hbase, hnear] with q hq hZq
    simpa only [(hc₂ q).deriv] using cov.derivAlongWithin_comp_coord e hq hZq
      (hc₂ q).differentiableAt
  have houter₁ := derivAlongWithin_comp_of_coord_germ cov
    (hf.mdifferentiableAt (by simp)) (hc₁ p).differentiableAt (hDz Y) h₂
  have houter₂ := derivAlongWithin_comp_of_coord_germ cov
    (hf.mdifferentiableAt (by simp)) (hc₂ p).differentiableAt (hDz X) h₁
  simp only [(hc₁ p).deriv, (hc₂ p).deriv] at houter₁ houter₂
  rw [houter₁, houter₂, ← map_sub,
    connectionFormCovDeriv_commutator (hA.differentiableAt (by simp)) hz X Y]
  rw [chartConnectionCurvature_eq_riemannOp cov e hf he X Y (z p)]
  rw [e.symmL_continuousLinearMapAt he, e.symmL_continuousLinearMapAt he]
  have hdir (c : ℝ → ℝ × ℝ) (t : ℝ) (v : ℝ × ℝ) (hp : c t = p)
      (hc : HasDerivAt c v t) :
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).symm v) : E) =
        mfderiv 𝓘(ℝ, ℝ) I (fun s => f (c s)) t (1 : ℝ) := by
    have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (c t) := hp ▸ hf.mdifferentiableAt (by simp)
    have hm := mfderiv_comp t hf' hc.differentiableAt.mdifferentiableAt
    have hh := congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) hm
    rw [mfderiv_eq_fderiv] at hh
    change (mfderiv 𝓘(ℝ, ℝ) I (fun s => f (c s)) t (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f (c t) (deriv c t) at hh
    have hv := congrArg
      (fun v : ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (c t) : (ℝ × ℝ) →L[ℝ] E) v)
      hc.deriv
    have hp' : (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (c t) : (ℝ × ℝ) →L[ℝ] E) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p : (ℝ × ℝ) →L[ℝ] E) := by rw [hp]
    exact (hh.trans (hv.trans (congrArg (fun L : (ℝ × ℝ) →L[ℝ] E => L v) hp'))).symm
  exact congrArg₂ (fun U V : TangentSpace I (f p) => riemannOp cov (f p) U V (Z p))
    (hdir _ _ X rfl (hc₁ p)) (hdir _ _ Y rfl (hc₂ p))

end CovariantDerivative
