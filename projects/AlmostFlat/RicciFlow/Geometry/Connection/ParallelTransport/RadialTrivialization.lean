/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ParallelTransport.VectorBundle
import RicciFlow.Geometry.Connection.AlongCurve.Reparametrization

/-! # Smooth radial parallel transport on a vector space

The existing parameterized parallel-transport theorem supplies the transport.
Here its initial fibers are identified with the single fiber at the origin.
All fiber norms are those of the given Riemannian bundle; the model norm of the
base is not substituted for them.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

private def fiberIsometryOfEq {x y : E} (h : x = y) : V x ≃ₗᵢ[ℝ] V y := by
  subst y
  exact LinearIsometryEquiv.refl ℝ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem mk_fiberIsometryOfEq {x y : E} (h : x = y) (v : V x) :
    (⟨y, fiberIsometryOfEq h v⟩ : TotalSpace F V) = ⟨x, v⟩ := by
  subst y
  rfl

private def radialInitialIsometry (x : E) : V (0 : E) ≃ₗᵢ[ℝ] V ((0 : ℝ) • x) :=
  fiberIsometryOfEq (zero_smul ℝ x).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem fiberIsometryOfEq_eq_symmL
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {x y : E} (h : x = y) (hx : x ∈ e.baseSet) (v : V x) :
    fiberIsometryOfEq h v = e.symmL ℝ y (e.continuousLinearMapAt ℝ x v) := by
  subst y
  exact (e.symmL_continuousLinearMapAt (R := ℝ) hx v).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem radialInitialIsometry_eq_symmL
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (he : (0 : E) ∈ e.baseSet) (x : E) (v : V (0 : E)) :
    radialInitialIsometry x v =
    e.symmL ℝ ((0 : ℝ) • x) (e.continuousLinearMapAt ℝ 0 v) :=
  fiberIsometryOfEq_eq_symmL e (zero_smul ℝ x).symm he v

/-- Parallel transport on every radial line, smoothly in time, endpoint and
initial vector, with one fixed initial fiber and its actual metric. -/
theorem IsMetricCompatible.exists_smooth_radial_parallel_transport
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hmetric : cov.IsMetricCompatible)
    (hcov : ContMDiffCovariantDerivative cov ∞) :
    ∃ T : ∀ t : ℝ, ∀ x : E, V (0 : E) ≃ₗᵢ[ℝ] V (t • x),
      (∀ x v, (⟨(0 : ℝ) • x, T 0 x v⟩ : TotalSpace F V) = ⟨0, v⟩) ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, V (0 : E)))
        (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × E) × V (0 : E) =>
          (⟨q.1.1 • q.1.2, T q.1.1 q.1.2 q.2⟩ : TotalSpace F V)) ∧
      ∀ x v t, cov.derivAlongWithin (fun s : ℝ => s • x)
        (fun s => T s x v) univ t = 0 := by
  have hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × E => q.1 • q.2) (univ ×ˢ univ) := by
    exact (contMDiff_fst.smul contMDiff_snd).contMDiffOn
  obtain ⟨S, hS0, hSf, _, hSp, hSm⟩ :=
    hmetric.exists_parallel_transport_on_interval hcov ordConnected_univ
      (mem_univ (0 : ℝ)) hγ
  let T (t : ℝ) (x : E) : V (0 : E) ≃ₗᵢ[ℝ] V (t • x) :=
    (radialInitialIsometry x).trans
      { (S t x).toLinearEquiv with
        norm_map' := fun v => ((S t x).toLinearEquiv.isometryOfInner
          (hSm t (mem_univ _) x)).norm_map v }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x v
    change (⟨(0 : ℝ) • x, S 0 x (radialInitialIsometry x v)⟩ : TotalSpace F V) = _
    rw [hS0]
    exact mk_fiberIsometryOfEq (zero_smul ℝ x).symm v
  · let e := trivializationAt F V (0 : E)
    have he : (0 : E) ∈ e.baseSet := mem_baseSet_trivializationAt F V 0
    have harg : ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, V (0 : E)))
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × E) × V (0 : E) =>
          (q.1, e.continuousLinearMapAt ℝ 0 q.2)) :=
      contMDiff_fst.prodMk ((e.continuousLinearMapAt ℝ 0).contMDiff.comp contMDiff_snd)
    have h := (hSf e).comp (harg.contMDiffOn (s := univ))
      (fun q _ => ⟨mem_univ _, by simpa only [zero_smul] using he⟩)
    rw [contMDiffOn_univ] at h
    apply h.congr
    intro q
    change (⟨q.1.1 • q.1.2, S q.1.1 q.1.2 (radialInitialIsometry q.1.2 q.2)⟩ :
      TotalSpace F V) = _
    rw [radialInitialIsometry_eq_symmL e he]
    rfl
  · intro x v t
    exact hSp x (radialInitialIsometry x v) t (mem_univ _)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V] in
private theorem parallel_totalSpace_eq
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ δ : ℝ → E} (hbase : γ = δ) {Z : ∀ t, V (γ t)} {W : ∀ t, V (δ t)}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ)
    (hZ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun t => (⟨δ t, W t⟩ : TotalSpace F V)))
    (hZp : ∀ t, cov.derivAlongWithin γ Z univ t = 0)
    (hWp : ∀ t, cov.derivAlongWithin δ W univ t = 0)
    (hinit : (⟨γ 0, Z 0⟩ : TotalSpace F V) = ⟨δ 0, W 0⟩) (t : ℝ) :
    (⟨γ t, Z t⟩ : TotalSpace F V) = ⟨δ t, W t⟩ := by
  subst δ
  have he := cov.parallel_section_eq_on_interval hcov ordConnected_univ (mem_univ (0 : ℝ))
    hγ.contMDiffOn (hZ.mdifferentiable (by simp)).mdifferentiableOn
    (hW.mdifferentiable (by simp)).mdifferentiableOn
    (fun s _ => hZp s) (fun s _ => hWp s) (TotalSpace.mk_inj.mp hinit) t (mem_univ _)
  exact TotalSpace.mk_inj.mpr he

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V] in
/-- Radial parallel transport is coherent under every real rescaling,
including zero and negative factors. Equality is stated in the actual total
space to retain the canonical identification of the two endpoint fibers. -/
theorem radial_parallel_transport_rescale
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (T : ∀ t : ℝ, ∀ x : E, V (0 : E) ≃ₗᵢ[ℝ] V (t • x))
    (hT0 : ∀ x v, (⟨(0 : ℝ) • x, T 0 x v⟩ : TotalSpace F V) = ⟨0, v⟩)
    (hT : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, V (0 : E)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun q : (ℝ × E) × V (0 : E) =>
        (⟨q.1.1 • q.1.2, T q.1.1 q.1.2 q.2⟩ : TotalSpace F V)))
    (hTp : ∀ x v t, cov.derivAlongWithin (fun s : ℝ => s • x)
      (fun s => T s x v) univ t = 0) (s t : ℝ) (x : E) (v : V (0 : E)) :
    (⟨s • (t • x), T s (t • x) v⟩ : TotalSpace F V) =
      ⟨(s * t) • x, T (s * t) x v⟩ := by
  have hs (y : E) : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun a => (⟨a • y, T a y v⟩ : TotalSpace F V)) :=
    hT.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)
  have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun a : ℝ => a * t) :=
    (contDiff_id.mul contDiff_const).contMDiff
  apply parallel_totalSpace_eq cov hcov
    (γ := fun a => a • (t • x)) (δ := fun a => (a * t) • x)
    (Z := fun a => T a (t • x) v) (W := fun a => T (a * t) x v)
    (funext fun a => (mul_smul a t x).symm)
    ((contDiff_id.smul contDiff_const).contMDiff)
    (hs (t • x)) ((hs x).comp ht) (hTp (t • x) v) ?_ ?_ s
  · intro a
    rw [cov.derivAlongWithin_univ_comp (f := fun b => b * t) (t := a)
      ((hs x (a * t)).mdifferentiableAt (by simp))
      (differentiableAt_id.mul_const t), hTp, smul_zero]
  · exact (hT0 (t • x) v).trans ((hT0 x v).symm.trans
      (congrArg (fun r : ℝ => (⟨r • x, T r x v⟩ : TotalSpace F V)) (zero_mul t)).symm)

/-- A smooth metric connection on a vector-space base constructs a smooth
isometric trivialization normalized at the origin and parallel on every ray.
The connection need not be flat, and no curvature bound is assumed. -/
theorem IsMetricCompatible.exists_smooth_radial_trivialization
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hmetric : cov.IsMetricCompatible)
    (hcov : ContMDiffCovariantDerivative cov ∞) :
    ∃ Q : ∀ x : E, V (0 : E) ≃ₗᵢ[ℝ] V x,
      (∀ v, Q 0 v = v) ∧
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V (0 : E))) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun q : E × V (0 : E) => (⟨q.1, Q q.1 q.2⟩ : TotalSpace F V)) ∧
      ∀ x v t, cov.derivAlongWithin (fun s : ℝ => s • x)
        (fun s => Q (s • x) v) univ t = 0 := by
  obtain ⟨T, hT0, hT, hTp⟩ := hmetric.exists_smooth_radial_parallel_transport hcov
  let Q (x : E) : V (0 : E) ≃ₗᵢ[ℝ] V x :=
    (T 1 x).trans (fiberIsometryOfEq (one_smul ℝ x))
  have hQ (x : E) (v : V (0 : E)) :
      (⟨x, Q x v⟩ : TotalSpace F V) = ⟨(1 : ℝ) • x, T 1 x v⟩ :=
    mk_fiberIsometryOfEq (one_smul ℝ x) (T 1 x v)
  have hpath (x : E) (v : V (0 : E)) (s : ℝ) :
      (⟨s • x, Q (s • x) v⟩ : TotalSpace F V) = ⟨s • x, T s x v⟩ := by
    exact (hQ (s • x) v).trans
      ((radial_parallel_transport_rescale cov hcov T hT0 hT hTp 1 s x v).trans
        (congrArg (fun r : ℝ => (⟨r • x, T r x v⟩ : TotalSpace F V)) (one_mul s)))
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro v
    apply (TotalSpace.mk_inj (F := F)).mp
    exact (congrArg (fun x : E => (⟨x, Q x v⟩ : TotalSpace F V))
      (zero_smul ℝ (0 : E))).symm.trans ((hpath 0 v 0).trans (hT0 0 v))
  · have harg : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V (0 : E)))
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, V (0 : E))) ∞
        (fun q : E × V (0 : E) => (((1 : ℝ), q.1), q.2)) :=
      (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
    exact (hT.comp harg).congr (fun q => hQ q.1 q.2)
  · intro x v t
    rw [cov.derivAlongWithin_congr (fun s _ => TotalSpace.mk_inj.mp (hpath x v s))
      (TotalSpace.mk_inj.mp (hpath x v t))]
    exact hTp x v t

end CovariantDerivative
