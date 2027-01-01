/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxSplitting

/-! # The local de Rham splitting of parallel coordinates, closed over one child

Dimension-`n` port (Lane C) of `ConeLimitParallelSplit`: `𝓡 4`, `Fin 4`, `4 - k` become
`𝓡 n`, `Fin n`, `n - k`; declarations carry the suffix `Gen` (namespace `ParallelRadialGen`).

`ParallelCoordinatesLocalSplitStatementGen' k` (`ConeLimitRowSliceSplitting.lean`) is closed here
over two named, setting-free children, the first of which is proved here
(`parallelCoordinatesLevelChartGen`), so that the statement rests on the second alone
(`parallelCoordinatesLocalSplit_of_translationGen`):

1. `ParallelCoordinatesLevelChartStatementGen'` (regular level sets): near `x`, the level set
   `{y = y(x)}` of smooth functions with orthonormal gradients carries an immersed chart
   `θ` from an open set of `ℝ^{4-k}` with `θ 0 = x`.
2. `ParallelCoordinatesTranslationStatementGen'` (the local translation action): smooth functions
   with vanishing Hessian and orthonormal gradients have a jointly smooth local translation
   map `Φ(p, s)` on `W × B(0, ε)`, with `Φ(p, 0) = p`, `y(Φ(p, s)) = y(p) + s`,
   `∂ₛΦ · σ = Σ σₐ ∇yₐ`, and `Φ(·, s)` isometric on tangent vectors.

Proved here: child 1, by the inverse function theorem in a chart (`exists_level_immersionGen`);
for `k > 4` the hypotheses are contradictory (`card_le_dim_of_orthonormalGen`);
for `k ≤ n` the chart `ψ(u, s) = Φ(θ u, s - y(x))`, restricted by the inverse function
theorem at `(0, y(x))`, has all the required properties. The metric identities use only
that `d(yₐ ∘ ψ) = dsₐ`, the formula for `∂ₛψ`, and the isometry of `Φ(·, s)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The two children -/

/-- **Child 1 (regular level set chart).** Smooth functions `yₐ` (`a < k`) with orthonormal
gradients on a Riemannian four-manifold: near any `x`, the level set `{y = y(x)}` has a smooth
immersed parametrization `θ` by an open neighbourhood of `0` in `ℝ^{4-k}`, with `θ 0 = x`.
(By orthonormality `dy(x)` has rank `k`; the implicit function theorem in a chart, applied to
`z ↦ (π(z - z₀), y(z))` with `π` a projection injective on `ker dy(x)`, gives `θ`. For
`k > 4` the hypotheses fail at every point.) -/
def ParallelCoordinatesLevelChartStatementGen' (n k : ℕ) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 n) N) (coordinate : Fin k → N → ℝ),
    (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)) →
    (∀ x : N, ∀ a b : Fin k,
      g.inner x (gradientFun g (coordinate a) x) (gradientFun g (coordinate b) x) =
        if a = b then 1 else 0) →
  ∀ x : N, ∃ O : Set (EuclideanSpace ℝ (Fin (n - k))), IsOpen O ∧ 0 ∈ O ∧
    ∃ θ : EuclideanSpace ℝ (Fin (n - k)) → N,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) (𝓡 n) ∞ θ O ∧ θ 0 = x ∧
      (∀ u ∈ O, ∀ a, coordinate a (θ u) = coordinate a x) ∧
      (∀ u ∈ O, Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) (𝓡 n) θ u))

/-- **Child 2 (local translation action).** Smooth functions `yₐ` (`a < k`) with vanishing
Hessian and orthonormal gradients on a Riemannian four-manifold: near any `x` there are an
open `W ∋ x`, `ε > 0` and `Φ : N → ℝ^k → N`, jointly smooth on `W × B(0, ε)`, with
`Φ(p, 0) = p`, `yₐ(Φ(p, s)) = yₐ(p) + sₐ`, `∂ₛΦ(p, s) · σ = Σ σₐ ∇yₐ(Φ(p, s))`, and each
`Φ(·, s)` isometric on tangent vectors. (The `∇yₐ` are parallel, hence Killing, and commute
since `[∇yₐ, ∇y_b] = ∇_{∇yₐ}∇y_b - ∇_{∇y_b}∇yₐ = 0`; `Φ(p, s)` is the composite of their
local flows for the times `sₐ`, smooth by smooth dependence on initial data. The flows
preserve every `∇y_b`, so `∂ₛΦ` is as stated, and `d/dt yₐ = ⟨∇yₐ, ∇y_b⟩ = δₐ_b` along the
`b`-th flow.) -/
def ParallelCoordinatesTranslationStatementGen' (n k : ℕ) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 n) N) (coordinate : Fin k → N → ℝ),
    (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)) →
    (∀ x : N, ∀ a b : Fin k, hessTensorAt g (coordinate a) x = 0 ∧
      g.inner x (gradientFun g (coordinate a) x) (gradientFun g (coordinate b) x) =
        if a = b then 1 else 0) →
  ∀ x : N, ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ ∃ ε : ℝ, 0 < ε ∧
    ∃ Φ : N → EuclideanSpace ℝ (Fin k) → N,
      ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (𝓡 n) ∞
        (fun p : N × EuclideanSpace ℝ (Fin k) => Φ p.1 p.2) (W ×ˢ Metric.ball 0 ε) ∧
      (∀ p ∈ W, Φ p 0 = p) ∧
      (∀ p ∈ W, ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) ε, ∀ a,
        coordinate a (Φ p s) = coordinate a p + s a) ∧
      (∀ p ∈ W, ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) ε,
        ∀ σ : EuclideanSpace ℝ (Fin k),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 n) (Φ p) s σ =
          ∑ a, σ a • gradientFun g (coordinate a) (Φ p s)) ∧
      (∀ p ∈ W, ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) ε,
        ∀ v w : TangentSpace (𝓡 n) p,
        g.inner (Φ p s) (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q s) p v)
          (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q s) p w) = g.inner p v w)

/-! ## At most four orthonormal gradients -/

/-- `k` orthonormal gradients at a point of a four-manifold force `k ≤ n`. -/
theorem card_le_dim_of_orthonormalGen {n : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 n) N) {k : ℕ} (coordinate : Fin k → N → ℝ) (x : N)
    (h : ∀ a b : Fin k,
      g.inner x (gradientFun g (coordinate a) x) (gradientFun g (coordinate b) x) =
        if a = b then 1 else 0) : k ≤ n := by
  have hli : LinearIndependent ℝ (fun a => gradientFun g (coordinate a) x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (fun v => g.inner x v (gradientFun g (coordinate i) x)) hc
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, h, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero,
      zero_apply] at h1
    exact h1
  have h4 : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  have := hli.fintype_card_le_finrank
  rw [h4, Fintype.card_fin] at this
  exact this

/-! ## Child 1: regular level sets -/

/-- **A regular level set of a map `ℝ⁴ → ℝᵏ` carries an immersed chart.** If `Y` is smooth on
an open `U ∋ z₀` and `DY(z₀)` is onto, there are an open `O ∋ 0` in `ℝ^{4-k}` and a smooth
`h : O → U` with `h 0 = z₀`, `Y ∘ h = Y(z₀)` and injective derivative. -/
theorem exists_level_immersionGen {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Y : EuclideanSpace ℝ (Fin n) → Fin k → ℝ} (hY : ContDiffOn ℝ ∞ Y U)
    {z0 : EuclideanSpace ℝ (Fin n)} (hz0 : z0 ∈ U)
    (hsurj : Function.Surjective (fderiv ℝ Y z0)) :
    ∃ O : Set (EuclideanSpace ℝ (Fin (n - k))), IsOpen O ∧ 0 ∈ O ∧
      ∃ h : EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ ∞ h O ∧ h 0 = z0 ∧ MapsTo h O U ∧ (∀ u ∈ O, Y (h u) = Y z0) ∧
        ∀ u ∈ O, ∃ h' : EuclideanSpace ℝ (Fin (n - k)) →L[ℝ] EuclideanSpace ℝ (Fin n),
          HasFDerivAt h h' u ∧ Function.Injective h' := by
  classical
  let D := fderiv ℝ Y z0
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker D.toLinearMap
  have hKdim : Module.finrank ℝ K = n - k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    have h2 : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [h2, finrank_top, Module.finrank_fin_fun, finrank_euclideanSpace_fin] at h1
    change k + Module.finrank ℝ K = n at h1
    omega
  let j : EuclideanSpace ℝ (Fin (n - k)) ≃ₗ[ℝ] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, hKdim])
  let i : EuclideanSpace ℝ (Fin (n - k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    K.subtype ∘ₗ j.toLinearMap
  have hi : Function.Injective i := K.injective_subtype.comp j.injective
  have hri : LinearMap.range i = K := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  have hC' : IsCompl (LinearMap.range i) C := by
    rw [hri]
    exact hC
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - k)) :=
    LinearMap.toContinuousLinearMap (LinearMap.linearProjOfIsCompl C i hi hC')
  have hπi : ∀ u, π (i u) = u := fun u => by
    simp only [π, LinearMap.coe_toContinuousLinearMap']
    exact LinearMap.linearProjOfIsCompl_apply_left C i hi hC' u
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - k)) × (Fin k → ℝ) :=
    fun z => (π z - π z0, Y z)
  have hGd : ∀ z ∈ U, HasFDerivAt G (π.prod (fderiv ℝ Y z)) z := fun z hz =>
    (π.hasFDerivAt.sub_const (π z0)).prodMk
      ((hY.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hGc : ∀ z ∈ U, ContDiffAt ℝ ∞ G z := fun z hz =>
    (π.contDiff.sub contDiff_const).contDiffAt.prodMk (hY.contDiffAt (hU.mem_nhds hz))
  have hinj0 : Function.Injective (π.prod D) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : π v = 0 := congrArg Prod.fst hv
    have h2 : D v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ LinearMap.range i := by
      rw [hri]
      exact LinearMap.mem_ker.mpr h2
    obtain ⟨u, rfl⟩ := hvK
    rw [hπi] at h1
    rw [h1, map_zero]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - k)) × (Fin k → ℝ)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]
    have hk : k ≤ n := by
      have := LinearMap.finrank_range_le D.toLinearMap
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
        finrank_euclideanSpace_fin] at this
      exact this
    omega
  -- the derivatives that are isomorphisms form an open set
  let L0 : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - k)) × (Fin k → ℝ) :=
    ((π.prod D).toLinearMap.linearEquivOfInjective hinj0 hdim).toContinuousLinearEquiv
  have hL0 : (L0 : EuclideanSpace ℝ (Fin n) →L[ℝ] _) = π.prod D :=
    ContinuousLinearMap.ext fun v => rfl
  have hcont : ContinuousOn (fderiv ℝ G) U :=
    ContDiffOn.continuousOn_fderiv_of_isOpen (fun z hz => (hGc z hz).contDiffWithinAt) hU
      (by simp)
  let S := U ∩ (fderiv ℝ G) ⁻¹'
    range ((↑) : (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - k)) × (Fin k → ℝ))
      → EuclideanSpace ℝ (Fin n) →L[ℝ] _)
  have hS : IsOpen S := hcont.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hz0S : z0 ∈ S := ⟨hz0, L0, by rw [(hGd z0 hz0).fderiv]; exact hL0⟩
  -- the inverse function theorem
  have hG0 : HasFDerivAt G (L0 : EuclideanSpace ℝ (Fin n) →L[ℝ] _) z0 := by
    rw [hL0]
    exact hGd z0 hz0
  let P := (hGc z0 hz0).toOpenPartialHomeomorph G hG0 (by simp)
  have hPcoe : (P : EuclideanSpace ℝ (Fin n) → _) = G := rfl
  have hz0P : z0 ∈ P.source := (hGc z0 hz0).mem_toOpenPartialHomeomorph_source hG0 (by simp)
  let T := P.target ∩ P.symm ⁻¹' S
  have hT : IsOpen T := P.continuousOn_symm.isOpen_inter_preimage P.open_target hS
  let ι : EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin (n - k)) × (Fin k → ℝ) :=
    fun u => (u, Y z0)
  have hιD : ∀ u, HasFDerivAt ι ((ContinuousLinearMap.id ℝ _).prod 0) u := fun u =>
    (hasFDerivAt_id u).prodMk (hasFDerivAt_const _ u)
  have hGz0 : G z0 = ι 0 := by
    simp [G, ι]
  have hι0 : ι 0 ∈ T := by
    refine ⟨?_, ?_⟩
    · rw [← hGz0, ← hPcoe]
      exact P.map_source hz0P
    · change P.symm (ι 0) ∈ S
      rw [← hGz0, ← hPcoe, P.left_inv hz0P]
      exact hz0S
  -- the derivative at the points of `T`
  have hTd : ∀ a ∈ T, ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n - k)) × (Fin k → ℝ),
      HasFDerivAt P (L : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (P.symm a) := by
    rintro a ⟨-, haU, L, hL⟩
    exact ⟨L, by rw [hL, hPcoe]; exact ((hGd _ haU).differentiableAt).hasFDerivAt⟩
  refine ⟨ι ⁻¹' T, (continuous_id.prodMk continuous_const).isOpen_preimage _ hT, hι0,
    P.symm ∘ ι, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨L, hL⟩ := hTd _ hu
    have hsU : P.symm (ι u) ∈ U := hu.2.1
    have hPc : ContDiffAt ℝ ∞ P (P.symm (ι u)) := by
      rw [hPcoe]
      exact hGc _ hsU
    exact ((P.contDiffAt_symm hu.1 hL hPc).comp u
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  · change P.symm (ι 0) = z0
    rw [← hGz0, ← hPcoe, P.left_inv hz0P]
  · intro u hu
    exact hu.2.1
  · intro u hu
    have h1 : G (P.symm (ι u)) = ι u := by
      rw [← hPcoe]
      exact P.right_inv hu.1
    exact congrArg Prod.snd h1
  · intro u hu
    obtain ⟨L, hL⟩ := hTd _ hu
    refine ⟨_, (P.hasFDerivAt_symm hu.1 hL).comp u (hιD u), ?_⟩
    intro a b hab
    have h := L.symm.injective hab
    exact congrArg Prod.fst h

/-- **Child 1 is true.** -/
theorem parallelCoordinatesLevelChartGen (n k : ℕ) :
    ParallelCoordinatesLevelChartStatementGen'.{u} n k := by
  intro N _ _ _ _ _ g coordinate hsmooth horth x
  let e := extChartAt (𝓡 n) x
  let Y : EuclideanSpace ℝ (Fin n) → Fin k → ℝ := fun z a => coordinate a (e.symm z)
  have hU : IsOpen e.target := isOpen_extChartAt_target x
  have hz0 : e x ∈ e.target := mem_extChartAt_target x
  have hYa : ∀ a, ContDiffOn ℝ ∞ (fun z => coordinate a (e.symm z)) e.target := fun a =>
    contMDiffOn_iff_contDiffOn.mp ((hsmooth a).comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hY : ContDiffOn ℝ ∞ Y e.target := contDiffOn_pi.mpr hYa
  have hda : ∀ a, DifferentiableAt ℝ (fun z => coordinate a (e.symm z)) (e x) := fun a =>
    ((hYa a).contDiffAt (hU.mem_nhds hz0)).differentiableAt (by simp)
  have he : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x :=
    (contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞) (x := x)).mdifferentiableAt (by simp)
  have hrel : ∀ a (w : TangentSpace (𝓡 n) x),
      fderiv ℝ (fun z => coordinate a (e.symm z)) (e x)
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x w) =
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (coordinate a) x w := by
    intro a w
    have heq : coordinate a =ᶠ[𝓝 x] (fun z => coordinate a (e.symm z)) ∘ e := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) x] with q hq
      change coordinate a q = coordinate a (e.symm (e q))
      rw [e.left_inv hq]
    have hcomp := (hda a).hasFDerivAt.hasMFDerivAt.comp x he.hasMFDerivAt
    rw [(hcomp.congr_of_eventuallyEq heq).mfderiv]
    rfl
  have hDY : HasFDerivAt Y
      (ContinuousLinearMap.pi fun a => fderiv ℝ (fun z => coordinate a (e.symm z)) (e x))
      (e x) :=
    hasFDerivAt_pi.mpr fun a => (hda a).hasFDerivAt
  have hsurj : Function.Surjective (fderiv ℝ Y (e x)) := by
    rw [hDY.fderiv]
    intro t
    let w : Fin k → EuclideanSpace ℝ (Fin n) := fun b =>
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x (gradientFun g (coordinate b) x)
    refine ⟨∑ b, t b • w b, ?_⟩
    funext a
    have hw : ∀ b, fderiv ℝ (fun z => coordinate a (e.symm z)) (e x) (w b) =
        if a = b then 1 else 0 := fun b =>
      (hrel a _).trans ((inner_gradientFun g (coordinate a) x _).symm.trans (horth x a b))
    simp only [ContinuousLinearMap.pi_apply, map_sum, map_smul, hw, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨O, hO, hO0, h, hh, hh0, hhU, hhY, hhinj⟩ := exists_level_immersionGen hU hY hz0 hsurj
  refine ⟨O, hO, hO0, e.symm ∘ h, ?_, ?_, ?_, ?_⟩
  · exact (contMDiffOn_extChartAt_symm x).comp (contMDiffOn_iff_contDiffOn.mpr hh) hhU
  · change e.symm (h 0) = x
    rw [hh0]
    exact e.left_inv (mem_extChartAt_source x)
  · intro u hu a
    have h1 := congrFun (hhY u hu) a
    change coordinate a (e.symm (h u)) = coordinate a (e.symm (e x)) at h1
    rw [e.left_inv (mem_extChartAt_source x)] at h1
    exact h1
  · intro u hu
    obtain ⟨h', hh'd, hh'inj⟩ := hhinj u hu
    have hes : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm (h u) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        (hU.mem_nhds (hhU hu))).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I'' := 𝓡 n) (x := u) hes
      hh'd.hasMFDerivAt.mdifferentiableAt
    obtain ⟨L, hL⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (hhU hu)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hL
    have hA : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm (h u)) := by
      rw [← hL]
      exact L.injective
    rw [hcomp, hh'd.hasMFDerivAt.mfderiv]
    intro a b hab
    exact hh'inj (hA hab)

/-! ## The assembly -/

set_option hygiene false in
/-- The source `ℝ^{4-k} × ℝ^k` of the split chart. -/
local notation "𝔽" => EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)
set_option hygiene false in
/-- The factor `ℝ^k`. -/
local notation "𝔾" => EuclideanSpace ℝ (Fin k)
set_option hygiene false in
/-- The factor `ℝ^{4-k}`. -/
local notation "𝔻" => EuclideanSpace ℝ (Fin (n - k))

/-- **The local de Rham splitting, over its two children.** -/
theorem parallelCoordinatesLocalSplit_of_childrenGen {n k : ℕ}
    (hlevel : ParallelCoordinatesLevelChartStatementGen'.{u} n k)
    (htrans : ParallelCoordinatesTranslationStatementGen'.{u} n k) :
    ParallelCoordinatesLocalSplitStatementGen'.{u} n k := by
  intro N _ _ _ _ _ g coordinate hsmooth hpar x
  have hk : k ≤ n := card_le_dim_of_orthonormalGen g coordinate x (fun a b => (hpar x a b).2)
  obtain ⟨O, hO, hO0, θ, hθ, hθ0, hθlev, hθinj⟩ :=
    hlevel N g coordinate hsmooth (fun y a b => (hpar y a b).2) x
  obtain ⟨W, hW, hxW, ε, hε, Φ, hΦ, hΦ0, hΦcoord, hΦds, hΦiso⟩ :=
    htrans N g coordinate hsmooth hpar x
  let y0 : 𝔾 := WithLp.toLp 2 (fun a => coordinate a x)
  let ψ : 𝔽 → N := fun z => Φ (θ z.1) (z.2 - y0)
  let A : Set 𝔻 := O ∩ θ ⁻¹' W
  let B : Set 𝔾 := (fun s => s - y0) ⁻¹' Metric.ball 0 ε
  have hA : IsOpen A := hθ.continuousOn.isOpen_inter_preimage hO hW
  have hB : IsOpen B := (continuous_sub_right y0).isOpen_preimage _ Metric.isOpen_ball
  have hAB : IsOpen (A ×ˢ B) := hA.prod hB
  -- partial differentiability of `Φ`
  have hΦat : ∀ p ∈ W, ∀ s ∈ Metric.ball (0 : 𝔾) ε,
      ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, 𝔾)) (𝓡 n) ∞
        (fun p : N × 𝔾 => Φ p.1 p.2) (p, s) :=
    fun p hp s hs => hΦ.contMDiffAt ((hW.prod Metric.isOpen_ball).mem_nhds ⟨hp, hs⟩)
  have hΦs : ∀ p ∈ W, ∀ s ∈ Metric.ball (0 : 𝔾) ε,
      MDifferentiableAt 𝓘(ℝ, 𝔾) (𝓡 n) (Φ p) s := fun p hp s hs =>
    ((hΦat p hp s hs).comp s (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
      (by simp)
  have hΦp : ∀ p ∈ W, ∀ s ∈ Metric.ball (0 : 𝔾) ε,
      MDifferentiableAt (𝓡 n) (𝓡 n) (fun q => Φ q s) p := fun p hp s hs =>
    ((hΦat p hp s hs).comp p (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
      (by simp)
  -- smoothness of `ψ`
  have hinner : ContMDiffOn 𝓘(ℝ, 𝔽) ((𝓡 n).prod 𝓘(ℝ, 𝔾)) ∞
      (fun z : 𝔽 => (θ z.1, z.2 - y0)) (A ×ˢ B) := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact hθ.comp (ContinuousLinearMap.fst ℝ 𝔻 𝔾).contMDiff.contMDiffOn
        (fun z hz => hz.1.1)
    · exact (contMDiff_iff_contDiff.mpr (contDiff_snd.sub contDiff_const)).contMDiffOn
  have hψ : ContMDiffOn 𝓘(ℝ, 𝔽) (𝓡 n) ∞ ψ (A ×ˢ B) :=
    hΦ.comp hinner (fun z hz => ⟨hz.1.2, hz.2⟩)
  have hψd : ∀ z ∈ A ×ˢ B, MDifferentiableAt 𝓘(ℝ, 𝔽) (𝓡 n) ψ z := fun z hz =>
    (hψ.contMDiffAt (hAB.mem_nhds hz)).mdifferentiableAt (by simp)
  -- the coordinates along `ψ`
  have hcoordψ : ∀ z ∈ A ×ˢ B, ∀ a, coordinate a (ψ z) = z.2 a := by
    intro z hz a
    have hs : z.2 - y0 ∈ Metric.ball (0 : 𝔾) ε := hz.2
    change coordinate a (Φ (θ z.1) (z.2 - y0)) = z.2 a
    rw [hΦcoord _ hz.1.2 _ hs, hθlev _ hz.1.1]
    simp [y0]
  -- `∂ₛψ`
  have hdA : ∀ z ∈ A ×ˢ B, ∀ σ : 𝔾,
      mfderiv 𝓘(ℝ, 𝔽) (𝓡 n) ψ z (0, σ) = ∑ a, σ a • gradientFun g (coordinate a) (ψ z) := by
    intro z hz σ
    have hs : z.2 - y0 ∈ Metric.ball (0 : 𝔾) ε := hz.2
    let ι : 𝔾 → 𝔽 := fun s => (z.1, s)
    have hιD : HasFDerivAt ι ((0 : 𝔾 →L[ℝ] 𝔻).prod (ContinuousLinearMap.id ℝ 𝔾)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hιm : HasMFDerivAt 𝓘(ℝ, 𝔾) 𝓘(ℝ, 𝔽) ι z.2
        ((0 : 𝔾 →L[ℝ] 𝔻).prod (ContinuousLinearMap.id ℝ 𝔾)) := hιD.hasMFDerivAt
    have hι : MDifferentiableAt 𝓘(ℝ, 𝔾) 𝓘(ℝ, 𝔽) ι z.2 := hιm.mdifferentiableAt
    have hιd : mfderiv 𝓘(ℝ, 𝔾) 𝓘(ℝ, 𝔽) ι z.2 σ = (0, σ) := by
      rw [hιm.mfderiv]
      rfl
    let τ : 𝔾 → 𝔾 := fun s => s - y0
    have hτD : HasFDerivAt τ (ContinuousLinearMap.id ℝ 𝔾) z.2 :=
      (hasFDerivAt_id z.2).sub_const y0
    have hτm : HasMFDerivAt 𝓘(ℝ, 𝔾) 𝓘(ℝ, 𝔾) τ z.2 (ContinuousLinearMap.id ℝ 𝔾) :=
      hτD.hasMFDerivAt
    have hτ : MDifferentiableAt 𝓘(ℝ, 𝔾) 𝓘(ℝ, 𝔾) τ z.2 := hτm.mdifferentiableAt
    have hτd : mfderiv 𝓘(ℝ, 𝔾) 𝓘(ℝ, 𝔾) τ z.2 σ = σ := by
      rw [hτm.mfderiv]
      rfl
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, 𝔾)) (I' := 𝓘(ℝ, 𝔽)) (I'' := 𝓡 n)
      (g := ψ) (f := ι) z.2 (hψd z hz) hι σ
    have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, 𝔾)) (I' := 𝓘(ℝ, 𝔾)) (I'' := 𝓡 n)
      (g := Φ (θ z.1)) (f := τ) z.2 (hΦs _ hz.1.2 _ hs) hτ σ
    rw [hιd] at h1
    rw [hτd, hΦds _ hz.1.2 _ hs σ] at h2
    exact h1.symm.trans h2
  -- `∂ᵤψ`
  have hdB : ∀ z ∈ A ×ˢ B, ∀ v : 𝔻,
      mfderiv 𝓘(ℝ, 𝔽) (𝓡 n) ψ z (v, 0) =
        mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q (z.2 - y0)) (θ z.1)
          (mfderiv 𝓘(ℝ, 𝔻) (𝓡 n) θ z.1 v) := by
    intro z hz v
    have hs : z.2 - y0 ∈ Metric.ball (0 : 𝔾) ε := hz.2
    let ι : 𝔻 → 𝔽 := fun u => (u, z.2)
    have hιD : HasFDerivAt ι ((ContinuousLinearMap.id ℝ 𝔻).prod (0 : 𝔻 →L[ℝ] 𝔾)) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hιm : HasMFDerivAt 𝓘(ℝ, 𝔻) 𝓘(ℝ, 𝔽) ι z.1
        ((ContinuousLinearMap.id ℝ 𝔻).prod (0 : 𝔻 →L[ℝ] 𝔾)) := hιD.hasMFDerivAt
    have hι : MDifferentiableAt 𝓘(ℝ, 𝔻) 𝓘(ℝ, 𝔽) ι z.1 := hιm.mdifferentiableAt
    have hιd : mfderiv 𝓘(ℝ, 𝔻) 𝓘(ℝ, 𝔽) ι z.1 v = (v, 0) := by
      rw [hιm.mfderiv]
      rfl
    have hθd : MDifferentiableAt 𝓘(ℝ, 𝔻) (𝓡 n) θ z.1 :=
      (hθ.contMDiffAt (hO.mem_nhds hz.1.1)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, 𝔻)) (I' := 𝓘(ℝ, 𝔽)) (I'' := 𝓡 n)
      (g := ψ) (f := ι) z.1 (hψd z hz) hι v
    have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, 𝔻)) (I' := 𝓡 n) (I'' := 𝓡 n)
      (g := fun q => Φ q (z.2 - y0)) (f := θ) z.1 (hΦp _ hz.1.2 _ hs) hθd v
    rw [hιd] at h1
    exact h1.symm.trans h2
  -- `d(y_c ∘ ψ) = ds_c`
  have hD : ∀ z ∈ A ×ˢ B, ∀ (w : 𝔽) (c : Fin k),
      g.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽) (𝓡 n) ψ z w) (gradientFun g (coordinate c) (ψ z)) =
        w.2 c := by
    intro z hz w c
    rw [g.symm, inner_gradientFun]
    have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (coordinate c) (ψ z) :=
      (hsmooth c).contMDiffAt.mdifferentiableAt (by simp)
    rw [← mvfderiv_comp_apply z hc (hψd z hz) w]
    have heq : (coordinate c ∘ ψ) =ᶠ[𝓝 z] fun z : 𝔽 => z.2 c :=
      Filter.eventually_of_mem (hAB.mem_nhds hz) (fun z' hz' => hcoordψ z' hz' c)
    have hL : HasFDerivAt (fun z : 𝔽 => z.2 c)
        ((EuclideanSpace.proj c).comp (ContinuousLinearMap.snd ℝ 𝔻 𝔾)) z :=
      ((EuclideanSpace.proj c).comp (ContinuousLinearMap.snd ℝ 𝔻 𝔾)).hasFDerivAt
    unfold mvfderiv
    rw [heq.mfderiv_eq, hL.hasMFDerivAt.mfderiv]
    rfl
  -- pairings with `∂ₛψ`
  have hpair : ∀ z ∈ A ×ˢ B, ∀ (ξ : 𝔽) (τ : 𝔾),
      g.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽) (𝓡 n) ψ z ξ) (mfderiv 𝓘(ℝ, 𝔽) (𝓡 n) ψ z (0, τ)) =
        ∑ b, τ b * ξ.2 b := by
    intro z hz ξ τ
    rw [hdA z hz τ, map_sum]
    simp only [map_smul, smul_eq_mul, hD z hz ξ]
  -- the slice metric
  have hslice : ∀ z ∈ A ×ˢ B, ∀ v w : 𝔻,
      g.inner (ψ z) (mfderiv 𝓘(ℝ, 𝔽) (𝓡 n) ψ z (v, 0)) (mfderiv 𝓘(ℝ, 𝔽) (𝓡 n) ψ z (w, 0)) =
        g.inner (θ z.1) (mfderiv 𝓘(ℝ, 𝔻) (𝓡 n) θ z.1 v)
          (mfderiv 𝓘(ℝ, 𝔻) (𝓡 n) θ z.1 w) := by
    intro z hz v w
    rw [hdB z hz v, hdB z hz w]
    exact hΦiso _ hz.1.2 _ hz.2 _ _
  -- injectivity of `dψ`
  have hinjz : ∀ z ∈ A ×ˢ B, Function.Injective (mfderiv 𝓘(ℝ, 𝔽) (𝓡 n) ψ z) := by
    intro z hz
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have h2 : ξ.2 = 0 := by
      ext c
      have h := hD z hz ξ c
      rw [hξ, map_zero, zero_apply] at h
      simpa using h.symm
    have hsplit : ξ = (ξ.1, 0) := Prod.ext rfl h2
    have h1 : mfderiv 𝓘(ℝ, 𝔻) (𝓡 n) θ z.1 ξ.1 = 0 := by
      have h := hslice z hz ξ.1 ξ.1
      rw [← hsplit] at h
      simp only [hξ, map_zero] at h
      by_contra hne
      exact (g.pos _ _ hne).ne' h.symm
    exact Prod.ext (hθinj z.1 hz.1.1 (h1.trans (map_zero _).symm)) h2
  -- the base point
  let z0 : 𝔽 := (0, y0)
  have hz0 : z0 ∈ A ×ˢ B := by
    refine ⟨⟨hO0, ?_⟩, ?_⟩
    · change θ 0 ∈ W
      rw [hθ0]
      exact hxW
    · change y0 - y0 ∈ Metric.ball (0 : 𝔾) ε
      rw [sub_self]
      exact Metric.mem_ball_self hε
  have hψz0 : ψ z0 = x := by
    change Φ (θ 0) (y0 - y0) = x
    rw [sub_self, hθ0, hΦ0 x hxW]
  -- the inverse function theorem in the chart at `x`
  let e := extChartAt (𝓡 n) x
  have hFc : ContMDiffAt 𝓘(ℝ, 𝔽) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (e ∘ ψ) z0 :=
    (contMDiffAt_extChartAt (I := 𝓡 n) (x := x)).comp_of_eq
      (hψ.contMDiffAt (hAB.mem_nhds hz0)) hψz0
  have hFcd : ContDiffAt ℝ ∞ (e ∘ ψ) z0 := contMDiffAt_iff_contDiffAt.mp hFc
  have hFdiff : DifferentiableAt ℝ (e ∘ ψ) z0 := hFcd.differentiableAt (by simp)
  have hFinj : Function.Injective (fderiv ℝ (e ∘ ψ) z0) := by
    have hm : mfderiv 𝓘(ℝ, 𝔽) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (e ∘ ψ) z0 =
        fderiv ℝ (e ∘ ψ) z0 := hFdiff.hasFDerivAt.hasMFDerivAt.mfderiv
    have he : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x :=
      (contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞) (x := x)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_of_eq (I := 𝓘(ℝ, 𝔽)) (I' := 𝓡 n)
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (g := e) (f := ψ) he (hψd z0 hz0) hψz0
    have hsrc : ψ z0 ∈ (extChartAt (𝓡 n) x).source := by
      rw [hψz0]
      exact mem_extChartAt_source x
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 n) hsrc
    have hA : Function.Injective
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (ψ z0)) := by
      rw [← hL]
      exact L.injective
    rw [← hm, hcomp]
    intro a b hab
    exact hinjz z0 hz0 (hA hab)
  have hdim : Module.finrank ℝ 𝔽 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  have : ContinuousSMul ℝ 𝔽 := Prod.continuousSMul
  let Lc : 𝔽 ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((fderiv ℝ (e ∘ ψ) z0).toLinearMap.linearEquivOfInjective
      hFinj hdim).toContinuousLinearEquiv
  have hFd : HasFDerivAt (e ∘ ψ) (Lc : 𝔽 →L[ℝ] EuclideanSpace ℝ (Fin n)) z0 := by
    have hcoe : (Lc : 𝔽 →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ (e ∘ ψ) z0 := by
      exact ContinuousLinearMap.ext fun v => rfl
    rw [hcoe]
    exact hFdiff.hasFDerivAt
  let P := hFcd.toOpenPartialHomeomorph (e ∘ ψ) hFd (by simp)
  have hPcoe : (P : 𝔽 → EuclideanSpace ℝ (Fin n)) = e ∘ ψ := rfl
  let V : Set 𝔽 := ((A ×ˢ B) ∩ ψ ⁻¹' e.source) ∩ P.source
  have hVo : IsOpen V :=
    (hψ.continuousOn.isOpen_inter_preimage hAB (isOpen_extChartAt_source x)).inter
      P.open_source
  have hVsub : V ⊆ A ×ˢ B := fun z hz => hz.1.1
  have hz0V : z0 ∈ V := ⟨⟨hz0, by
    change ψ z0 ∈ e.source
    rw [hψz0]
    exact mem_extChartAt_source x⟩, hFcd.mem_toOpenPartialHomeomorph_source hFd (by simp)⟩
  refine ⟨V, hVo, ψ, hψ.mono hVsub, ?_, ?_, ⟨z0, hz0V, hψz0⟩, fun z hz => hinjz z (hVsub hz),
    fun z hz a => hcoordψ z (hVsub hz) a, ?_, ?_⟩
  · intro z hz z' hz' h
    apply P.injOn hz.2 hz'.2
    rw [hPcoe, Function.comp_apply, Function.comp_apply, h]
  · have hPV : IsOpen (P '' V) := P.isOpen_image_of_subset_source hVo (fun z hz => hz.2)
    have heq : ψ '' V = e.source ∩ e ⁻¹' (P '' V) := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz.1.2, z, hz, rfl⟩
      · rintro ⟨hq, z, hz, hPz⟩
        refine ⟨z, hz, e.injOn hz.1.2 hq ?_⟩
        rw [← hPz]
        rfl
    rw [heq]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hPV
  · intro z hz v w
    have hz' := hVsub hz
    constructor
    · rw [hpair z hz' (0, v.2) w.2]
      simp [PiLp.inner_apply, mul_comm]
    · rw [hpair z hz' (v.1, 0) w.2]
      simp
  · intro z hz z' hz' hzz' v w
    rw [hslice z (hVsub hz) v w, hslice z' (hVsub hz') v w, hzz']

/-- **The local de Rham splitting, over the translation child alone.** -/
theorem parallelCoordinatesLocalSplit_of_translationGen {n k : ℕ}
    (htrans : ParallelCoordinatesTranslationStatementGen'.{u} n k) :
    ParallelCoordinatesLocalSplitStatementGen'.{u} n k :=
  parallelCoordinatesLocalSplit_of_childrenGen (parallelCoordinatesLevelChartGen n k) htrans

end RicciFlow.Bamler.Structure
