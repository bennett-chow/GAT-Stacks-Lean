/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatChartDistanceProof
import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.CurvatureBound
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Coordinates
import DifferentialGeometry.Geometry.Metric.Coordinates.FiberExpansion
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-! # (β1a-1a-i) flat metrics are locally Euclidean (Riemann's theorem)

Proves the frozen `FlatIsometricChartStatement` (`FlatChartDistanceChildren.lean`) and hence
`FlatChartDistanceStatement` (through `flatChartDistance_of_children`,
`FlatChartDistanceProof.lean`).

## Route (local Jacobi fields; no completeness, no metric extension)

The dependency's radial-flat theorems use the *intrinsic* exponential map of a complete manifold.
Its *local* exponential map `expMap g p` on the open star-shaped domain `expDomain g p` already
carries the radial Jacobi-field calculus for incomplete manifolds (`radialJacobiField`,
`radialJacobiField_one`, `isJacobiAt_radialJacobiField`, used there for conjugate points).

1. `riemannOp_eq_zero_of_metricRm04At`: `Rm = 0` gives `R(X, Y)W = 0`.
2. `expMap_mfderiv_inner_of_flat`: for `x ∈ expDomain g p`, `d(exp_p)_x` is a linear isometry
   `T_pM → T_{exp x}M`. Along `γ(t) = exp_p(t x)` take a parallel orthonormal frame `F_i` on
   `[-ε, 1 + ε]`. With `R = 0`, `t F_i(t)` is a Jacobi field with the same initial data as the
   radial Jacobi field `J_i` with `J_i'(0) = F_i(0)`, so `d(exp_p)_x F_i(0) = J_i(1) = F_i(1)`
   (`jacobi_unique`). Orthonormal frames go to orthonormal frames, so `d(exp_p)_x` is isometric.
3. `framedExpMap_inner_of_flat`: composing with the orthonormal frame `normalFrame g p`,
   the framed exponential map `F` satisfies `g(dF a, dF b) = ⟨a, b⟩` on its domain.
4. `flatIsometricChart`: `F` is smooth with invertible differential near `0`; the smooth inverse
   function theorem gives a smooth partial diffeomorphism `Φ` agreeing with `F`, and `Ψ = Φ⁻¹`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology RealInnerProductSpace
universe u
namespace RicciFlow.Bamler.Structure

namespace FlatIsoChart

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
/-- **Child 1: flatness gives a vanishing Riemann operator.** If the `(0,4)` curvature tensor
vanishes, then `R(X, Y)W = 0`, since `|R(X, Y)W|² = Rm(X, Y, W, R(X, Y)W) = 0`.

*Route.* `rm04_eq_inner_riem` and positivity of `g`. *Size.* 10 lines.
*Refute note.* True: `R(X,Y)W` is determined by its `g`-pairings with all vectors. -/
theorem riemannOp_eq_zero_of_metricRm04At (g : SmoothRiemannianMetric I M)
    (hflat : ∀ x, metricRm04At (I := I) g x = 0) (x : M) (X Y W : TangentSpace I x) :
    riemannOp (LeviCivita (I := I) g) x X Y W = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let R := riemannOp (LeviCivita (I := I) g) x X Y W
  have hinner : g.inner x R R = 0 := by
    rw [← DifferentialGeometry.rm04_eq_inner_riem (I := I) g x X Y W R]
    rw [metricRm04StandardAt_apply, hflat x]
    rfl
  by_contra hR
  exact (ne_of_gt (g.pos x R hR)) hinner

/-- An open set containing `[0, 1]` contains some `[-ε, 1 + ε]`. -/
theorem exists_Icc_subset_of_isOpen {U : Set ℝ} (hU : IsOpen U) (hsub : Icc (0 : ℝ) 1 ⊆ U) :
    ∃ ε > 0, Icc (-ε) (1 + ε) ⊆ U := by
  obtain ⟨ε₀, hε₀, h₀⟩ := Metric.isOpen_iff.mp hU 0 (hsub ⟨le_rfl, zero_le_one⟩)
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.mp hU 1 (hsub ⟨zero_le_one, le_rfl⟩)
  have hm0 : min ε₀ ε₁ ≤ ε₀ := min_le_left _ _
  have hm1 : min ε₀ ε₁ ≤ ε₁ := min_le_right _ _
  have hmpos : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  refine ⟨min ε₀ ε₁ / 2, by positivity, ?_⟩
  intro t ht
  rcases lt_or_ge t 0 with h | h
  · apply h₀
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h]
    linarith [ht.1]
  rcases le_or_gt t 1 with h' | h'
  · exact hsub ⟨h, h'⟩
  · apply h₁
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [ht.2]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
/-- Transport of `g`-pairings along an equality of base points. -/
theorem inner_congr_pt (g : SmoothRiemannianMetric I M) {q q' : M} (h : q' = q)
    {a b a' b' : E} (ha : a' = a) (hb : b' = b) :
    g.inner q a b = g.inner q' a' b' := by
  subst h ha hb
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
/-- A linear map sending one orthonormal frame to another is a linear isometry. -/
theorem inner_map_eq_of_orthonormal (g : SmoothRiemannianMetric I M) {p q : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι → TangentSpace I p) (f : ι → TangentSpace I q)
    (hONe : ∀ i j, g.inner p (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hONf : ∀ i j, g.inner q (f i) (f j) = if i = j then (1 : ℝ) else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I p))
    (D : TangentSpace I p →L[ℝ] TangentSpace I q) (hD : ∀ i, D (e i) = f i)
    (v w : TangentSpace I p) :
    g.inner q (D v) (D w) = g.inner p v w := by
  obtain ⟨c, rfl⟩ : ∃ c : ι → ℝ, v = ∑ i, c i • e i :=
    ⟨_, gON_expand (I := I) g p e hONe hcard v⟩
  obtain ⟨c', rfl⟩ : ∃ c : ι → ℝ, w = ∑ i, c i • e i :=
    ⟨_, gON_expand (I := I) g p e hONe hcard w⟩
  simp only [map_sum, map_smul, hD, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hONe, hONf]

/-- **Child 2: on a flat manifold the local exponential map is a radial isometry.** For
`x ∈ expDomain g p`, `g(d(exp_p)_x v, d(exp_p)_x w) = g_p(v, w)`.

*Route.* Parallel orthonormal frame `F_i` along `γ(t) = exp_p(t x)` on `[-ε, 1 + ε]`
(`exists_parallel_frame_on_Icc`); with `R = 0`, `t F_i(t)` and the radial Jacobi field `J_i`
with `J_i'(0) = F_i(0)` agree (`jacobi_unique`), so `d(exp_p)_x F_i(0) = F_i(1)`.
*Size.* 120 lines. *Refute note.* True: the local form of
`expMapIntrinsic_mfderiv_inner_of_radial_curvature_zero`; only curvature along `γ` is used. -/
theorem expMap_mfderiv_inner_of_flat (g : SmoothRiemannianMetric I M)
    (hR : ∀ (y : M) (X Y W : TangentSpace I y), riemannOp (LeviCivita (I := I) g) y X Y W = 0)
    (p : M) (x : E) (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (v w : E) :
    g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (mfderiv 𝓘(ℝ, E) I (fun u : E => expMap (I := I) g p (show TangentSpace I p from u))
          x v)
        (mfderiv 𝓘(ℝ, E) I (fun u : E => expMap (I := I) g p (show TangentSpace I p from u))
          x w) =
      g.inner p v w := by
  classical
  let γ : ℝ → M := fun u => expMap (I := I) g p (show TangentSpace I p from u • x)
  let U : Set ℝ := {t | (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p}
  have hU : IsOpen U :=
    (isOpen_expDomain (I := I) g p).preimage
      (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => x)))
  have hseg01 : Icc (0 : ℝ) 1 ⊆ U := fun t ht => smul_mem_expDomain hx ht
  obtain ⟨ε, hε, hseg⟩ := exists_Icc_subset_of_isOpen hU hseg01
  have hγU : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U := by
    have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => t • x) := by
      rw [contMDiff_iff_contDiff]
      exact contDiff_id.smul contDiff_const
    exact (contMDiffOn_expMap (I := I) g p).comp hline.contMDiffOn (fun _ ht => ht)
  have hab : -ε ≤ 1 + ε := by linarith
  obtain ⟨basis, hON0⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (γ (-ε))
  obtain ⟨F, -, hFdiff, hFpar, hFON⟩ := exists_parallel_frame_on_Icc (I := I) g γ
    (hγU.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)) hU hab hseg (⇑basis) hON0
  have hne : Nonempty (Fin (Module.finrank ℝ (TangentSpace I (γ (-ε))))) := by
    have hfin : Module.finrank ℝ (TangentSpace I (γ (-ε))) ≠ 0 := by
      change Module.finrank ℝ E ≠ 0
      exact NeZero.out
    exact Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hfin)
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-ε) (1 + ε) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnhds : ∀ t ∈ Icc (0 : ℝ) 1, Icc (-ε) (1 + ε) ∈ 𝓝 t :=
    fun t ht => Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hZcov : ∀ i, ∀ t ∈ Icc (-ε) (1 + ε),
      covDerivAlong (I := I) g γ (fun s => s • F i s) t = F i t := by
    intro i t ht
    rw [covDerivAlong_smulFun (I := I) g γ (fun s : ℝ => s) (F i) t differentiableAt_id
      (hFdiff i t ht), hFpar i t ht]
    simp
  have hZev : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ s in 𝓝 t, covDerivAlong (I := I) g γ (fun s => s • F i s) s = F i s := by
    intro i t ht
    filter_upwards [hnhds t ht] with s hs
    exact hZcov i s hs
  have hJZ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      radialJacobiField (I := I) g p x (F i 0) t = (fun s => s • F i s) t := by
    intro i
    refine jacobi_unique (I := I) (n := 2) (by norm_num) g γ (b := 1) F
      (radialJacobiField (I := I) g p x (F i 0)) (fun s => s • F i s) le_rfl
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ zero_le_one ?_ ?_
    · intro t ht
      exact (hγU.contMDiffAt (hU.mem_nhds (hseg01 ht))).of_le
        (by decide : (2 : WithTop ℕ∞) ≤ ∞)
    · exact fun j t ht => hFdiff j t (hIcc t ht)
    · exact fun j t ht => hFpar j t (hIcc t ht)
    · exact fun t ht => hFON t (hIcc t ht)
    · exact fun t _ => (Fintype.card_fin _).trans rfl
    · exact fun t ht => differentiableAt_chartRep_radialJacobiField (I := I) g p x _ (hseg01 ht)
    · intro t ht
      rw [chartRepAt_smulFun]
      exact differentiableAt_id.smul (hFdiff i t (hIcc t ht))
    · exact fun t ht =>
        differentiableAt_chartRep_covDerivAlong_radialJacobiField (I := I) g p x _ (hseg01 ht)
    · intro t ht
      rw [(chartRepAt_eventuallyEq_of_eventuallyEq (I := I) γ (hZev i t ht)).differentiableAt_iff]
      exact hFdiff i t (hIcc t ht)
    · exact fun t ht => isJacobiAt_radialJacobiField (I := I) g p x _ (hseg01 ht)
    · intro t ht
      unfold IsJacobiAt
      rw [covDerivAlong_congr_of_eventuallyEq (I := I) g γ (hZev i t ht),
        hFpar i t (hIcc t ht), hR, add_zero]
    · intro t _ j k
      rw [hR]
      simp
    · simp only [zero_smul]
      exact radialJacobiField_zero (I := I) g p x _
    · rw [hZcov i 0 (hIcc 0 ⟨le_rfl, zero_le_one⟩)]
      exact covDerivAlong_radialJacobiField_zero (I := I) g p x (F i 0)
  let D : TangentSpace I (γ 0) →L[ℝ] TangentSpace I (γ 1) :=
    mfderiv 𝓘(ℝ, E) I (fun u : E => expMap (I := I) g p (show TangentSpace I p from u)) x
  have hD : ∀ i, D (F i 0) = F i 1 := by
    intro i
    have h1 := hJZ i 1 ⟨zero_le_one, le_rfl⟩
    have h2 := radialJacobiField_one (I := I) g p x (F i 0) hx
    have h3 : (fun s : ℝ => s • F i s) 1 = F i 1 := one_smul ℝ _
    exact h2.symm.trans (h1.trans h3)
  have key := inner_map_eq_of_orthonormal (I := I) g (fun i => F i 0) (fun i => F i 1)
    (hFON 0 (hIcc 0 ⟨le_rfl, zero_le_one⟩)) (hFON 1 (hIcc 1 ⟨zero_le_one, le_rfl⟩))
    ((Fintype.card_fin _).trans rfl) D hD v w
  have hγ0 : γ 0 = p := by
    change expMap (I := I) g p (show TangentSpace I p from (0 : ℝ) • x) = p
    rw [zero_smul]
    exact expMap_zero (I := I) g p
  have hγ1 : γ 1 = expMap (I := I) g p (show TangentSpace I p from x) := by
    change expMap (I := I) g p (show TangentSpace I p from (1 : ℝ) • x) = _
    rw [one_smul]
  exact (inner_congr_pt g hγ1 rfl rfl).trans (key.trans (inner_congr_pt g hγ0.symm rfl rfl))

/-- **Child 3: the framed exponential map of a flat metric is an isometry from `ℝ^d`.**
For `z` in the framed domain, `g(dF_z a, dF_z b) = ⟨a, b⟩`, `F = framedExpMap g p`.

*Route.* `mfderiv_framedExpMap` (chain rule through `normalFrame`), Child 2, and
`normalFrame_inner`. *Size.* 10 lines. *Refute note.* True: `normalFrame g p` is
`g_p`-orthonormal. -/
theorem framedExpMap_inner_of_flat (g : SmoothRiemannianMetric I M)
    (hR : ∀ (y : M) (X Y W : TangentSpace I y), riemannOp (LeviCivita (I := I) g) y X Y W = 0)
    (p : M) {z : E} (hz : normalFrame (I := I) g p z ∈ expDomain (I := I) g p) (a b : E) :
    g.inner (framedExpMap (I := I) g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap (I := I) g p) z a)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap (I := I) g p) z b) = ⟪a, b⟫ := by
  have key := expMap_mfderiv_inner_of_flat (I := I) g hR p (normalFrame (I := I) g p z) hz
    (normalFrame (I := I) g p a) (normalFrame (I := I) g p b)
  rw [normalFrame_inner] at key
  rw [mfderiv_framedExpMap (I := I) g p hz]
  exact key

end FlatIsoChart

open FlatIsoChart in
/-- **(β1a-1a-i) Riemann's theorem: flat metrics are locally Euclidean.** Proves the frozen
`FlatIsometricChartStatement`: the inverse of the framed exponential map at `x₀`, restricted by
the smooth inverse function theorem, is a smooth chart with `g = Ψ^* δ`. -/
theorem flatIsometricChart : FlatIsometricChartStatement.{u} := by
  intro d _ M _ _ _ _ g hflat x₀
  have hR := riemannOp_eq_zero_of_metricRm04At (I := 𝓡 d) g hflat
  let F : EuclideanSpace ℝ (Fin d) → M := framedExpMap (I := 𝓡 d) g x₀
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | normalFrame (I := 𝓡 d) g x₀ z ∈ expDomain (I := 𝓡 d) g x₀}
  have hUo : IsOpen U :=
    (isOpen_expDomain (I := 𝓡 d) g x₀).preimage (normalFrame (I := 𝓡 d) g x₀).continuous
  have h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := by
    change normalFrame (I := 𝓡 d) g x₀ 0 ∈ expDomain (I := 𝓡 d) g x₀
    rw [map_zero]
    exact zero_mem_expDomain (I := 𝓡 d) g x₀
  have hsmooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞ F U :=
    fun z hz => (contMDiffAt_framedExpMap (I := 𝓡 d) g x₀ hz).contMDiffWithinAt
  have hiso : ∀ z ∈ U, ∀ a b : EuclideanSpace ℝ (Fin d),
      g.inner (F z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) F z a)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) F z b) = ⟪a, b⟫ :=
    fun z hz a b => framedExpMap_inner_of_flat (I := 𝓡 d) g hR x₀ hz a b
  have hinj : ∀ z ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) F z) := by
    intro z hz
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h := hiso z hz a a
    rw [ha, map_zero] at h
    exact (inner_self_eq_zero (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).mp h.symm
  have hinv : ∀ z ∈ U,
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) z F)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) z z)).IsInvertible := by
    intro z hz
    have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) F z :=
      (hsmooth.contMDiffAt (hUo.mem_nhds hz)).mdifferentiableAt (by simp)
    refine hmd.isInvertible_mfderiv_iff.mp ?_
    have hDinj := hinj z hz
    have hDsurj : Function.Surjective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) F z) :=
      LinearMap.surjective_of_injective hDinj
    exact ⟨ContinuousLinearEquiv.ofBijective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) F z)
      (LinearMap.ker_eq_bot.mpr hDinj) (LinearMap.range_eq_top.mpr hDsurj), rfl⟩
  obtain ⟨Φ, h0Φ, hΦU, hEq⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty
      hUo h0U hsmooth hinv
  have hΦ0 : Φ 0 = x₀ := by
    rw [← hEq h0Φ]
    change expMap (I := 𝓡 d) g x₀ (normalFrame (I := 𝓡 d) g x₀ 0) = x₀
    rw [map_zero]
    exact expMap_zero (I := 𝓡 d) g x₀
  refine ⟨Φ.symm, ?_, ?_⟩
  · change x₀ ∈ Φ.target
    rw [← hΦ0]
    exact Φ.toOpenPartialHomeomorph.map_source h0Φ
  · intro y hy v w
    change y ∈ Φ.target at hy
    have hz : Φ.symm y ∈ Φ.source := Φ.toOpenPartialHomeomorph.map_target hy
    have hΦz : Φ (Φ.symm y) = y := Φ.toOpenPartialHomeomorph.right_inv hy
    have hFz : F (Φ.symm y) = y := (hEq hz).trans hΦz
    have hDF : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) F (Φ.symm y) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Φ (Φ.symm y) :=
      (hEq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hz)).mfderiv_eq
    have hd : Φ.toOpenPartialHomeomorph.MDifferentiable
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) :=
      ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩
    have hc : ∀ u : EuclideanSpace ℝ (Fin d),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Φ (Φ.symm y)
          (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Φ.symm y u) = u :=
      fun u => congrArg (fun D => D u) (hd.comp_symm_deriv hy)
    have key := hiso (Φ.symm y) (hΦU hz)
      (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Φ.symm y v)
      (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Φ.symm y w)
    have e1 : ∀ u : EuclideanSpace ℝ (Fin d),
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) F (Φ.symm y)
          (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Φ.symm y u) :
            EuclideanSpace ℝ (Fin d)) = u := by
      intro u
      have h := congrArg
        (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
          L (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Φ.symm y u)) hDF
      exact h.trans (hc u)
    exact (inner_congr_pt g hFz (e1 v) (e1 w)).trans key

/-- **(β1a-1a) flat charts are distance-Euclidean**, with no remaining child. -/
theorem flatChartDistance : FlatChartDistanceStatement.{u} :=
  flatChartDistance_of_children flatIsometricChart

end RicciFlow.Bamler.Structure
