/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-!
# The Laplacian of a metric family commutes with local isometries

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1: the display
`Δ_{g_{1,t}} u_{1,t} = (Δ_{g_{2,t}} u_{2,t}) ∘ χ_t` when `u_{1,t} = u_{2,t} ∘ χ_t` and `χ_t` is
an isometry.

`laplacianAt_leviCivitaFamily_comp`: let `χ : M → N` be a `C^∞` local diffeomorphism on an open
set `U` with `χ^* h_t = g_t` on `U`. For every smooth `f : N → ℝ` and `x ∈ U`, the Laplacian of
the Levi-Civita family (`leviCivitaFamily`, the metric-connection family used by the classical
heat equation `IsHeatOn`) satisfies `Δ_{g_t}(f ∘ χ)(x) = (Δ_{h_t} f)(χ x)`. The proof matches
DifferentialGeometry's `laplacian_eq_of_partialDiffeomorph_inner` with a local inverse of `χ`.
-/

open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]

/-- **The Laplacian commutes with local isometries.** Let `χ : M → N` be a `C^∞` local
diffeomorphism on an open set `U` with `χ^* h_t = g_t` on `U`, and `f : N → ℝ` smooth. Then
for `x ∈ U`, `Δ_{g_t}(f ∘ χ)(x) = (Δ_{h_t} f)(χ x)` for the Levi-Civita families of `g` and
`h`. -/
theorem laplacianAt_leviCivitaFamily_comp (g : ℝ → SmoothRiemannianMetric I M)
    (h : ℝ → SmoothRiemannianMetric J N) (t : ℝ) {χ : M → N} {U : Set M} (hU : IsOpen U)
    (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hinner : ∀ a ∈ U, ∀ v w : TangentSpace I a,
      (h t).inner (χ a) (mfderiv I J χ a v) (mfderiv I J χ a w) = (g t).inner a v w)
    {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : x ∈ U) :
    laplacianAt (leviCivitaFamily g) t (f ∘ χ) x =
      laplacianAt (leviCivitaFamily h) t f (χ x) := by
  obtain ⟨Φ, hxΦ, hEq⟩ := hχ ⟨x, hx⟩
  have hsrc : Φ.source ∈ 𝓝 x := Φ.open_source.mem_nhds hxΦ
  have hχΦ : χ =ᶠ[𝓝 x] Φ := Filter.eventually_of_mem hsrc fun y hy => hEq hy
  have hΦx : Φ x = χ x := (hEq hxΦ).symm
  -- smoothness of the two compositions at `x`
  have hΦsm : ContMDiffAt I J ∞ Φ x := Φ.contMDiffOn_toFun.contMDiffAt hsrc
  have hfΦ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f ∘ Φ) x := hf.contMDiffAt.comp x hΦsm
  have hfχ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f ∘ χ) x :=
    hfΦ.congr_of_eventuallyEq (hχΦ.fun_comp f)
  -- the inner products are preserved by `Φ` near `x`
  have hinnerΦ : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      (g t).inner y v w = (h t).inner (Φ y) (mfderiv I J Φ y v) (mfderiv I J Φ y w) := by
    filter_upwards [hsrc, hU.mem_nhds hx] with y hyΦ hyU
    intro v w
    have hev : χ =ᶠ[𝓝 y] Φ :=
      Filter.eventually_of_mem (Φ.open_source.mem_nhds hyΦ) fun z hz => hEq hz
    have hd : ∀ v : TangentSpace I y, (mfderiv I J χ y v : F) = mfderiv I J (Φ : M → N) y v := by
      intro v
      rw [hev.mfderiv_eq]
      rfl
    have h1 := (hinner y hyU v w).symm
    rw [hd v, hd w, hEq hyΦ] at h1
    exact h1
  change laplacian (LeviCivita (g t)) (g t) (f ∘ χ) x =
    laplacian (LeviCivita (h t)) (h t) f (χ x)
  rw [laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t) hfχ hfΦ (hχΦ.fun_comp f),
    ← hΦx]
  exact laplacian_eq_of_partialDiffeomorph_inner (g t) (h t) Φ hxΦ hinnerΦ
    (hf.contMDiffAt.of_le (by decide))

end RicciFlow.Geometry

end
