/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Defs
import DifferentialGeometry.Bundle.TangentSpace
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

/-!
# Actual slices of a parameterized exponential graph

An actual smooth exponential graph retaining time and center yields a smooth
partial diffeomorphism on each fixed fiber. Its source and target are exactly
the graph's corresponding slices. Inverse smoothness is checked in a genuine
tangent trivialization; no metric completeness or family norm instance is needed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Extract a genuine fixed-time, fixed-center smooth inverse directly from an
actual retained-base exponential graph; no slice inverse is supplied. -/
theorem exists_expMap_slice_diffeomorph_of_parameter_graph
    (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd))) (t : ℝ) (p : M) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Ψ.source = {v | (t, (⟨p, v⟩ : TangentBundle I M)) ∈ Φ.source} ∧
      Ψ.target = {y | (t, p, y) ∈ Φ.target} ∧
      Ψ.toFun = (fun v : E => expMap (g t) p v) := by
  let i : E → ℝ × TangentBundle I M := fun v => (t, ⟨p, v⟩)
  let j : M → ℝ × (M × M) := fun y => (t, p, y)
  let f : E → M := fun v => expMap (g t) p v
  let k : M → E := fun y => (Φ.invFun (j y)).2.snd
  let S := i ⁻¹' Φ.source
  let T := j ⁻¹' Φ.target
  have hi : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod I.tangent) ∞ i :=
    contMDiff_const.prodMk (contMDiff_tangentFiber p)
  have hj : ContMDiff I (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ j :=
    contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
  have hforward (v : E) : Φ.toFun (i v) = j (f v) := by rw [hF]
  have hrepr : ∀ y ∈ T, Φ.invFun (j y) = i (k y) := by
    intro y hy
    have heq := Φ.right_inv hy
    change Φ.toFun (Φ.invFun (j y)) = j y at heq
    rw [hF] at heq
    have ht := congrArg Prod.fst heq
    have hp := congrArg (fun z : ℝ × (M × M) => z.2.1) heq
    apply Prod.ext
    · exact ht
    · apply TotalSpace.ext
      · exact hp
      · rfl
  have hleft : ∀ v ∈ S, k (f v) = v := by
    intro v hv
    have h := Φ.left_inv hv
    rw [hforward] at h
    exact congrArg (fun z : ℝ × TangentBundle I M => (z.2.snd : E)) h
  have hright : ∀ y ∈ T, f (k y) = y := by
    intro y hy
    have h := Φ.right_inv hy
    change Φ.toFun (Φ.invFun (j y)) = j y at h
    rw [hrepr y hy, hforward] at h
    exact congrArg (fun z : ℝ × (M × M) => z.2.2) h
  have hmapS : MapsTo f S T := by
    intro v hv
    change j (f v) ∈ Φ.target
    rw [← hforward]
    exact Φ.map_source hv
  have hmapT : MapsTo k T S := by
    intro y hy
    change i (k y) ∈ Φ.source
    rw [← hrepr y hy]
    exact Φ.map_target hy
  have hf : ContMDiffOn 𝓘(ℝ, E) I ∞ f S := by
    have h := contMDiff_snd.comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn (Φ.contMDiffOn_toFun.comp hi.contMDiffOn (fun _ h => h)))
    exact h.congr (fun v _ => congrArg (fun z : ℝ × (M × M) => z.2.2) (hforward v).symm)
  have hk : ContMDiffOn I 𝓘(ℝ, E) ∞ k T := by
    let e := trivializationAt E (TangentSpace I) p
    have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
    let L : E ≃L[ℝ] E := e.continuousLinearEquivAt ℝ p hp
    have hcoord : ∀ y ∈ T, (e (Φ.invFun (j y)).2).2 = L (k y) := by
      intro y hy
      rw [hrepr y hy]
      exact (congrFun (e.continuousLinearEquivAt_apply ℝ p hp) (k y)).symm
    have hinv := contMDiff_snd.comp_contMDiffOn
      (Φ.contMDiffOn_invFun.comp hj.contMDiffOn (fun _ h => h))
    have hlocal := e.contMDiffOn.comp hinv (by
      intro y hy
      apply e.mem_source.mpr
      change (Φ.invFun (j y)).2.proj ∈ e.baseSet
      rw [hrepr y hy]
      exact hp)
    have hc := L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn hlocal)
    exact hc.congr (fun y hy =>
      (congrArg L.symm (hcoord y hy)).trans (L.symm_apply_apply (k y)) |>.symm)
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
    { toFun := f, invFun := k, source := S, target := T,
      map_source' := hmapS, map_target' := hmapT,
      left_inv' := hleft, right_inv' := hright,
      open_source := Φ.open_source.preimage hi.continuous,
      open_target := Φ.open_target.preimage hj.continuous,
      contMDiffOn_toFun := hf, contMDiffOn_invFun := hk }
  exact ⟨Ψ, rfl, rfl, rfl⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential
