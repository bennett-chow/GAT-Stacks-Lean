/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.NormalChart
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Using the potential as the axial coordinate of a complete spherical collar

Strict transverse derivative makes the angle-preserving height map a local
diffeomorphism. Strict monotonicity on each fiber also gives global injectivity.
-/

noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology.Manifold
namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

private local instance : Nonempty S :=
  ⟨⟨NormalEndChart.north, mem_sphere_zero_iff_norm.mpr NormalEndChart.norm_north⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]

set_option backward.isDefEq.respectTransparency false in
/-- Reparametrize the entire open neck by angle and actual potential. The
image contains the whole compact spherical slice at the bracketed height. -/
theorem exists_transverse_height_coordinates
    (Φ : PartialDiffeomorph P I₄ (S × ℝ) M ∞) (f : C^∞⟮I₄, M; ℝ⟯)
    {l r c : ℝ} (hlr : l < r)
    (hband : ∀ θ : S, ∀ s ∈ Icc l r, (θ, s) ∈ Φ.source)
    (haxis : ∀ θ : S, ∀ s ∈ Ioo l r, 0 < deriv (fun t => f (Φ (θ, t))) s)
    (hends : ∀ θ : S, f (Φ (θ, l)) < c ∧ c < f (Φ (θ, r)))
    : let U := {q : S × ℝ | q.2 ∈ Ioo l r}
      let T (q : S × ℝ) := (q.1,f (Φ q))
      ∃ H : PartialDiffeomorph P P (S × ℝ) (S × ℝ) ∞, H.source = U ∧ H.target = T '' U ∧
        (H : S × ℝ → S × ℝ) = T ∧ ∀ θ : S, ∃ s ∈ Ioo l r, f (Φ (θ,s)) = c := by
  classical
  let U := {q : S × ℝ | q.2 ∈ Ioo l r}
  let u (q : S × ℝ) := f (Φ q)
  let T (q : S × ℝ) := (q.1, u q)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have hsub : U ⊆ Φ.source := fun q hq => hband q.1 q.2 (Ioo_subset_Icc_self hq)
  have hu (q) (hq : q ∈ U) : ContMDiffAt P 𝓘(ℝ) ∞ u q :=
    f.contMDiff.contMDiffAt.comp q (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hsub hq)))
  have hT : ContMDiffOn P P ∞ T U := fun q hq =>
    (contMDiffAt_fst.prodMk (hu q hq)).contMDiffWithinAt
  have hcont (θ : S) : ContinuousOn (fun t => u (θ,t)) (Icc l r) := by
    apply (f.contMDiff.continuous.comp_continuousOn Φ.contMDiffOn.continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn
    exact fun t ht => hband θ t ht
  have hmono (θ : S) : StrictMonoOn (fun t => u (θ,t)) (Icc l r) :=
    strictMonoOn_of_deriv_pos (convex_Icc l r) (hcont θ)
      (fun s hs => haxis θ s (by simpa only [interior_Icc] using hs))
  have hloc : IsLocalDiffeomorphOn P P ∞ T U := by
    rintro ⟨q,hq⟩
    have hdu := (hu q hq).mdifferentiableAt (by simp)
    have hdt := ((mdifferentiableAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ))).hasMFDerivAt.prodMk
      hdu.hasMFDerivAt).mfderiv
    let D : (Euc 3 × ℝ) →L[ℝ] (Euc 3 × ℝ) := mfderiv P P T q
    have hD : Injective D := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      have he : mfderiv P P T q v = 0 := hv
      rw [hdt, mfderiv_fst] at he
      have h₁ : v.1 = 0 := congrArg Prod.fst he
      have h₂ : mfderiv P 𝓘(ℝ) u q v = 0 := congrArg Prod.snd he
      rw [mfderiv_prod_eq_add_apply hdu, h₁, map_zero, zero_add] at h₂
      have hval : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => u (q.1,s)) q.2 v.2 =
          deriv (fun s => u (q.1,s)) q.2 * v.2 := by
        rw [mfderiv_eq_fderiv]
        exact fderiv_eq_deriv_mul (𝕜 := ℝ) (f := fun s => u (q.1,s))
      rw [hval] at h₂
      exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_left (haxis q.1 q.2 hq).ne')
    let e : (Euc 3 × ℝ) ≃L[ℝ] (Euc 3 × ℝ) :=
      (D.toLinearMap.linearEquivOfInjective hD rfl).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hU hq hT ⟨e, rfl⟩
  have hTi : InjOn T U := by
    rintro ⟨θ,s⟩ hs ⟨θ',s'⟩ hs' he
    have hθ : θ = θ' := congrArg Prod.fst he
    subst θ'
    exact Prod.ext rfl ((hmono θ).injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs')
      (congrArg Prod.snd he))
  obtain ⟨H,hHs,hHt,hH⟩ := exists_partialDiffeomorph_of_injOn hU hloc hTi
  exact ⟨H,hHs,hHt,hH,fun θ => intermediate_value_Ioo hlr.le (hcont θ) (hends θ)⟩

end BryantBlueprint
