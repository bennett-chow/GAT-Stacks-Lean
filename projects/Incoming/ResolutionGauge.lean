/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the outgoing endpoint on the common resolution.
-/
import ClassEndpoints
import ResolutionKahler
import Mathlib.Tactic.Ring

/-! # The endpoint correction on the whole resolution

Equality of the two classes provides a smooth ambient primitive on the
outgoing model. Compose it with the resolution map before restricting
to the common open. The resulting correction is smooth even over the
exceptional set, where the map to the regular locus need not be defined.
-/

noncomputable section

open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck
open Projective

attribute [local instance] ComplexManifold.realIsManifold

variable {Y Z E M : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- Pull each coordinate of an ambient embedding back as a holomorphic
germ. The local real smooth representative then gives a smooth function
on the source of the point map. -/
theorem ambient_smooth_comp {β : Type*} [Fintype β] [DecidableEq β]
    {w : Y → β → ℂ} (pM : M → Y) (cpM : Continuous pM)
    (hh : ∀ x g, ProjectiveGerm w (pM x) g → ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ pM) x)
    {u : Y → ℝ} (hu : ∀ y, AmbientSmoothGerm w y u) :
    ContMDiff II 𝓘(ℝ) ∞ (u ∘ pM) := by
  intro x
  obtain ⟨m, C, P, hC, hP, he⟩ := hu (pM x)
  have hc : ContMDiffAt IC 𝓘(ℂ, Fin m → ℂ) ∞ (C ∘ pM) x := by
    apply contMDiffAt_pi_space.mpr
    intro i
    exact hh x _ (hC.1 i)
  have hr : ContMDiffAt II 𝓘(ℝ, Fin m → ℂ) ∞ (C ∘ pM) x := by
    rw [contMDiffAt_iff] at hc ⊢
    refine ⟨hc.1, ?_⟩
    simpa only [mfld_simps] using hc.2.restrict_scalars ℝ
  refine (hP.self_of_nhds.contMDiffAt.comp x hr).congr_of_eventuallyEq ?_
  filter_upwards [cpM.continuousAt.eventually he] with z hz
  exact hz.symm

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] {n : ℕ}

private theorem gauge_congr {u v : M → ℝ} (hu : ContMDiff II 𝓘(ℝ) ∞ u)
    (hv : ContMDiff II 𝓘(ℝ) ∞ v) (e : u = v) :
    manifoldDdc J u hu = manifoldDdc J v hv := by
  subst v
  rfl

set_option maxHeartbeats 550000 in
-- Comparing pullbacks requires passing from complex charts to real tangent maps.
private theorem gauge_pullback (k : M → V) (hk : ContMDiff IC IC ∞ k)
    (A₀ B₀ χ : Form E V 2) (T : ℝ) (b : C^∞⟮II, V; ℝ⟯)
    (hb : B₀ = A₀ + T • χ + manifoldDdc J b b.contMDiff) :
    let ck := SchwarzPotential.contMDiff_real_of_complex hk
    pullback k ck B₀ = pullback k ck A₀ - (2 * T) • ((-(1 / 2 : ℝ)) • pullback k ck χ) +
      manifoldDdc J (b ∘ k) (b.contMDiff.comp ck) := by
  intro ck
  rw [hb, pullback_add, pullback_add, pullback_smul,
    pullback_manifoldDdc J J ck
      (fun x v => canonicalRealTangentJ_mfderiv (hk.mdifferentiable (by simp) x) v),
    smul_smul, show (2 * T) * (-(1 / 2 : ℝ)) = -T by ring, neg_smul, sub_neg_eq_add]

set_option maxHeartbeats 1100000 in
-- The exterior form identity compares two bundled smooth functions on an open subtype.
/-- On Ω the endpoint representative B differs from the affine background
by the complex Hessian of the restriction of a smooth function on M.
The factor of two is the one in the given Ricci flow time parameter. -/
theorem resolution_gauge (p : Y → Z) (f : Y → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f) (lab : V → Y) (pM : M → Y) (cpM : Continuous pM)
    (hh : ∀ x g, ProjectiveGerm (fun y => (f y).rep) (pM x) g →
      ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ pM) x)
    (Ω : TopologicalSpace.Opens M) (k : Ω → V) (hk : ContMDiff IC IC ∞ k)
    (compat : ∀ x : Ω, lab (k x) = pM x.val)
    (A B : Form E M 2) (A₀ B₀ χ : Form E V 2) (T : ℝ)
    (hclass : let D := ambientDdc (F := E) p f hf (p ∘ lab)
              D.mkQ B₀ = D.mkQ A₀ + T • D.mkQ χ)
    (hA : pullback (Subtype.val : Ω → M) contMDiff_subtype_val A =
      pullback k (SchwarzPotential.contMDiff_real_of_complex hk) A₀)
    (hB : pullback (Subtype.val : Ω → M) contMDiff_subtype_val B =
      pullback k (SchwarzPotential.contMDiff_real_of_complex hk) B₀) :
    ∃ b₁ : C^∞⟮II, M; ℝ⟯,
      let j := (Subtype.val : Ω → M)
      let R := fun w : Form E M 2 => pullback j contMDiff_subtype_val w
      let ρplus := (-(1 / 2 : ℝ)) • pullback k (SchwarzPotential.contMDiff_real_of_complex hk) χ
      R B = R A - (2 * T) • ρplus +
        manifoldDdc J (b₁ ∘ j) (b₁.contMDiff.comp contMDiff_subtype_val) := by
  let D := ambientDdc (F := E) p f hf (p ∘ lab)
  have he : D.mkQ B₀ = D.mkQ (A₀ + T • χ) := by
    rw [map_add, map_smul]
    exact hclass
  obtain ⟨b₀, b, hs, eb, hb⟩ := (class_primitive p f hf (p ∘ lab) B₀ (A₀ + T • χ)).mp he
  let b₁ : C^∞⟮II, M; ℝ⟯ := ⟨(b₀ ∘ p) ∘ pM, ambient_smooth_comp pM cpM hh hs⟩
  refine ⟨b₁, ?_⟩
  intro j R ρplus
  have ck := SchwarzPotential.contMDiff_real_of_complex hk
  have hfun : b ∘ k = b₁ ∘ j := by
    funext x
    exact (congrFun eb (k x)).trans (congrArg (b₀ ∘ p) (compat x))
  have hd := gauge_congr (b.contMDiff.comp ck)
    (b₁.contMDiff.comp (show ContMDiff II II ∞ j from contMDiff_subtype_val)) hfun
  exact hB.trans ((gauge_pullback k hk A₀ B₀ χ T b hb).trans
    (congrArg₂ (· + ·) (congrArg (fun Z : Form E Ω 2 => Z - (2 * T) • ρplus) hA.symm) hd))

end MMPCheck
end
