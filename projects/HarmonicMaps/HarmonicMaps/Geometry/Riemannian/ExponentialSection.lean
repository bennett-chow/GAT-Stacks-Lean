/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.Defs
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! # Exponentiating an actual section inside the same inverse branch

One source membership and differentiability give the actual endpoint derivative
and the same-log inverse identity as a neighborhood germ.
-/
noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exponentiating an actual differentiable tangent section inside a supplied
diagonal inverse branch is differentiable and recovers the SAME section under
the SAME logarithm on a neighborhood. -/
theorem mdifferentiableAt_exp_section_and_log_eventuallyEq
    (g : SmoothRiemannianMetric I M) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) n)
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    (V : (x : M) → TangentSpace I x) {q : M}
    (hV : MDifferentiableAt I I.tangent
      (fun x => (⟨x, V x⟩ : TangentBundle I M)) q)
    (hq : (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source) :
    MDifferentiableAt I I (fun x => expMap (I := I) g x (V x)) q ∧
      ∀ᶠ x in 𝓝 q,
        (⟨x, V x⟩ : TangentBundle I M) ∈ Φ.source ∧
        (x, expMap (I := I) g x (V x)) ∈ Φ.target ∧
        L x (expMap (I := I) g x (V x)) = V x := by
  have hnear : ∀ᶠ x in 𝓝 q,
      (⟨x, V x⟩ : TangentBundle I M) ∈ Φ.source :=
    hV.continuousAt.eventually (Φ.open_source.mem_nhds hq)
  have hcomp : MDifferentiableAt I (I.prod I)
      (fun x => Φ (⟨x, V x⟩ : TangentBundle I M)) q :=
    (Φ.mdifferentiableAt hn hq).comp q hV
  have hQgerm : (fun x => expMap (I := I) g x (V x)) =ᶠ[𝓝 q]
      (fun x => (Φ (⟨x, V x⟩ : TangentBundle I M)).2) := by
    filter_upwards [hnear] with x hx
    exact (congrArg Prod.snd (hforward _ hx)).symm
  refine ⟨hcomp.snd.congr_of_eventuallyEq hQgerm, ?_⟩
  filter_upwards [hnear] with x hx
  have hf : Φ (⟨x, V x⟩ : TangentBundle I M) =
      (x, expMap (I := I) g x (V x)) := hforward _ hx
  have ht : (x, expMap (I := I) g x (V x)) ∈ Φ.target := by
    rw [← hf]
    exact Φ.map_source hx
  refine ⟨hx, ht, ?_⟩
  apply TotalSpace.mk_injective (F := E) x
  calc
    (⟨x, L x (expMap (I := I) g x (V x))⟩ : TangentBundle I M) =
        Φ.symm (x, expMap (I := I) g x (V x)) := htotal _ ht
    _ = Φ.symm (Φ (⟨x, V x⟩ : TangentBundle I M)) := congrArg Φ.symm hf.symm
    _ = (⟨x, V x⟩ : TangentBundle I M) := Φ.left_inv hx

/-- Any connection differentiates the same branch identity as the original
section. The logarithm section's differentiability is derived from its germ
equality, rather than supplied as a separate premise. -/
theorem covariantDerivative_log_exp_section
    (g : SmoothRiemannianMetric I M) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) n)
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    (V : (x : M) → TangentSpace I x) {q : M}
    (hV : MDifferentiableAt I I.tangent
      (fun x => (⟨x, V x⟩ : TangentBundle I M)) q)
    (hq : (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov (fun x => L x (expMap (I := I) g x (V x))) q = cov V q := by
  obtain ⟨_, hnear⟩ := mdifferentiableAt_exp_section_and_log_eventuallyEq
    g hn Φ hforward L htotal V hV hq
  have hgerm : ∀ᶠ x in 𝓝 q, L x (expMap (I := I) g x (V x)) = V x :=
    hnear.mono fun _ hx => hx.2.2
  have hlog : MDifferentiableAt I I.tangent
      (fun x => (⟨x, L x (expMap (I := I) g x (V x))⟩ : TangentBundle I M)) q := by
    apply hV.congr_of_eventuallyEq
    filter_upwards [hgerm] with x hx
    exact congrArg (fun v : TangentSpace I x => (⟨x, v⟩ : TangentBundle I M)) hx
  exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hlog hV Filter.univ_mem hgerm

end DifferentialGeometry.Geometry.Riemannian.Exponential

end
