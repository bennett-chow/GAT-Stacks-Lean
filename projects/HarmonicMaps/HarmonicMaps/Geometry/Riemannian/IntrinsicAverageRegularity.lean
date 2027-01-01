/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageClosedSupport
import HarmonicMaps.Geometry.Riemannian.ExponentialSection
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Regularity of the same intrinsic average on closed active supports

The actual full vector sum and its exponential are C^n for n <= infinity,
including n = 0. Only closed-active endpoints need regularity. The supplied
raw inverse determines the same logarithm identity on a neighborhood.
Source: Chow--Jiang--Naber, Chapter6, intrinsic_average_regularity, V189.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

open Classical in
/-- The same full finite logarithm average and its actual exponential are C^n
at `q`. Only the indices whose closed weight supports contain `q` require
regularity and branch membership. The full source membership gives the
same-log inverse identity on a neighborhood, not only at the base point. -/
theorem contMDiffAt_finite_log_average_of_tsupport
    (g : SmoothRiemannianMetric I M) {n : WithTop ℕ∞}
    (hn_top : n ≤ ∞)
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    {ι : Type*} (s : Finset ι) (φ : ι → M → ℝ) (P : ι → M → M)
    {q : M}
    (hφ : ∀ i ∈ s, q ∈ tsupport (φ i) → ContMDiffAt I 𝓘(ℝ, ℝ) n (φ i) q)
    (hP : ∀ i ∈ s, q ∈ tsupport (φ i) → ContMDiffAt I I n (P i) q)
    (hpoint : ∀ i ∈ s, q ∈ tsupport (φ i) → (q, P i q) ∈ Φ.target) :
    let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
    let Q : M → M := fun x => expMap (I := I) g x (V x)
    (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source →
      ContMDiffAt I I.tangent n (fun x => (⟨x, V x⟩ : TangentBundle I M)) q ∧
      ContMDiffAt I I n Q q ∧
      ∀ᶠ x in 𝓝 q,
        (⟨x, V x⟩ : TangentBundle I M) ∈ Φ.source ∧
        (x, Q x) ∈ Φ.target ∧ L x (Q x) = V x := by
  classical
  let J := s.filter (fun i => q ∈ tsupport (φ i))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let VJ : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  dsimp only
  intro hVsource
  have hsmooth : ContMDiffOn (I.prod I) I.tangent ∞
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target :=
    Φ.symm.contMDiffOn.congr htotal
  have hsections (i : ι) (hi : i ∈ J) : ContMDiffAt I I.tangent n
      (fun x => (⟨x, L x (P i x)⟩ : TangentBundle I M)) q := by
    have his : i ∈ s := (Finset.mem_filter.mp hi).1
    have hqi : q ∈ tsupport (φ i) := (Finset.mem_filter.mp hi).2
    have ht : (q, P i q) ∈ Φ.target := hpoint i his hqi
    have hpair : ContMDiffAt (I.prod I) I.tangent n
        (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) (q, P i q) :=
      ((hsmooth (q, P i q) ht).contMDiffAt (Φ.open_target.mem_nhds ht)).of_le hn_top
    exact hpair.comp q (contMDiffAt_id.prodMk (hP i his hqi))
  have hVJ : ContMDiffAt I I.tangent n
      (fun x => (⟨x, VJ x⟩ : TangentBundle I M)) q := by
    apply ContMDiffAt.sum_section
    intro i hi
    exact (hφ i (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2).smul_section (hsections i hi)
  have hVgerm : ∀ᶠ x in 𝓝 q, V x = VJ x :=
    (finite_log_average_germs_filter_tsupport g L s φ P q).1
  have hV : ContMDiffAt I I.tangent n
      (fun x => (⟨x, V x⟩ : TangentBundle I M)) q := by
    apply hVJ.congr_of_eventuallyEq
    filter_upwards [hVgerm] with x hx
    exact congrArg (fun v : TangentSpace I x => (⟨x, v⟩ : TangentBundle I M)) hx
  have hnear : ∀ᶠ x in 𝓝 q,
      (⟨x, V x⟩ : TangentBundle I M) ∈ Φ.source :=
    hV.continuousAt.eventually (Φ.open_source.mem_nhds hVsource)
  have hcomp : ContMDiffAt I (I.prod I) n
      (fun x => Φ (⟨x, V x⟩ : TangentBundle I M)) q :=
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hVsource)).of_le hn_top).comp q hV
  have hQgerm : Q =ᶠ[𝓝 q]
      (fun x => (Φ (⟨x, V x⟩ : TangentBundle I M)).2) := by
    filter_upwards [hnear] with x hx
    exact (congrArg Prod.snd (hforward _ hx)).symm
  refine ⟨hV, hcomp.snd.congr_of_eventuallyEq hQgerm, ?_⟩
  filter_upwards [hnear] with x hx
  have hf : Φ (⟨x, V x⟩ : TangentBundle I M) = (x, Q x) := hforward _ hx
  have ht : (x, Q x) ∈ Φ.target := by
    rw [← hf]
    exact Φ.map_source hx
  refine ⟨hx, ht, ?_⟩
  apply TotalSpace.mk_injective (F := E) x
  calc
    (⟨x, L x (Q x)⟩ : TangentBundle I M) = Φ.symm (x, Q x) := htotal _ ht
    _ = Φ.symm (Φ (⟨x, V x⟩ : TangentBundle I M)) := congrArg Φ.symm hf.symm
    _ = (⟨x, V x⟩ : TangentBundle I M) := Φ.left_inv hx

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
