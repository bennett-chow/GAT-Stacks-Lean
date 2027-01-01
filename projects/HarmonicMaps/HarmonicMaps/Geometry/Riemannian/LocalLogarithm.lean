/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Data.Bundle.DependentLift
import HarmonicMaps.Geometry.Riemannian.DiagonalExponential

/-! # A smooth logarithm on the whole target of an actual local inverse

The same original vector, actual domain and both inverse laws are retained.
-/
noncomputable section
open Bundle Filter Function Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A single actual diagonal inverse gives a jointly smooth dependent-fiber
logarithm family on its entire target. The same branch, original vector,
existence domain, and both local inverse laws are retained. -/
theorem exists_rawLocal_log_family
    (g : SmoothRiemannianMetric I M) (p : M) (u : TangentSpace I p)
    (hu : u ∈ expDomain (I := I) g p)
    (hvertical : Injective (mfderiv 𝓘(ℝ, E) I
      (fun w : E => expMap (I := I) g p (show TangentSpace I p from w)) (u : E))) :
    ∃ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      (⟨p, u⟩ : TangentBundle I M) ∈ Φ.source ∧
      (∀ z ∈ Φ.source, z.snd ∈ expDomain (I := I) g z.proj ∧
        Φ z = (z.proj, expMap (I := I) g z.proj z.snd)) ∧
      (p, expMap (I := I) g p u) ∈ Φ.target ∧
      ContMDiffOn (I.prod I) I.tangent ∞
        (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target ∧
      (∀ b ∈ Φ.target, (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b) ∧
      (∀ b ∈ Φ.target, L b.1 b.2 ∈ expDomain (I := I) g b.1 ∧
        expMap (I := I) g b.1 (L b.1 b.2) = b.2) ∧
      L p (expMap (I := I) g p u) = u ∧
      (∀ (x : M) (v : TangentSpace I x),
        (⟨x, v⟩ : TangentBundle I M) ∈ Φ.source →
        L x (expMap (I := I) g x v) = v) := by
  obtain ⟨Φ, hpΦ, hdom, hforward, hinverse, hpoint, horiginal⟩ :=
    exists_rawDiagonal_inverse_branch g p u hu hvertical
  obtain ⟨l, hl⟩ := Bundle.TotalSpace.exists_lift_eqOn_of_proj_eqOn
    (fun b : M × M => b.1) (fun b => Φ.symm b)
    (W := Φ.target) (fun b hb => (hinverse b hb).1)
  let L : (x : M) → M → TangentSpace I x := fun x y => l (x, y)
  have htotal (b : M × M) (hb : b ∈ Φ.target) :
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b := hl hb
  have hL : ContMDiffOn (I.prod I) I.tangent ∞
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target :=
    Φ.symm.contMDiffOn.congr htotal
  have hlog (b : M × M) (hb : b ∈ Φ.target) :
      L b.1 b.2 ∈ expDomain (I := I) g b.1 ∧
      expMap (I := I) g b.1 (L b.1 b.2) = b.2 := by
    have hsrc : (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) ∈ Φ.source := by
      rw [htotal b hb]
      exact Φ.map_target hb
    refine ⟨hdom _ hsrc, ?_⟩
    have hright : Φ (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = b := by
      rw [htotal b hb]
      exact Φ.right_inv hb
    exact congrArg Prod.snd ((hforward _ hsrc).symm.trans hright)
  have huL : L p (expMap (I := I) g p u) = u := by
    apply TotalSpace.mk_injective (F := E) p
    exact (htotal (p, expMap (I := I) g p u) hpoint).trans horiginal
  have hleft (x : M) (v : TangentSpace I x)
      (hv : (⟨x, v⟩ : TangentBundle I M) ∈ Φ.source) :
      L x (expMap (I := I) g x v) = v := by
    have hxy : (x, expMap (I := I) g x v) ∈ Φ.target :=
      (hforward _ hv) ▸ Φ.map_source hv
    apply TotalSpace.mk_injective (F := E) x
    calc
      (⟨x, L x (expMap (I := I) g x v)⟩ : TangentBundle I M) =
          Φ.symm (x, expMap (I := I) g x v) := htotal _ hxy
      _ = Φ.symm (Φ (⟨x, v⟩ : TangentBundle I M)) :=
        congrArg (fun b => Φ.symm b) (hforward _ hv).symm
      _ = (⟨x, v⟩ : TangentBundle I M) := Φ.left_inv hv
  exact ⟨Φ, L, hpΦ, (fun z hz => ⟨hdom z hz, hforward z hz⟩),
    hpoint, hL, htotal, hlog, huL, hleft⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
