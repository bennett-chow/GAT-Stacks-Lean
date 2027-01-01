/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Hom
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Bundle.Hom
import DifferentialGeometry.Bundle.Hom.Trace
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Basic

/-!
# Joint regularity of the moving Hilbert--Schmidt pairing

The actual metric adjoint is inverse-flat composed with the flipped lowered map.
Its trace formula proves joint smoothness without choosing a moving orthonormal frame.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
private theorem inner_invertible (g₀ : SmoothRiemannianMetric I M) (x : M) :
    (g₀.inner x).IsInvertible := by
  let e := ((DifferentialGeometry.Geometry.Operator.metricFlatMap g₀ x).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  exact ⟨e, by ext v w; rfl⟩

private theorem adjoint_eq_inverse_flip (g₀ : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) :
    Tensor0SBundle.MetricFiberData.adjoint (Tensor0SBundle.tangentMetricData g₀ x).metric
      (Tensor0SBundle.tangentMetricData g₀ x).metric A.toLinearMap =
    ((g₀.inner x).inverse.comp (((g₀.inner x).comp A).flip)).toLinearMap := by
  ext v
  apply SmoothRiemannianMetric.eq_of_inner_eq g₀
  intro w
  have ha := Tensor0SBundle.MetricFiberData.adjoint_inner
    (Tensor0SBundle.tangentMetricData g₀ x).metric
    (Tensor0SBundle.tangentMetricData g₀ x).metric A.toLinearMap v w
  change g₀.inner x _ w = g₀.inner x v (A w) at ha
  rw [ha]
  have hi : g₀.inner x ((g₀.inner x).inverse (((g₀.inner x).comp A).flip v)) w =
      g₀.inner x (A w) v := by
    obtain ⟨e, he⟩ := inner_invertible g₀ x
    rw [← he]
    simp
  exact (g₀.symm x v (A w)).trans hi.symm
/-- The actual Hilbert--Schmidt pairing is jointly smooth for a smooth metric family. -/
theorem homPair_jointContMDiffOn (hg : MetricFamilySmoothOn D g)
    (A B : ∀ p : M × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => (⟨p.1, A p⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => (⟨p.1, B p⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ =>
        (Tensor0SBundle.MetricFiberData.hom
          (Tensor0SBundle.tangentMetricData (g p.2) p.1).metric
          (Tensor0SBundle.tangentMetricData (g p.2) p.1).metric).inner
          (A p).toLinearMap (B p).toLinearMap)
      ((univ : Set M) ×ˢ D.regular) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro p hp
  have hn := (isOpen_univ.prod D.regular_isOpen).mem_nhds hp
  have hAa := (hA p hp).contMDiffAt hn
  have hBa := (hB p hp).contMDiffAt hn
  have hm := (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.2)).comp p
    (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hlo := ContMDiffAt.clm_bundle_comp (𝕜 := ℝ) (I := I)
    (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E) (F₃ := E →L[ℝ] ℝ)
    (V₁ := TangentSpace I) (V₂ := TangentSpace I)
    (V₃ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (b := Prod.fst) (φ := A) (ψ := fun q : M × ℝ => (g q.2).inner q.1) hm hAa
  have hf := ContMDiffAt.clm_bundle_flip (𝕜 := ℝ) (I := I)
    (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (U₁ := TangentSpace I) (U₂ := TangentSpace I) (U₃ := fun _ : M => ℝ)
    (b := Prod.fst) hlo
  have hi := ContMDiffAt.clm_bundle_inverse (𝕜 := ℝ) (I := I)
    (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (V₁ := TangentSpace I) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (b := Prod.fst) (φ := fun q : M × ℝ => (g q.2).inner q.1) hm
    (inner_invertible (g p.2) p.1)
  have hadj := ContMDiffAt.clm_bundle_comp (𝕜 := ℝ) (I := I)
    (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E →L[ℝ] ℝ) (F₃ := E)
    (V₁ := TangentSpace I) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (V₃ := TangentSpace I) (b := Prod.fst)
    (φ := fun q => (((g q.2).inner q.1).comp (A q)).flip)
    (ψ := fun q => ((g q.2).inner q.1).inverse) hi hf
  have hab := ContMDiffAt.clm_bundle_comp (𝕜 := ℝ) (I := I)
    (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E) (F₃ := E)
    (V₁ := TangentSpace I) (V₂ := TangentSpace I) (V₃ := TangentSpace I)
    (b := Prod.fst) (φ := B)
    (ψ := fun q => ((g q.2).inner q.1).inverse.comp
      (((g q.2).inner q.1).comp (A q)).flip) hadj hBa
  have ht := ContMDiffAt.trace_bundle (I := I) (IP := I.prod 𝓘(ℝ, ℝ))
    (F := E) (V := TangentSpace I) (b := Prod.fst) hab
  apply ht.contMDiffWithinAt.congr
  · intro q _
    rw [Tensor0SBundle.MetricFiberData.hom_inner, adjoint_eq_inverse_flip]
    rfl
  · rw [Tensor0SBundle.MetricFiberData.hom_inner, adjoint_eq_inverse_flip]
    rfl
end DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
end

