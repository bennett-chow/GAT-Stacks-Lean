/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Comparison.Variation.ParametricEnergy
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local smoothness of actual parameterized curve lengths

The metric and the curves need joint smoothness only on an open parameter
neighborhood. Nonzero velocity is required only on the queried compact curve
slice, and only when the integration interval is nondegenerate. The actual
`arcLength` is the pinned oriented interval integral; no ordering of its endpoints
is imposed. No regularity of a distance function or minimizing-curve selection
is asserted.
-/

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Topology
open DifferentialGeometry

namespace DifferentialGeometry.Geometry.Riemannian.Variation

variable {P E H M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem curveVelocity_contMDiffOn_param
    {U : Set P} (hU : IsOpen U) (f : P × ℝ → M)
    (hf : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ f (U ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, P × ℝ) I.tangent ∞ (fun p : P × ℝ =>
      (⟨f p, mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ)⟩ :
        TangentBundle I M)) (U ×ˢ univ) := by
  have hopen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hconst : ContMDiff 𝓘(ℝ, P × ℝ) (𝓘(ℝ, P × ℝ)).tangent ∞
      (fun p : P × ℝ => (⟨p, (0, 1)⟩ : TangentBundle 𝓘(ℝ, P × ℝ) (P × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hvel := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    hopen.uniqueMDiffOn).comp hconst.contMDiffOn (fun p hp => hp)
  apply hvel.congr
  intro p hp
  have hfp := (hf.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hinc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, P × ℝ) ∞ (fun r : ℝ => (p.1, r)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hc := mfderiv_comp p.2 hfp (hinc.mdifferentiable (by simp) p.2)
  have hd : fderiv ℝ (fun r : ℝ => (p.1, r)) p.2 =
      (0 : ℝ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).fderiv
  rw [mfderiv_eq_fderiv, hd] at hc
  change (⟨f p, mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ)⟩ :
      TangentBundle I M) =
    ⟨f p, mfderivWithin 𝓘(ℝ, P × ℝ) I f (U ×ˢ univ) p (0, 1)⟩
  rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffOn p hp) hfp]
  exact congrArg (fun v : TangentSpace I (f p) =>
    (⟨f p, v⟩ : TangentBundle I M)) (congrArg (fun A => A (1 : ℝ)) hc)

private theorem curveEnergyDensity_contDiffOn_local_metricFamily
    (g : P → SmoothRiemannianMetric I M) {U : Set P} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (f : P × ℝ → M) (hf : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : P × ℝ => (g p.1).inner (f p)
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))) (U ×ˢ univ) := by
  have hbase : ContMDiffOn 𝓘(ℝ, P × ℝ) (𝓘(ℝ, P).prod I) ∞
      (fun p : P × ℝ => (p.1, f p)) (U ×ˢ univ) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk hf
  have hmetric := hg.comp hbase (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hvel := curveVelocity_contMDiffOn_param hU f hf
  have ht := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
    (b := f) (ψ := fun p => (g p.1).inner (f p))
    (v := fun p => mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
    (w := fun p => mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
    hmetric hvel hvel
  have hc : ContMDiffOn 𝓘(ℝ, P × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : P × ℝ => (g p.1).inner (f p)
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))) (U ×ˢ univ) := by
    intro p hp
    have h := ht p hp
    rw [contMDiffWithinAt_totalSpace] at h
    exact h.2
  exact hc.contDiffOn

variable [FiniteDimensional ℝ P]

/-- Actual parameterized arc length is smooth near a regular compact slice of a
jointly smooth metric and curve family. Only the queried parameter must have
nonzero velocity. Degenerate intervals require no velocity hypothesis. -/
theorem arcLength_contDiffAt_metricFamily
    (g : P → SmoothRiemannianMetric I M) {U : Set P} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (f : P × ℝ → M) (hf : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ f (U ×ˢ univ))
    (a b : ℝ) {p : P} (hp : p ∈ U)
    (hvel : a ≠ b → ∀ r ∈ uIcc a b,
      mfderiv 𝓘(ℝ, ℝ) I (fun s => f (p, s)) r (1 : ℝ) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => arcLength (g q) (fun r => f (q, r)) a b) p := by
  by_cases hab : a = b
  · subst b
    simpa only [arcLength, intervalIntegral.integral_same] using
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : P => (0 : ℝ)) p)
  let Q : P × ℝ → ℝ := fun z => (g z.1).inner (f z)
    (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (z.1, r)) z.2 (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (z.1, r)) z.2 (1 : ℝ))
  have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ univ) :=
    curveEnergyDensity_contDiffOn_local_metricFamily g hU hg f hf
  let V : Set (P × ℝ) := (U ×ˢ univ) ∩ Q ⁻¹' Ioi 0
  have hV : IsOpen V := hQ.continuousOn.isOpen_inter_preimage
    (hU.prod isOpen_univ) isOpen_Ioi
  have hslice : ({p} ×ˢ uIcc a b) ⊆ V := by
    rintro ⟨q, r⟩ ⟨hq, hr⟩
    have hqp : q = p := mem_singleton_iff.mp hq
    subst q
    exact ⟨⟨hp, mem_univ _⟩, (g p).pos (f (p, r)) _ (hvel hab r hr)⟩
  have hsqrt : ContDiffOn ℝ ∞ (fun z => Real.sqrt (Q z)) V :=
    (hQ.mono inter_subset_left).sqrt (fun z hz => ne_of_gt hz.2)
  exact Analysis.Calculus.contDiffAt_paramIntervalIntegral_of_near_slice
    (fun z => Real.sqrt (Q z)) hV hslice hsqrt

/-- Smoothness on an open parameter domain of actual regular curve slices.
No ordering of the integration endpoints is required. -/
theorem arcLength_contDiffOn_metricFamily
    (g : P → SmoothRiemannianMetric I M) {U : Set P} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (f : P × ℝ → M) (hf : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ f (U ×ˢ univ))
    (a b : ℝ) (hvel : ∀ p ∈ U, a ≠ b → ∀ r ∈ uIcc a b,
      mfderiv 𝓘(ℝ, ℝ) I (fun s => f (p, s)) r (1 : ℝ) ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => arcLength (g p) (fun r => f (p, r)) a b) U :=
  fun p hp => (arcLength_contDiffAt_metricFamily g hU hg f hf a b hp
    (hvel p hp)).contDiffWithinAt

/-- Fixed-metric endpoint variations are a specialization of the actual metric
family theorem; regularity is still needed only on the queried compact slice. -/
theorem arcLength_contDiffAt_param
    (g : SmoothRiemannianMetric I M) {U : Set P} (hU : IsOpen U)
    (f : P × ℝ → M) (hf : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ f (U ×ˢ univ))
    (a b : ℝ) {p : P} (hp : p ∈ U)
    (hvel : a ≠ b → ∀ r ∈ uIcc a b,
      mfderiv 𝓘(ℝ, ℝ) I (fun s => f (p, s)) r (1 : ℝ) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => arcLength g (fun r => f (q, r)) a b) p :=
  arcLength_contDiffAt_metricFamily (fun _ => g) hU
    ((g.contMDiff.comp contMDiff_snd).contMDiffOn) f hf a b hp hvel

end DifferentialGeometry.Geometry.Riemannian.Variation
