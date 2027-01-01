/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.SmoothNormalChart
import RicciFlow.Geometry.Comparison.Variation.EndpointExponential
import RicciFlow.Geometry.Comparison.Variation.ParametricEnergy
import DifferentialGeometry.Geometry.Metric.CurveEnergy

/-!
# A genuine endpoint energy majorant

The actual complete exponential supplies smooth inverse endpoint coordinates.
The actual energy then bounds squared distance, with central-curve and
endpoint-ray realization laws for the subsequent contact and operator proof.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable {n : ℕ}
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem endpointEnergy_joint_contDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (g₀ : SmoothRiemannianMetric I M) (hg₀ : RiemannianMetricComplete g₀)
    (L : ℝ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (he : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨γ r, e i r⟩ : TangentBundle I M))) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) =>
        L * curveEnergy (g p.1) (endpointExpVariation g₀ L e p.2.1 p.2.2) 0 L)
      (J ×ˢ univ) := by
  let P := ℝ × ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))
  have hbase : ContMDiff (𝓘(ℝ, P).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : P × M => (p.1.1, p.2)) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hmetric := hg.comp hbase.contMDiffOn
    (s := (J ×ˢ (univ : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)))) ×ˢ univ)
    (fun p hp => ⟨hp.1.1, mem_univ _⟩)
  have hf : ContMDiff 𝓘(ℝ, P × ℝ) I ∞
      (fun p : P × ℝ => endpointExpVariation g₀ L e p.1.2.1 p.1.2.2 p.2) :=
    (endpointExpVariation_contMDiff g₀ hg₀ L e hγ he).comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  exact contDiffOn_const.mul (curveEnergy_contDiffOn_metricFamily
    (fun p : P => g p.1) (hJ.prod isOpen_univ) hmetric _ hf 0 L)

/-- The actual endpoint family gives a smooth local squared-distance majorant,
with its central-curve and endpoint-ray realization laws. -/
theorem exists_endpoint_energy_majorant
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (g₀ : SmoothRiemannianMetric I M) (hg₀ : RiemannianMetricComplete g₀)
    {L : ℝ} (hL : 0 < L) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (he : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨γ r, e i r⟩ : TangentBundle I M)))
    (hcard : n + 1 = Module.finrank ℝ E)
    (hON₀ : ∀ i j, g₀.inner (γ 0) (e i 0) (e j 0) = if i = j then 1 else 0)
    (hONL : ∀ i j, g₀.inner (γ L) (e i L) (e j L) = if i = j then 1 else 0) :
    ∃ (U V : Set M) (b : ℝ → M → M → ℝ),
      IsOpen U ∧ IsOpen V ∧ γ 0 ∈ U ∧ γ L ∈ V ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M × M => b q.1 q.2.1 q.2.2) (J ×ˢ (U ×ˢ V)) ∧
      (∀ t, ∀ x ∈ U, ∀ y ∈ V, (riemannianEDistOf (g t) x y).toReal ^ 2 ≤ b t x y) ∧
      (∀ t, b t (γ 0) (γ L) = L * curveEnergy (g t) γ 0 L) ∧
      (∀ t i, (fun s : ℝ => b t (expMap g₀ (γ 0) (s • e i 0)) (γ L)) =ᶠ[𝓝 0]
        (fun s => L * curveEnergy (g t)
          (endpointExpVariation g₀ L e (s • Pi.single i 1) 0) 0 L)) ∧
      (∀ t i, (fun s : ℝ => b t (γ 0) (expMap g₀ (γ L) (s • e i L))) =ᶠ[𝓝 0]
        (fun s => L * curveEnergy (g t)
          (endpointExpVariation g₀ L e 0 (s • Pi.single i 1)) 0 L)) := by
  classical
  have hc : Fintype.card (Fin (n + 1)) = Module.finrank ℝ E := by
    simpa only [Fintype.card_fin] using hcard
  let hx := expMap_orthonormal_isLocalDiffeomorphAt_zero g₀ hg₀ (γ 0)
    (fun i => e i 0) hc hON₀
  let hy := expMap_orthonormal_isLocalDiffeomorphAt_zero g₀ hg₀ (γ L)
    (fun i => e i L) hc hONL
  let X := hx.localInverse
  let Y := hy.localInverse
  let b := fun t x y => L * curveEnergy (g t)
    (endpointExpVariation g₀ L e (X x) (Y y)) 0 L
  have hX₀ : X (γ 0) = 0 := by
    simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, expMap_zero] using
      hx.localInverse_left_inv hx.localInverse_mem_target
  have hYL : Y (γ L) = 0 := by
    simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, expMap_zero] using
      hy.localInverse_left_inv hy.localInverse_mem_target
  have hxU : γ 0 ∈ X.source := by
    simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, expMap_zero] using
      hx.localInverse_mem_source
  have hyV : γ L ∈ Y.source := by
    simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, expMap_zero] using
      hy.localInverse_mem_source
  refine ⟨X.source, Y.source, b, X.open_source, Y.open_source, hxU, hyV, ?_, ?_, ?_, ?_, ?_⟩
  · have hcoord : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I))
        𝓘(ℝ, ℝ × ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))) ∞
        (fun q : ℝ × M × M => (q.1, X q.2.1, Y q.2.2))
        (J ×ˢ (X.source ×ˢ Y.source)) :=
      contMDiff_fst.contMDiffOn.prodMk_space
        ((X.contMDiffOn_toFun.comp
          (s := J ×ˢ (X.source ×ˢ Y.source))
          (contMDiff_fst.comp contMDiff_snd).contMDiffOn (fun _ hq => hq.2.1)).prodMk_space
        (Y.contMDiffOn_toFun.comp
          (s := J ×ˢ (X.source ×ˢ Y.source))
          (contMDiff_snd.comp contMDiff_snd).contMDiffOn (fun _ hq => hq.2.2)))
    exact (endpointEnergy_joint_contDiffOn g hJ hg g₀ hg₀ L hγ e he).contMDiffOn.comp
      hcoord (fun _ hq => ⟨hq.1, mem_univ _⟩)
  · intro t x hx' y hy'
    let α := endpointExpVariation g₀ L e (X x) (Y y)
    have hpar : ContMDiff 𝓘(ℝ, ℝ)
        𝓘(ℝ, ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ) ∞
        (fun r : ℝ => ((X x, Y y), r)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    have hα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α :=
      (endpointExpVariation_contMDiff g₀ hg₀ L e hγ he).comp hpar
    have hα' := (hα.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffOn
      (s := Icc 0 L)
    have hd := riemannianEDistOf_toReal_sq_le_curveEnergy (g t) hL.le hα'
      (integrableOn_inner_mfderiv_self_of_contMDiffOn (g t) hα')
    have hends := endpointExpVariation_endpoints g₀ hL.ne' e (X x) (Y y)
    have hxend : α 0 = x := hends.1.trans (hx.localInverse_right_inv hx')
    have hyend : α L = y := hends.2.trans (hy.localInverse_right_inv hy')
    simpa only [hxend, hyend, sub_zero] using hd
  · intro t
    simp only [b, hX₀, hYL]
    have hc : endpointExpVariation g₀ L e 0 0 = γ :=
      funext (endpointExpVariation_central g₀ L e)
    rw [hc]
  · intro t i
    have hs : ∀ᶠ s : ℝ in 𝓝 0, s • Pi.single i (1 : ℝ) ∈ X.target := by
      exact (show ContinuousAt (fun s : ℝ => s • Pi.single i (1 : ℝ)) 0 by fun_prop)
        (by simpa using X.open_target.mem_nhds hx.localInverse_mem_target)
    filter_upwards [hs] with s hs
    have hi := hx.localInverse_left_inv hs
    have hsingle : (∑ j, (s • Pi.single i (1 : ℝ)) j • e j 0) = s • e i 0 := by
      simp [Pi.smul_apply, Pi.single_apply]
    rw [hsingle] at hi
    change X (expMap g₀ (γ 0) (s • e i 0)) = s • Pi.single i 1 at hi
    simp only [b, hi, hYL]
  · intro t i
    have hs : ∀ᶠ s : ℝ in 𝓝 0, s • Pi.single i (1 : ℝ) ∈ Y.target := by
      exact (show ContinuousAt (fun s : ℝ => s • Pi.single i (1 : ℝ)) 0 by fun_prop)
        (by simpa using Y.open_target.mem_nhds hy.localInverse_mem_target)
    filter_upwards [hs] with s hs
    have hi := hy.localInverse_left_inv hs
    have hsingle : (∑ j, (s • Pi.single i (1 : ℝ)) j • e j L) = s • e i L := by
      simp [Pi.smul_apply, Pi.single_apply]
    rw [hsingle] at hi
    change Y (expMap g₀ (γ L) (s • e i L)) = s • Pi.single i 1 at hi
    simp only [b, hi, hX₀]

end DifferentialGeometry.Geometry.Riemannian.Variation
