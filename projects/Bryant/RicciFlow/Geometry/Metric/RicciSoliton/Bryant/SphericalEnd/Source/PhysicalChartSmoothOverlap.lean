/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartTransition
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.PullbackCoefficientLimit
import RicciFlow.Geometry.Metric.Convergence.IsometricOverlapLimit

/-! # Smooth coordinate convergence on physical compact overlap domains -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
  (K L : ConvergenceChart (B.subsequencePairs ρ) C J) [Nonempty L.lim.Carrier]

/-- Exact coordinate representations and metric pullback on a buffered physical overlap. -/
theorem eventually_coordinate_transition {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times)
    (a : PartialDiffeomorph (𝓡 L.lim.dim) (𝓡 K.lim.dim) (Euc L.lim.dim) K.lim.Carrier ∞)
    (b : PartialDiffeomorph (𝓡 L.lim.dim) (𝓡 L.lim.dim) (Euc L.lim.dim) L.lim.Carrier ∞)
    {U V T : Set (Euc L.lim.dim)} (hU : IsOpen U) (hV : IsOpen V)
    (hT : IsCompact T) (hUT : U ⊆ T) (hTD : T ⊆ a.source)
    (hVB : V ⊆ b.source)
    (τ : Euc L.lim.dim → Euc L.lim.dim) (hτV : MapsTo τ T V)
    (hτ : ∀ x ∈ T, K.lim.toSpaceTime (a x, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (b (τ x), ⟨t, interior_subset hL⟩)) :
    ∀ᶠ n in atTop, let e := b.symm ∘ B.physicalTransition K L n (r n) ∘ a
      ContDiffOn ℝ ∞ e U ∧ MapsTo e T V ∧
        (∀ x ∈ T, B.chartPointAt L n (r n) (b (e x)) = B.chartPointAt K n (r n) (a x)) ∧
        ∀ x ∈ U, ∀ v w : Euc L.lim.dim,
          pullbackMetricCoefficients (K.pulledMetricAt n (r n)) a x v w =
          pullbackMetricCoefficients (L.pulledMetricAt n (r n)) b (e x)
            (fderiv ℝ e x v) (fderiv ℝ e x w) := by
  have haid {x} (hx : x ∈ a.source) : a.symm (a x) = x := a.left_inv hx
  have hbid {x} (hx : x ∈ b.source) : b.symm (b x) = x := b.left_inv hx
  have hAU : IsOpen (a '' U) :=
    a.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU (hUT.trans hTD)
  have hBV : IsOpen (b '' V) :=
    b.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV (hVB)
  let A₀ := a '' T
  let χ := fun x : K.lim.Carrier => b (τ (a.symm x))
  have hχ (p : K.lim.Carrier) (hp : p ∈ A₀) :
      K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (χ p, ⟨t, interior_subset hL⟩) := by
    obtain ⟨z, hz, rfl⟩ := hp
    simpa only [χ, haid (hTD hz)] using hτ z hz
  have hmap : MapsTo χ A₀ (b '' V) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨τ z, hτV hz, by simp only [χ, haid (hTD hz)]⟩
  have hem := B.eventually_physicalTransition_isometry K L hr hK hL
    (hT.image_of_continuousOn (a.contMDiffOn_toFun.continuousOn.mono hTD)) hAU
    (image_mono hUT) χ hχ hBV hmap
  have hrep := B.eventually_physical_chart_overlap_on_compact K L hr hK hL
    (hT.image_of_continuousOn (a.contMDiffOn_toFun.continuousOn.mono hTD)) χ hχ
    (W := univ) isOpen_univ (fun _ _ => mem_univ _)
  filter_upwards [hem, hrep] with n hn hrep
  let φ := B.physicalTransition K L n (r n)
  have hm (x : Euc L.lim.dim) (hx : x ∈ T) :
      b.symm (φ (a x)) ∈ V ∧ φ (a x) ∈ b.target := by
    obtain ⟨y, hy, he⟩ := hn.1 (mem_image_of_mem a hx)
    change b y = φ (a x) at he
    rw [← he]
    exact ⟨(hbid (hVB hy)).symm ▸ hy, b.map_source (hVB hy)⟩
  have hf := hn.2.1.contMDiffOn.comp (a.contMDiffOn_toFun.mono (hUT.trans hTD))
    (mapsTo_image a U)
  have hd := b.contMDiffOn_invFun.comp hf (fun x hx => (hm x (hUT hx)).2)
  refine ⟨contMDiffOn_iff_contDiffOn.mp hd, fun x hx => (hm x hx).1, ?_, ?_⟩
  · intro x hx
    have ht' : b (b.symm (φ (a x))) = φ (a x) := b.right_inv (hm x hx).2
    change B.chartPointAt L n (r n) (b (b.symm (φ (a x)))) = _
    rw [ht']
    obtain ⟨z, _, he⟩ := hrep (a x) (mem_image_of_mem a hx)
    exact Function.invFun_eq ⟨z, he⟩
  · intro x hx v w
    have h1 := (a.contMDiffOn_toFun.contMDiffAt (a.open_source.mem_nhds (hTD (hUT hx))))
      |>.mdifferentiableAt (by simp)
    have h2 := (hn.2.1.contMDiffOn.contMDiffAt (hAU.mem_nhds (mem_image_of_mem a hx)))
      |>.mdifferentiableAt (by simp)
    have hh := pullbackMetricCoefficients_fderiv_symm (L.pulledMetricAt n (r n)) b
      (h2.comp x h1) (hm x (hUT hx)).2 v w
    rw [mfderiv_comp x h2 h1] at hh
    exact (hn.2.2 (a x) (mem_image_of_mem a hx) _ _).symm.trans hh.symm

/-- On Euclidean boxes strictly buffered in a regular overlap, the true coordinate
changes at moving physical times converge smoothly. The ellipticity conditions
concern only the fixed limiting charts and hold after choosing orthonormal
coordinates and shrinking the boxes. -/
theorem mapCInf_physicalTransition_in_coordinates {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times)
    (a : PartialDiffeomorph (𝓡 L.lim.dim) (𝓡 K.lim.dim) (Euc L.lim.dim) K.lim.Carrier ∞)
    (b : PartialDiffeomorph (𝓡 L.lim.dim) (𝓡 L.lim.dim) (Euc L.lim.dim) L.lim.Carrier ∞)
    {U V T Z : Set (Euc L.lim.dim)} (hU : IsOpen U) (hV : IsOpen V)
    (hT : IsCompact T) (hUT : U ⊆ T) (hTD : T ⊆ a.source)
    (hZ : IsCompact Z) (hVZ : V ⊆ Z) (hZG : Z ⊆ b.source)
    (τ : Euc L.lim.dim → Euc L.lim.dim) (hτV : MapsTo τ T V)
    (hτ : ∀ x ∈ T, K.lim.toSpaceTime (a x, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (b (τ x), ⟨t, interior_subset hL⟩))
    (hea : ∀ x ∈ T, ∀ v : Euc L.lim.dim, let A := pullbackMetricCoefficients (K.lim.metric t) a x
      3 / 4 * ‖v‖ ^ 2 ≤ A v v ∧ A v v ≤ 3 / 2 * ‖v‖ ^ 2)
    (heb : ∀ x ∈ Z, ∀ v : Euc L.lim.dim, let A := pullbackMetricCoefficients (L.lim.metric t) b x
      3 / 4 * ‖v‖ ^ 2 ≤ A v v ∧ A v v ≤ 3 / 2 * ‖v‖ ^ 2) :
    MapCInfConvergenceOnCompacts U
      (fun n => b.symm ∘ B.physicalTransition K L n (r n) ∘ a) τ := by
  have hbid {x} (hx : x ∈ b.source) : b.symm (b x) = x := b.left_inv hx
  have hem := B.eventually_coordinate_transition K L hr hK hL a b hU hV hT hUT hTD
    (hVZ.trans hZG) τ hτV hτ
  apply mapCInf_isometric_overlaps_of_metric_limits a.open_source b.open_source hU hV
    hT hUT hTD hZ hVZ hZG
    (fun n => contDiffOn_pullback_metric_coefficients (K.pulledMetricAt n (r n)) a.open_source
      a.contMDiffOn_toFun)
    (contDiffOn_pullback_metric_coefficients (K.lim.metric t) a.open_source a.contMDiffOn_toFun)
    (fun n => contDiffOn_pullback_metric_coefficients (L.pulledMetricAt n (r n)) b.open_source
      b.contMDiffOn_toFun)
    (contDiffOn_pullback_metric_coefficients (L.lim.metric t) b.open_source b.contMDiffOn_toFun)
    ((K.metricCInf_at_tendsto_time hK hr).pullback_coefficients a.open_source a.contMDiffOn_toFun)
    ((L.metricCInf_at_tendsto_time hL hr).pullback_coefficients b.open_source b.contMDiffOn_toFun)
    hea heb (fun n y _ v w => (L.pulledMetricAt n (r n)).symm _ _ _)
  · exact hem.mono fun n hn => ⟨hn.1, hn.2.1.mono hUT Subset.rfl, hn.2.2.2⟩
  · intro x hx
    have ht := B.tendsto_physicalTransition K L hr hK hL strictMono_id (hτ x (hUT hx))
      (tendsto_const_nhds (x := a x))
    have hb := b.contMDiffOn_invFun.continuousOn.continuousAt
      (b.open_target.mem_nhds (b.map_source (hZG (hVZ (hτV (hUT hx))))))
    have hfinish := hb.tendsto.comp ht
    change Tendsto _ _ (𝓝 (b.symm (b (τ x)))) at hfinish
    rwa [hbid (hZG (hVZ (hτV (hUT hx))))] at hfinish

end BryantBlueprint.PhysicalSourceSlabs
