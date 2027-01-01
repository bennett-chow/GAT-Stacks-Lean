/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyFloorsProof

/-! # Theorem 15.60, first step: joint smoothness of the row Gram reads

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
with the glued maps `ψ_k` of Bamler II, Theorem 9.31 (`LimitRowSpacetimeMapsAlong'`).

* `contDiffAt_pullbackMetricCoefficients_partial`: for a jointly smooth `F : ℝ × V → M` and a
  smooth metric family `g`, `(σ, z) ↦ g(τ + σ)(d_z F ·, d_z F ·)(F(σ, z))` is smooth at every
  point where `τ + σ` lies in an open set of regular times.
* `thm1560RowGramSmooth : Thm1560RowGramSmoothStatement E`, proved.
* `thm1560RicciFloor : Thm1560RicciFloorStatement E`, proved, by
  `thm1560RicciFloor_of_rowGramSmooth`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature Bundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Joint

variable {V E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **The spatial differential of a jointly smooth map is a smooth section.** For
`F : ℝ × V → M` smooth at `p₀`, `p ↦ (F p, d_z F(p.1, ·)(p.2))` is smooth at `p₀` as a section
of `Hom(V, TM)` along `F`. -/
theorem contMDiffAt_partial_mfderiv {F : ℝ × V → M} {p₀ : ℝ × V}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ F p₀) :
    ContMDiffAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, E).prod 𝓘(ℝ, V →L[ℝ] E)) ∞
      (fun p => (⟨F p, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => F (p.1, z)) p.2⟩ :
        TotalSpace (V →L[ℝ] E)
          (fun m => Bundle.Trivial M V m →L[ℝ] TangentSpace 𝓘(ℝ, E) m))) p₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨hF, ?_⟩
  have hpr : ContMDiffAt (𝓘(ℝ, ℝ × V).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ × V) ∞
      (fun x : (ℝ × V) × V => (x.1.1, x.2)) (p₀, p₀.2) :=
    ((contDiff_fst.contMDiff.contMDiffAt).comp _ contMDiffAt_fst).prodMk_space contMDiffAt_snd
  have hu : ContMDiffAt (𝓘(ℝ, ℝ × V).prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞
      (Function.uncurry fun (p : ℝ × V) (z : V) => F (p.1, z)) (p₀, p₀.2) :=
    hF.comp (p₀, p₀.2) hpr
  have hd := ContMDiffAt.mfderiv (fun (p : ℝ × V) (z : V) => F (p.1, z)) (fun p => p.2) hu
    contDiff_snd.contMDiff.contMDiffAt (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with y
  ext v
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]
  rfl

/-- **Joint smoothness of the pulled back coefficients along a jointly smooth map.** For a
smooth metric family `g`, an open set `T` of regular times and `F : ℝ × V → M` smooth at `p₀`
with `τ + p₀.1 ∈ T`, the coefficients `(σ, z) ↦ F(σ, ·)^* g(τ + σ)` at `z` are smooth at
`p₀`. -/
theorem contDiffAt_pullbackMetricCoefficients_partial {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hG : MetricFamilySmoothOn D g)
    {T : Set ℝ} (hT : IsOpen T) (hTD : T ⊆ D.regular) (τ : ℝ)
    {F : ℝ × V → M} {p₀ : ℝ × V} (hF : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ F p₀)
    (hp₀ : τ + p₀.1 ∈ T) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V =>
      pullbackMetricCoefficients (g (τ + p.1)) (fun z => F (p.1, z)) p.2) p₀ := by
  have hD := contMDiffAt_partial_mfderiv hF
  have hsec := MetricFamilySmoothOn.metricCLMSection_contMDiffOn hG hTD
  have hsecAt := hsec.contMDiffAt ((hT.prod isOpen_univ).mem_nhds
    (⟨hp₀, mem_univ _⟩ : (τ + p₀.1, F p₀) ∈ T ×ˢ (univ : Set M)))
  have hτ : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × V => τ + q.1) p₀ :=
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × V => (τ + q.1, F q)) p₀ :=
    hτ.prodMk hF
  have hG' : ContMDiffAt 𝓘(ℝ, ℝ × V)
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × V => (⟨F q, (g (τ + q.1)).inner (F q)⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) p₀ :=
    hsecAt.comp p₀ hmap
  have hB := hG'.clm_bundle_bilinearComp
    (U₁ := TangentSpace 𝓘(ℝ, E)) (U₂ := TangentSpace 𝓘(ℝ, E)) (U₃ := Bundle.Trivial M ℝ)
    (U₄ := Bundle.Trivial M V) (U₅ := Bundle.Trivial M V) hD hD
  have h := (contMDiffAt_totalSpace.mp hB).2
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [] with y
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  rfl

end Joint

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slice of a space-time read at a chart time is the slice read. -/
theorem lrstRead_slice_eq {I : Set ℝ} {F : MetricFlow.{u} I} {N : Type*} (ψ : F.SpaceTime → N)
    (d : N) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {σ : ℝ}
    (h : σ ∈ c.times) : (fun z => lrstRead ψ d c c' (σ, z)) = lrstSliceRead ψ c c' σ h := by
  funext z
  simp only [lrstRead, h, ↓reduceDIte]

/-- **Joint smoothness of the row Gram reads** (`Thm1560RowGramSmoothStatement`), proved. On
`lrstChartRegion c c' U_k` the chart time `σ` lies in `(a, 0)`, so `T_k + σ` lies in the regular
slab `(T_k - tol_k⁻¹, T_k)` of the row (`hlt`); the read of `ψ_k` is jointly smooth there
(`joint_smooth`), and `contDiffAt_pullbackMetricCoefficients_partial` applies. -/
theorem thm1560RowGramSmooth : Thm1560RowGramSmoothStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c c' hc' k hk
  set Zk := Z (φ (κ k)) with hZk
  set Ψ := lrstRead (D.map k) Zk.p c c' with hΨ
  have hJ := D.joint_smooth c k c' hc'
  have hO := isOpen_lrstChartRegion₀ c c' (D.domain_open k)
  have hlt' : Zk.shiftStart < a := by
    have h := hlt (κ k - M)
    rwa [Nat.sub_add_cancel hk] at h
  intro q hq
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hσ : q.1 ∈ Ioo a 0 := by
    obtain ⟨hsw, -⟩ := D.domain_subset k (hq3 (interior_subset hq1))
    simpa only [RegularChart.toSpaceTime_time] using hsw
  have hp₀ : (q.1, q.2.1) ∈ lrstChartRegion₀ c c' (D.domain k) := ⟨hq1, hq2, hq3⟩
  have hF := (hJ _ hp₀).contMDiffAt (hO.mem_nhds hp₀)
  have htime : Zk.T + (q.1, q.2.1).1 ∈ Ioo (splittingStart Zk.T Zk.tolerance 1) Zk.T := by
    rw [LimitRow.shiftStart_eq] at hlt'
    exact ⟨by simp only; linarith [hσ.1], by simp only; linarith [hσ.2]⟩
  have hB := contDiffAt_pullbackMetricCoefficients_partial Zk.isSolutionOn.smoothMetric
    isOpen_Ioo Zk.regularSlab Zk.T hF htime
  have hcomp := ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hev : ∀ᶠ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) in 𝓝 q, x.1 ∈ interior c.times :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq1)
  filter_upwards [hev] with x hx
  have hx' : x.1 ∈ c.times := interior_subset hx
  simp only [lrstRowMetricCoord, hx', ↓reduceDIte, Function.comp_apply,
    pullbackMetricCoefficients_apply, lrstRead_slice_eq _ _ c c' hx']
  rfl

/-- **The Ricci floor of Theorem 15.60** (`Thm1560RicciFloorStatement`), proved. -/
theorem thm1560RicciFloor : Thm1560RicciFloorStatement.{u} E :=
  thm1560RicciFloor_of_rowGramSmooth thm1560RowGramSmooth

end RicciFlow.Bamler.Structure
