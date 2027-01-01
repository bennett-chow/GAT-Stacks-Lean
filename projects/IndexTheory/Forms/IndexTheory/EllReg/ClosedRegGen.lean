import IndexTheory.EllReg.ClosedRegularity
import IndexTheory.EllReg.FormColumn

/-!
# Local regularity on a closed four-manifold in every degree

`exists_smooth_rep_closed_gen` is `exists_smooth_rep_closed` for `m`-forms and the generator
`L = Δ_raw − K`, given the Gaussian column `ColumnData g K c₀ Ω`.
-/

noncomputable section

open Set Filter Topology Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

section Main

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance cgFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance cgMeas : MeasurableSpace M := borel M
private local instance cgBorel : BorelSpace M := ⟨rfl⟩

/-- **Local regularity on a closed four-manifold, any degree.** An `L²`-Cauchy sequence of smooth
`m`-forms whose limit weakly solves `L u = 0` on an open set `Ω` (tested against the generator
`L = Δ_raw − K` on smooth `m`-forms supported in `Ω`, `Ω` the set of the Gaussian column
`ColumnData g K c₀ Ω`) is represented near `c₀` by a smooth `m`-form. -/
theorem exists_smooth_rep_closed_gen (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (c₀ : M) {Ω : Set M} (hcol : ColumnData g K c₀ Ω)
    (α : ℕ → DifferentialForm 𝓘(ℝ, E) M m)
    (hα : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x, metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ ε)
    (hweak : ∀ φ : DifferentialForm 𝓘(ℝ, E) M m, closure {x | φ x ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x)
        (formGen g (K) (fun y => φ y) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop (𝓝 0)) :
    ∃ U' : Set M, IsOpen U' ∧ c₀ ∈ U' ∧ ∃ v : DifferentialForm 𝓘(ℝ, E) M m,
      ∀ φ : DifferentialForm 𝓘(ℝ, E) M m, closure {x | φ x ≠ 0} ⊆ U' →
        Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (φ x)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop
          (𝓝 (∫ x, metricExteriorInnerAt g x (v x) (φ x)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, E)) (M := M) g
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  have hμfin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨U, V, χ, e, C, hU, hcU, hUc, hV, hUV, hχ, hχc, hUχ, hχΩ, hχs, hχb, he, he0, hβ,
    ⟨W, c₁, hW, hc₁, hgap, hnear⟩, hres, hP2c, hP2x, hP4⟩ :=
    hcol
  let K₀ : Set M := tsupport χ
  have hK₀ : IsCompact K₀ := hχc
  obtain ⟨f, hf, hlim⟩ := exists_frame_limit (m := m) g c₀ hK₀ hχb α hα
  have hsupp : ∀ N s p a x, x ∉ K₀ → colExt χ e C N s p a x = 0 := by
    intro N s p a x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [colExt, hχx]
  -- the representation for each order
  have hrep : ∀ N : ℕ, 6 ≤ N → ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (ϕ : M → ℝ), Continuous ϕ →
      tsupport ϕ ⊆ closure U →
      ∑ i, ∫ x in K₀, (ϕ x * (fibreBasis m E).repr a i) * f i x ∂μ =
        ∫ p, ϕ p * vfun g K χ e C N c₀ f K₀ p a ∂μ := by
    intro N hN a ϕ hϕ hϕU
    obtain ⟨A, hA⟩ := hres N hN a
    exact integral_mul_vfun hn g K N c₀ hK₀ hχb hf hlim hV hUV hUχ hUc he hβ a
      (fun s p x hx => hsupp N s p a x hx) (hP2c N a) (hP2x N a) (fun p hp h => hP4 N p hp a h)
      (fun p hp s hs => frameFunctional_formGen_colExt_eq_zero g K N c₀ hK₀ hχb hf hlim hχΩ
        subset_rfl he hβ hweak (hUV hp) a hs)
      (fun p hp s hs x _ => hA p hp s hs x) hϕ hϕU
  have hsmooth : ∀ N : ℕ, 6 ≤ N → ∀ a : E [⋀^Fin m]→L[ℝ] ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (((N - 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun p => vfun g K χ e C N c₀ f K₀ p a) U := fun N hN a =>
    contMDiffOn_vfun hn g K N (by omega) c₀ hK₀ hχs hχb hf hU hUc hV hUV he he0 hβ hW hc₁ hgap
      (hnear N) a
  -- each `vfun` agrees almost everywhere on `U` with the frame limit
  have hae : ∀ N : ℕ, 6 ≤ N → ∀ j, ∀ᵐ x ∂μ, x ∈ U →
      K₀.indicator (f j) x - vfun g K χ e C N c₀ f K₀ x (fibreBasis m E j) = 0 := by
    intro N hN j
    have hcont : ContinuousOn (fun x => vfun g K χ e C N c₀ f K₀ x (fibreBasis m E j)) U :=
      (hsmooth N hN _).continuousOn
    refine hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := 𝓘(ℝ, E)) ?_ ?_
    · refine (((integrable_indicator_iff hK₀.measurableSet).mpr (hf j)).locallyIntegrable
        |>.locallyIntegrableOn U).sub ?_
      exact hcont.locallyIntegrableOn hU.measurableSet
    · intro ψ hψ hψc hψU
      have hψU' : tsupport ψ ⊆ closure U := hψU.trans subset_closure
      have h1 := hrep N hN (fibreBasis m E j) ψ hψ.continuous hψU'
      have hsingle : ∑ i, ∫ x in K₀, (ψ x * (fibreBasis m E).repr (fibreBasis m E j) i) * f i x ∂μ =
          ∫ x in K₀, ψ x * f j x ∂μ := by
        simp only [Module.Basis.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      rw [hsingle] at h1
      obtain ⟨Bψ, hBψ⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuous.continuousOn
      have hi1 : Integrable (fun x => ψ x * K₀.indicator (f j) x) μ :=
        ((integrable_indicator_iff hK₀.measurableSet).mpr (hf j)).bdd_mul (c := Bψ)
          hψ.continuous.aestronglyMeasurable (Eventually.of_forall (fun x => hBψ x (mem_univ _)))
      have hi2 : Integrable (fun x => ψ x * vfun g K χ e C N c₀ f K₀ x (fibreBasis m E j)) μ :=
        (continuous_mul_of_continuousOn_of_tsupport_subset hU hψ.continuous hcont hψU)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub hi1 hi2, ← h1]
      have h2 : ∫ x, ψ x * K₀.indicator (f j) x ∂μ = ∫ x in K₀, ψ x * f j x ∂μ := by
        rw [← integral_indicator hK₀.measurableSet]
        refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
        by_cases hx : x ∈ K₀
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx]
      rw [h2, sub_self]
  have hUK : U ⊆ K₀ := subset_closure.trans hUχ
  -- the representative does not depend on the order, hence is smooth
  let w : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ := fun j x =>
    vfun g K χ e C 6 c₀ f K₀ x (fibreBasis m E j)
  have hagree : ∀ N : ℕ, 6 ≤ N → ∀ j,
      EqOn (fun x => vfun g K χ e C N c₀ f K₀ x (fibreBasis m E j)) (w j) U := by
    intro N hN j
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hU (hsmooth N hN _).continuousOn
      (hsmooth 6 le_rfl _).continuousOn
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    filter_upwards [hae N hN j, hae 6 le_rfl j] with x hx1 hx2 hxU
    have h1 := hx1 hxU
    have h2 := hx2 hxU
    simp only [w]
    linarith
  have hw : ∀ j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (w j) U := by
    intro j
    rw [contMDiffOn_infty]
    intro k
    have h := hsmooth (k + 8) (by omega) (fibreBasis m E j)
    have hle : (k : WithTop ℕ∞) ≤ (((k + 8 - 2 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      rw [WithTop.coe_natCast]
      exact_mod_cast (by omega : k ≤ k + 8 - 2)
    exact (h.of_le hle).congr (fun x hx => (hagree (k + 8) (by omega) j hx).symm)
  have hfw : ∀ j, ∀ᵐ x ∂μ, x ∈ U → f j x = w j x := by
    intro j
    filter_upwards [hae 6 le_rfl j] with x hx hxU
    have h1 := hx hxU
    rw [indicator_of_mem (hUK hxU)] at h1
    simp only [w]
    linarith
  -- the raised form, cut off near `c₀`
  have hv₀ := contMDiffOn_dualSection (m := m) g c₀ hw
  obtain ⟨L, hL, hcL, hLU⟩ := exists_compact_subset hU hcU
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E)
    (n := (⊤ : ℕ∞)) (isClosed_singleton (x := c₀)) (singleton_subset_iff.mpr hcL)
  have hθev : ∀ᶠ x in 𝓝 c₀, θ x = 1 := (eventually_nhdsSet_iff_forall.mp hθ1) c₀ rfl
  obtain ⟨U₁, hU₁θ, hU₁o, hcU₁⟩ := mem_nhds_iff.mp hθev
  have hvsm : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, θ x • dualSection (m := m) g c₀ w x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) := by
    intro x
    by_cases hx : x ∈ U
    · have h1 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, dualSection (m := m) g c₀ w x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) x :=
        hv₀.contMDiffAt ((hU.inter (formTriv (m := m) (E := E) c₀).open_baseSet).mem_nhds
          ⟨hx, hχb (hUK hx)⟩)
      exact (θ.contMDiff x).smul_bundle h1
    · have hxL : x ∉ L := fun h => hx (hLU h)
      have hev : (fun y => (⟨y, θ y • dualSection (m := m) g c₀ w y⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) =ᶠ[𝓝 x]
          fun y => (⟨y, 0⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy
        rw [hθ0 y hy, zero_smul]
      exact ((contMDiff_id.zero_bundle (F := E [⋀^Fin m]→L[ℝ] ℝ)
        (V := fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)) x).congr_of_eventuallyEq hev
  let v : DifferentialForm 𝓘(ℝ, E) M m := ⟨fun x => θ x • dualSection (m := m) g c₀ w x, hvsm⟩
  refine ⟨U₁ ∩ U, hU₁o.inter hU, ⟨hcU₁, hcU⟩, v, fun φ hφ => ?_⟩
  have hφ0 : ∀ x ∉ U₁ ∩ U, φ x = 0 := fun x hx => by
    by_contra h
    exact hx (hφ (subset_closure h))
  have hφK : ∀ x ∉ K₀, φ x = 0 := fun x hx => hφ0 x (fun h => hx (hUK h.2))
  have hcrdφ : ∀ i, ContinuousOn (fun x => crd c₀ i (φ x)) K₀ := fun i =>
    (continuousOn_crd c₀ (σ := fun x => φ x) φ.contMDiff.contMDiffOn i).mono
      (fun x hx => ⟨mem_univ _, hχb hx⟩)
  have hBφ : ∀ i, ∃ B : ℝ, ∀ x ∈ K₀, |crd c₀ i (φ x)| ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := hK₀.exists_bound_of_continuousOn (hcrdφ i)
    exact ⟨B, fun x hx => (le_of_eq (Real.norm_eq_abs _).symm).trans (hB x hx)⟩
  choose Bφ hBφ using hBφ
  have hBφ' : ∀ x ∈ K₀, ∀ i, |crd c₀ i (φ x)| ≤ ∑ i, |Bφ i| := fun x hx i =>
    (hBφ i x hx).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |Bφ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  have hmφ : ∀ i, AEStronglyMeasurable (fun x => crd c₀ i (φ x)) (μ.restrict K₀) := fun i =>
    (hcrdφ i).aestronglyMeasurable hK₀.measurableSet
  have hlimφ := tendsto_integral_mei_of_frameLimit g c₀ hK₀ hχb hf hlim
    (σ := fun x => φ x) hφK hBφ' hmφ
  have hval : frameFunctional c₀ f K₀ μ (fun x => φ x) =
      ∫ x, metricExteriorInnerAt g x (v x) (φ x) ∂μ := by
    rw [integral_mei_eq_sum_crd (m := m) g c₀ hK₀ hχb v (σ := fun x => φ x) hφK hBφ' hmφ,
      frameFunctional]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hfw i), ae_restrict_mem hK₀.measurableSet] with x hx hxK
    by_cases hxU' : x ∈ U₁ ∩ U
    · have hθx : θ x = 1 := hU₁θ hxU'.1
      have hmei : metricExteriorInnerAt g x (v x) (frame (m := m) c₀ i x) = w i x := by
        show metricExteriorInnerAt g x (θ x • dualSection (m := m) g c₀ w x)
          (frame (m := m) c₀ i x) = w i x
        rw [metricExteriorInnerAt_smul_left, hθx, one_mul,
          mei_dualSection_frame g c₀ w (hχb (hUK hxU'.2)) i]
      rw [hmei, hx hxU'.2]
    · have h0 : φ x = 0 := hφ0 x hxU'
      show crd c₀ i (φ x) * f i x = crd c₀ i (φ x) * metricExteriorInnerAt g x (v x)
        (frame (m := m) c₀ i x)
      rw [h0, crd_zero c₀ (hχb hxK) i, zero_mul, zero_mul]
  rw [← hval]
  exact hlimφ

end Main

end EllReg

end IndexTheory
