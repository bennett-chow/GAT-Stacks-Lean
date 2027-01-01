import IndexTheory.Analysis.TimeDependentFormL2
import IndexTheory.Analysis.SmoothFormL2Pairing
import IndexTheory.Integration.MetricFormL2Pairing
import IndexTheory.Connection.ConnectionLaplacianParameter
import IndexTheory.Connection.ConnectionLaplacianLinearity
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating
import IndexTheory.Geometry.WhitneyFormMetricBound

/-!
# Weak heat equation for glued Gaussian parametrices

If `G` solves the pointwise heat equation `∂ₛ G = R + (Δ_raw − K) G` in its first point variable,
with columns jointly smooth in time and point, and a Laplacian `Δ` on smooth `m`-forms satisfies
`Δ α = −(Δ_raw α − K α)` pointwise and is `L²`-symmetric on smooth forms, then for every smooth
`m`-form `h`: `d/ds ∫ ⟨h, G s · y b⟩ = ∫ ⟨h, R s · y b⟩ − ∫ ⟨Δ h, G s · y b⟩` (weak heat equation).
-/

noncomputable section

namespace IndexTheory

section WeakHeatGlued
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open Analysis
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance wkMeasM : MeasurableSpace M := borel M
private local instance wkBorelM : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
/-- The pointwise heat generator `Δ_raw − K` preserves joint smoothness in a real parameter. -/
theorem contMDiffOn_formGen_partial {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    {U : Set (ℝ × M)} (hU : IsOpen U)
    {σ : ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, rawBundleConnLap g ((LeviCivita g).alternating m) (σ z.1) z.2 -
        K z.2 (σ z.1 z.2)⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) U := by
  have h1 : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hΔ := contMDiffOn_rawBundleConnLap_partial (IP := 𝓘(ℝ, ℝ)) g
    ((LeviCivita g).alternating m) inferInstance hU (σ := σ) hσ
  have hKs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))) ∞
      (fun z : ℝ × M => (⟨z.2, K z.2⟩ : TotalSpace
        ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
        (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) :=
    K.contMDiff.comp contMDiff_snd
  have hpot := hKs.contMDiffOn.clm_bundle_apply (F₂ := E [⋀^Fin m]→L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) hσ
  have h := hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot)
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

/-- **Weak heat equation for a glued kernel.** -/
theorem hasDerivAt_integral_inner_of_strong_heat {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (Δ : DifferentialForm 𝓘(ℝ, E) M m →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M m)
    (hbridge : ∀ (α : DifferentialForm 𝓘(ℝ, E) M m) (x : M),
      Δ α x = -(rawBundleConnLap g ((LeviCivita g).alternating m) (fun y => α y) x -
        K x (α x)))
    (hadj : ∀ α β : DifferentialForm 𝓘(ℝ, E) M m,
      metricFormL2Inner g (Δ α) β = metricFormL2Inner g α (Δ β))
    (G R : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
    (hheat : ∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating m)
              (fun x' => G s x' y b) x - K x (G s x y b))) s)
    (hJ : ∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ))
    (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M m) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => ∫ x, metricExteriorInnerAt g x (h x) (G r x y b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      ((∫ x, metricExteriorInnerAt g x (h x) (R s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) -
        ∫ x, metricExteriorInnerAt g x ((Δ h) x) (G s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) s := by
  classical
  have hRs : ∀ r : ℝ, 0 < r → ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x' => (⟨x', R r x' y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) := fun r hr => by
    have hι : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun x' : M => (r, x')) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp ((hJ y b).2.comp hι.contMDiffOn (fun x' _ => ⟨hr, mem_univ _⟩))
  let P : ℝ → DifferentialForm 𝓘(ℝ, E) M m := fun r =>
    if hr : 0 < r then ⟨fun x' => G r x' y b, (hheat r hr y b).1⟩ else 0
  let F : ℝ → DifferentialForm 𝓘(ℝ, E) M m := fun r =>
    if hr : 0 < r then ⟨fun x' => R r x' y b, hRs r hr⟩ else 0
  have hPv : ∀ r : ℝ, 0 < r → ∀ x', P r x' = G r x' y b := fun r hr x' => by
    simp only [P, hr, ↓reduceDIte]; rfl
  have hFv : ∀ r : ℝ, 0 < r → ∀ x', F r x' = R r x' y b := fun r hr x' => by
    simp only [F, hr, ↓reduceDIte]; rfl
  have hPfun : ∀ r : ℝ, 0 < r → (fun x' => P r x') = fun x' => G r x' y b := fun r hr =>
    funext (hPv r hr)
  let Df : ℝ → DifferentialForm 𝓘(ℝ, E) M m := fun r => F r - Δ (P r)
  have hDf : ∀ r : ℝ, 0 < r → ∀ x', Df r x' =
      @HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x' [⋀^Fin m]→L[ℝ] ℝ)
        (TangentSpace 𝓘(ℝ, E) x' [⋀^Fin m]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x' [⋀^Fin m]→L[ℝ] ℝ) _
        (R r x' y b) (rawBundleConnLap g ((LeviCivita g).alternating m)
          (fun x'' => G r x'' y b) x' - K x' (G r x' y b)) := by
    intro r hr x'
    show (F r - Δ (P r)) x' = _
    rw [DifferentialForm.sub_apply, hbridge, hPfun r hr, hFv r hr x', hPv r hr x']
    congr 1
    have hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x' [⋀^Fin m]→L[ℝ] ℝ, (-1 : ℝ) • -v = v := fun v => by
      ext u
      simp
    exact hneg _
  have hDsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, Df z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) := by
    have hh := (hJ y b).2.add_bundle (contMDiffOn_formGen_partial g K (isOpen_Ioi.prod isOpen_univ)
      (σ := fun r x' => G r x' y b) (hJ y b).1)
    refine hh.congr (fun z hz => ?_)
    rw [hDf z.1 hz.1 z.2]
  have hd : ∀ r ∈ Ioi (0 : ℝ), ∀ x' : M, HasDerivAt (fun r' => P r' x') (Df r x') r := by
    intro r hr x'
    rw [hDf r hr x']
    refine ((hheat r hr y b).2 x').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    exact hPv r' hr' x'
  have hderiv : HasDerivAt (fun r => smoothFormToAlternatingL2 g m (P r))
      (smoothFormToAlternatingL2 g m (Df s)) s :=
    hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn g P Df isOpen_Ioi hDsm hd hs
  -- pair with the fixed test form
  have hpair := ((innerSL ℝ (smoothFormToAlternatingL2 g m h)).hasFDerivAt).comp_hasDerivAt s hderiv
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hval : ∀ r : ℝ, 0 < r → inner ℝ (smoothFormToAlternatingL2 g m h) (smoothFormToAlternatingL2 g m (P r)) =
      (m.factorial : ℝ) * ∫ x, metricExteriorInnerAt g x (h x) (G r x y b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := by
    intro r hr
    rw [smoothFormToAlternatingL2_inner]
    unfold metricFormL2Inner
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x =>
      congrArg (fun v => metricExteriorInnerAt g x (h x) v) (hPv r hr x))
  have hD : inner ℝ (smoothFormToAlternatingL2 g m h) (smoothFormToAlternatingL2 g m (Df s)) =
      (m.factorial : ℝ) * ((∫ x, metricExteriorInnerAt g x (h x) (R s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) -
        ∫ x, metricExteriorInnerAt g x ((Δ h) x) (G s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
    rw [smoothFormToAlternatingL2_inner]
    have hsplit : metricFormL2Inner g h (Df s) =
        metricFormL2Inner g h (F s) - metricFormL2Inner g h (Δ (P s)) := by
      unfold metricFormL2Inner
      rw [← integral_sub (integrable_metricExteriorInnerAt g h (F s))
        (integrable_metricExteriorInnerAt g h (Δ (P s)))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show metricExteriorInnerAt g x (h x) ((F s - Δ (P s)) x) = _
      rw [DifferentialForm.sub_apply, metricExteriorInnerAt_symm,
        metricExteriorInnerAt_add_left, metricExteriorInnerAt_smul_left,
        metricExteriorInnerAt_symm g x (F s x), metricExteriorInnerAt_symm g x (Δ (P s) x)]
      ring
    rw [hsplit, ← hadj]
    unfold metricFormL2Inner
    congr 2
    · exact integral_congr_ae (ae_of_all _ fun x =>
        congrArg (fun v => metricExteriorInnerAt g x (h x) v) (hFv s hs x))
    · exact integral_congr_ae (ae_of_all _ fun x =>
        congrArg (fun v => metricExteriorInnerAt g x ((Δ h) x) v) (hPv s hs x))
  have hpair' : HasDerivAt (fun r => (m.factorial : ℝ) * ∫ x, metricExteriorInnerAt g x (h x)
      (G r x y b) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      ((m.factorial : ℝ) * ((∫ x, metricExteriorInnerAt g x (h x) (R s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) -
        ∫ x, metricExteriorInnerAt g x ((Δ h) x) (G s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)) s := by
    rw [← hD]
    refine hpair.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact (hval r hr).symm
  have h2 := hpair'.const_mul ((m.factorial : ℝ)⁻¹)
  simp only [← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul] at h2
  exact h2

end WeakHeatGlued

end IndexTheory
