import IndexTheory.EllReg.TwoFormColumn
import IndexTheory.EllReg.ApproxIdentity
import IndexTheory.EllReg.ChartSmooth
import IndexTheory.EllReg.GramForm
import IndexTheory.Connection.ConnectionLaplacianVanishing

/-!
# Local regularity of weak solutions on a closed four-manifold

`exists_smooth_rep_closed`: let `αₙ` be smooth two-forms on a closed four-manifold, Cauchy in `L²`,
whose limit is a weak solution of `Δ₂ u = 0` near a point `c₀` (tested against the generator
`L = Δ_raw − K` on forms supported in an open `Ω ∋ c₀`). Then near `c₀` the limit is represented by
a smooth two-form `v`: `∫ ⟨αₙ, φ⟩ → ∫ ⟨v, φ⟩` for every smooth `φ` supported near `c₀`.
-/

noncomputable section

open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

section Helpers

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private local instance crFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- Frame coordinates of a jointly smooth family of sections are jointly smooth. -/
theorem contMDiffOn_crd_family' {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] (c : M) {S : Set (P × M)}
    {σ : P → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : P × M => (⟨q.2, σ q.1 q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) S)
    (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun q : P × M => crd c i (σ q.1 q.2))
      (S ∩ {q | q.2 ∈ (formTriv (m := m) (E := E) c).baseSet}) := by
  have hmaps : MapsTo (fun q : P × M => (⟨q.2, σ q.1 q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (S ∩ {q | q.2 ∈ (formTriv (m := m) (E := E) c).baseSet})
      (formTriv (m := m) (E := E) c).source :=
    fun q hq => (formTriv (m := m) (E := E) c).mem_source.mpr hq.2
  have h := ((Trivialization.contMDiffOn_iff hmaps).mp (hσ.mono inter_subset_left)).2
  let L : (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ := ((fibreBasis m E).coord i).toContinuousLinearMap
  have h2 := L.contMDiff.comp_contMDiffOn h
  exact h2

end Helpers

section Pieces

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance cpFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance cpMeas : MeasurableSpace M := borel M
private local instance cpBorel : BorelSpace M := ⟨rfl⟩

/-- **The weak equation kills the generator applied to the column.** -/
theorem frameFunctional_formGen_colExt_eq_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    {χ : M → ℝ} {e : M → M → ℝ}
    {C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ}
    (N : ℕ) (c : M) {K₀ : Set M} (hK₀ : IsCompact K₀)
    (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    {α : ℕ → DifferentialForm 𝓘(ℝ, E) M m}
    {f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ}
    (hf : ∀ i, Integrable (f i) ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀))
    (hlim : ∀ i, Tendsto (fun n => ∫ x in K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) -
      f i x| ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop (𝓝 0))
    {Ω : Set M} (hK₀Ω : K₀ ⊆ Ω) (hχK : tsupport χ ⊆ K₀) {V : Set M}
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    (hweak : ∀ φ : DifferentialForm 𝓘(ℝ, E) M m, closure {x | φ x ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (formGen g K (fun y => φ y) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop (𝓝 0))
    {p : M} (hp : p ∈ V) (a : E [⋀^Fin m]→L[ℝ] ℝ) {s : ℝ} (hs : 0 < s) :
    frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      (formGen g K (colExt χ e C N s p a)) = 0 := by
  have hcolT := contMDiffOn_colExt_time (χ := χ) (C := C) N he hβ hs a
  have hι : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun x : M => (p, x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hsm' := hcolT.comp hι.contMDiffOn (fun x (_ : x ∈ (univ : Set M)) =>
    (⟨hp, mem_univ _⟩ : (p, x) ∈ V ×ˢ (univ : Set M)))
  have hsm : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, colExt χ e C N s p a x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) := by
    rw [← contMDiffOn_univ]
    exact hsm'
  let φ : DifferentialForm 𝓘(ℝ, E) M m := ⟨fun x => colExt χ e C N s p a x, hsm⟩
  -- the column vanishes near every point off the support of `χ`
  have hloc : ∀ x ∉ tsupport χ, ∀ᶠ y in 𝓝 x, colExt χ e C N s p a y = 0 := by
    intro x hx
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    have hχy : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [colExt, hχy]
  have hφs : closure {x | φ x ≠ 0} ⊆ Ω := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)).trans (hχK.trans hK₀Ω)
    by_contra hxχ
    exact hx (hloc x hxχ).self_of_nhds
  have hlim1 := hweak φ hφs
  -- the generator applied to the column
  let σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ :=
    formGen g K (colExt χ e C N s p a)
  have hσ0 : ∀ x ∉ K₀, σ x = 0 := by
    intro x hx
    have hxχ : x ∉ tsupport χ := fun h => hx (hχK h)
    have h1 : rawBundleConnLap g ((LeviCivita g).alternating m) (colExt χ e C N s p a) x = 0 :=
      rawBundleConnLap_eq_zero_of_eventuallyEq_zero g _ (hloc x hxχ)
    simp only [σ, formGen, h1, (hloc x hxχ).self_of_nhds, map_zero, sub_zero]
  have hσsm : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) := by
    have hsm2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun z : ℝ × M => (⟨z.2, colExt χ e C N s p a z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
        ((univ : Set ℝ) ×ˢ (univ : Set M)) :=
      (hsm.comp contMDiff_snd).contMDiffOn
    have h := contMDiffOn_formGen_param (g := g) (K := K) (IP := 𝓘(ℝ, ℝ)) (P := ℝ)
      (isOpen_univ.prod isOpen_univ) (σ := fun (_ : ℝ) x => colExt χ e C N s p a x) hsm2
    have hι2 : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun x : M => ((0 : ℝ), x)) :=
      contMDiff_const.prodMk contMDiff_id
    have h2 := h.comp hι2.contMDiffOn (fun x (_ : x ∈ (univ : Set M)) =>
      (⟨mem_univ _, mem_univ _⟩ : ((0 : ℝ), x) ∈ (univ : Set ℝ) ×ˢ (univ : Set M)))
    rw [← contMDiffOn_univ]
    exact h2
  have hcrd : ∀ i, ContinuousOn (fun x => crd c i (σ x)) K₀ := fun i =>
    (continuousOn_crd c hσsm.contMDiffOn i).mono (fun x hx => ⟨mem_univ _, hK₀b hx⟩)
  have hB : ∀ i, ∃ B : ℝ, ∀ x ∈ K₀, |crd c i (σ x)| ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := hK₀.exists_bound_of_continuousOn (hcrd i)
    exact ⟨B, fun x hx => (le_of_eq (Real.norm_eq_abs _).symm).trans (hB x hx)⟩
  choose B hB using hB
  have hlim2 := tendsto_integral_mei_of_frameLimit g c hK₀ hK₀b hf hlim hσ0 (B := ∑ i, |B i|)
    (fun x hx i => (hB i x hx).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))))
    (fun i => (hcrd i).aestronglyMeasurable hK₀.measurableSet)
  exact tendsto_nhds_unique hlim2 hlim1

/-- **The candidate representative is `C^{N-2}` in the centre.** -/
theorem contMDiffOn_vfun (hn : (Module.finrank ℝ E : ℝ) = 4) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    {χ : M → ℝ} {e : M → M → ℝ}
    {C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ}
    (N : ℕ) (hN : 2 ≤ N) (c : M) {K₀ : Set M} (hK₀ : IsCompact K₀)
    (hK₀s : K₀ ⊆ (chartAt E c).source) (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    {f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ}
    (hf : ∀ i, Integrable (f i) ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀))
    {U V : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U)) (hV : IsOpen V)
    (hUV : closure U ⊆ V)
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (he0 : ∀ p ∈ V, ∀ q, 0 ≤ e p q)
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    {W : Set (M × M)} (hW : IsOpen W) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hgap : ∀ p ∈ closure U, ∀ q, (p, q) ∉ W → c₁ ≤ e p q)
    (hnear : ∀ z ∈ W, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) •
        ((e z.1 z.2 / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • (χ z.2 ^ 2 • C z.1 a k z.2)) +
          ∑ k ∈ Finset.range (N + 1),
            ((k : ℝ) * s ^ (k - 1)) • (χ z.2 ^ 2 • C z.1 a k z.2)) -
      (rawBundleConnLap g ((LeviCivita g).alternating m)
          (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
            (fun j y => χ y ^ 2 • C z.1 a j y) N s) z.2 -
        K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
          (fun j y => χ y ^ 2 • C z.1 a j y) N s z.2)) =
      (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (fun y => χ y ^ 2 • C z.1 a N y) z.2 -
          K z.2 (χ z.2 ^ 2 • C z.1 a N z.2)))
    (a : E [⋀^Fin m]→L[ℝ] ℝ) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (((N - 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun p => vfun g K χ e C N c f K₀ p a) U := by
  have hUV' : U ⊆ V := subset_closure.trans hUV
  let Wset : Set M := (chartAt E c).source ∩ (formTriv (m := m) (E := E) c).baseSet
  have hWset : IsOpen Wset := (chartAt E c).open_source.inter
    (formTriv (m := m) (E := E) c).open_baseSet
  have hK₀W : K₀ ⊆ Wset := fun x hx => ⟨hK₀s hx, hK₀b hx⟩
  have hman : IsManifold 𝓘(ℝ, E) (((N - 2 : ℕ) : ℕ∞) : WithTop ℕ∞) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  -- the column at time one
  have hcol1 := contMDiffOn_colExt_time (χ := χ) (C := C) N he hβ one_pos a
  have hA : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun p => ∫ x in K₀, crd c i (colExt χ e C N 1 p a x) * f i x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) V := by
    intro i
    have hG := (contMDiffOn_crd_family' c (σ := fun p x => colExt χ e C N 1 p a x) hcol1 i).mono
      (fun q (hq : q ∈ V ×ˢ Wset) => (⟨⟨hq.1, mem_univ _⟩, hq.2.2⟩ :
        q ∈ (V ×ˢ (univ : Set M)) ∩ {q | q.2 ∈ (formTriv (m := m) (E := E) c).baseSet}))
    exact contMDiffOn_setIntegral_mul (n := ⊤) g c hK₀ hWset hK₀W inter_subset_left (hf i) hV hG
  -- the time-integrated residual
  obtain ⟨ρ, hρ, hρW, hρgap⟩ := exists_nearFar_cutoff (E := E) hUc hUV he.continuousOn hW hc₁ hgap
  have hq := contMDiffOn_qCoord (g := g) (K := K) (χ := χ) (C := C) N hn hN c hV he he0 hβ hnear
    hUV' hρ hρW (fun p hp q hpq => hρgap p (subset_closure hp) q hpq)
  have hB : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (((N - 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun p => ∫ x in K₀, (fibreBasis m E).repr (qCoord g K χ e C N c ((p, a), x)) i * f i x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) U := by
    intro i
    let L : (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ := ((fibreBasis m E).coord i).toContinuousLinearMap
    have hι : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E))
        ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)) ∞
        (fun q : M × M => ((q.1, a), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    have hq2 := hq.comp (hι.contMDiffOn.of_le (natCast_le_infty (N - 2))) (fun q (hq : q ∈ U ×ˢ Wset) =>
      (⟨hq.1, hq.2.2⟩ : ((q.1, a), q.2) ∈ {z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M |
        z.1.1 ∈ U ∧ z.2 ∈ (formTriv (m := m) (E := E) c).baseSet}))
    have hq3 := L.contMDiff.comp_contMDiffOn hq2
    have hG : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (((N - 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun q : M × M => (fibreBasis m E).repr (qCoord g K χ e C N c ((q.1, a), q.2)) i)
        (U ×ˢ Wset) := by
      rw [WithTop.coe_natCast]
      exact hq3
    exact contMDiffOn_setIntegral_mul (n := ((N - 2 : ℕ) : ℕ∞)) g c hK₀ hWset hK₀W
      inter_subset_left (hf i) hU hG
  have hA' : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (((N - 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun p => ∫ x in K₀, crd c i (colExt χ e C N 1 p a x) * f i x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) U :=
    fun i => ((hA i).of_le (WithTop.coe_le_coe.mpr le_top)).mono hUV'
  have hsumA := contMDiffOn_finsetSum (t := Finset.univ) (fun i _ => hA' i)
  have hsumB := contMDiffOn_finsetSum (t := Finset.univ) (fun i _ => hB i)
  refine (hsumA.sub hsumB).congr (fun p _ => ?_)
  rfl

end Pieces

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance cmFD : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance cmMeas : MeasurableSpace M := borel M
private local instance cmBorel : BorelSpace M := ⟨rfl⟩

/-- **Local regularity on a closed four-manifold.** An `L²`-Cauchy sequence of smooth two-forms
whose limit weakly solves `Δ₂ u = 0` on an open set `Ω` (tested against the generator
`L = Δ_raw − K` on smooth two-forms supported in `Ω`) is represented near every point of `Ω` by a
smooth two-form. -/
theorem exists_smooth_rep_closed (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c₀ : M) {Ω : Set M} (hΩ : IsOpen Ω) (hc₀ : c₀ ∈ Ω)
    (α : ℕ → DifferentialForm 𝓘(ℝ, E) M 2)
    (hα : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x, metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ ε)
    (hweak : ∀ φ : DifferentialForm 𝓘(ℝ, E) M 2, closure {x | φ x ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x)
        (formGen g (metricTwoFormCurvaturePotential g) (fun y => φ y) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop (𝓝 0)) :
    ∃ U' : Set M, IsOpen U' ∧ c₀ ∈ U' ∧ ∃ v : DifferentialForm 𝓘(ℝ, E) M 2,
      ∀ φ : DifferentialForm 𝓘(ℝ, E) M 2, closure {x | φ x ≠ 0} ⊆ U' →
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
  let K := metricTwoFormCurvaturePotential g
  obtain ⟨U, V, χ, e, C, hU, hcU, hUc, hV, hUV, hχ, hχc, hUχ, hχΩ, hχs, hχb, he, he0, hβ,
    ⟨W, c₁, hW, hc₁, hgap, hnear⟩, hres, hP2c, hP2x, hP4⟩ :=
    exists_twoForm_column hn g c₀ hΩ hc₀
  let K₀ : Set M := tsupport χ
  have hK₀ : IsCompact K₀ := hχc
  obtain ⟨f, hf, hlim⟩ := exists_frame_limit (m := 2) g c₀ hK₀ hχb α hα
  have hsupp : ∀ N s p a x, x ∉ K₀ → colExt χ e C N s p a x = 0 := by
    intro N s p a x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [colExt, hχx]
  -- the representation for each order
  have hrep : ∀ N : ℕ, 6 ≤ N → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (ϕ : M → ℝ), Continuous ϕ →
      tsupport ϕ ⊆ closure U →
      ∑ i, ∫ x in K₀, (ϕ x * (fibreBasis 2 E).repr a i) * f i x ∂μ =
        ∫ p, ϕ p * vfun g K χ e C N c₀ f K₀ p a ∂μ := by
    intro N hN a ϕ hϕ hϕU
    obtain ⟨A, hA⟩ := hres N hN a
    exact integral_mul_vfun hn g K N c₀ hK₀ hχb hf hlim hV hUV hUχ hUc he hβ a
      (fun s p x hx => hsupp N s p a x hx) (hP2c N a) (hP2x N a) (fun p hp h => hP4 N p hp a h)
      (fun p hp s hs => frameFunctional_formGen_colExt_eq_zero g K N c₀ hK₀ hχb hf hlim hχΩ
        subset_rfl he hβ hweak (hUV hp) a hs)
      (fun p hp s hs x _ => hA p hp s hs x) hϕ hϕU
  have hsmooth : ∀ N : ℕ, 6 ≤ N → ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (((N - 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun p => vfun g K χ e C N c₀ f K₀ p a) U := fun N hN a =>
    contMDiffOn_vfun hn g K N (by omega) c₀ hK₀ hχs hχb hf hU hUc hV hUV he he0 hβ hW hc₁ hgap
      (hnear N) a
  -- each `vfun` agrees almost everywhere on `U` with the frame limit
  have hae : ∀ N : ℕ, 6 ≤ N → ∀ j, ∀ᵐ x ∂μ, x ∈ U →
      K₀.indicator (f j) x - vfun g K χ e C N c₀ f K₀ x (fibreBasis 2 E j) = 0 := by
    intro N hN j
    have hcont : ContinuousOn (fun x => vfun g K χ e C N c₀ f K₀ x (fibreBasis 2 E j)) U :=
      (hsmooth N hN _).continuousOn
    refine hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := 𝓘(ℝ, E)) ?_ ?_
    · refine (((integrable_indicator_iff hK₀.measurableSet).mpr (hf j)).locallyIntegrable
        |>.locallyIntegrableOn U).sub ?_
      exact hcont.locallyIntegrableOn hU.measurableSet
    · intro ψ hψ hψc hψU
      have hψU' : tsupport ψ ⊆ closure U := hψU.trans subset_closure
      have h1 := hrep N hN (fibreBasis 2 E j) ψ hψ.continuous hψU'
      have hsingle : ∑ i, ∫ x in K₀, (ψ x * (fibreBasis 2 E).repr (fibreBasis 2 E j) i) * f i x ∂μ =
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
      have hi2 : Integrable (fun x => ψ x * vfun g K χ e C N c₀ f K₀ x (fibreBasis 2 E j)) μ :=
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
  let w : Fin (Module.finrank ℝ (E [⋀^Fin 2]→L[ℝ] ℝ)) → M → ℝ := fun j x =>
    vfun g K χ e C 6 c₀ f K₀ x (fibreBasis 2 E j)
  have hagree : ∀ N : ℕ, 6 ≤ N → ∀ j,
      EqOn (fun x => vfun g K χ e C N c₀ f K₀ x (fibreBasis 2 E j)) (w j) U := by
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
    have h := hsmooth (k + 8) (by omega) (fibreBasis 2 E j)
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
  have hv₀ := contMDiffOn_dualSection (m := 2) g c₀ hw
  obtain ⟨L, hL, hcL, hLU⟩ := exists_compact_subset hU hcU
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E)
    (n := (⊤ : ℕ∞)) (isClosed_singleton (x := c₀)) (singleton_subset_iff.mpr hcL)
  have hθev : ∀ᶠ x in 𝓝 c₀, θ x = 1 := (eventually_nhdsSet_iff_forall.mp hθ1) c₀ rfl
  obtain ⟨U₁, hU₁θ, hU₁o, hcU₁⟩ := mem_nhds_iff.mp hθev
  have hvsm : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, θ x • dualSection (m := 2) g c₀ w x⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ))) := by
    intro x
    by_cases hx : x ∈ U
    · have h1 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, dualSection (m := 2) g c₀ w x⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ))) x :=
        hv₀.contMDiffAt ((hU.inter (formTriv (m := 2) (E := E) c₀).open_baseSet).mem_nhds
          ⟨hx, hχb (hUK hx)⟩)
      exact (θ.contMDiff x).smul_bundle h1
    · have hxL : x ∉ L := fun h => hx (hLU h)
      have hev : (fun y => (⟨y, θ y • dualSection (m := 2) g c₀ w y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ))) =ᶠ[𝓝 x]
          fun y => (⟨y, 0⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy
        rw [hθ0 y hy, zero_smul]
      exact ((contMDiff_id.zero_bundle (F := E [⋀^Fin 2]→L[ℝ] ℝ)
        (V := fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)) x).congr_of_eventuallyEq hev
  let v : DifferentialForm 𝓘(ℝ, E) M 2 := ⟨fun x => θ x • dualSection (m := 2) g c₀ w x, hvsm⟩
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
    rw [integral_mei_eq_sum_crd (m := 2) g c₀ hK₀ hχb v (σ := fun x => φ x) hφK hBφ' hmφ,
      frameFunctional]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hfw i), ae_restrict_mem hK₀.measurableSet] with x hx hxK
    by_cases hxU' : x ∈ U₁ ∩ U
    · have hθx : θ x = 1 := hU₁θ hxU'.1
      have hmei : metricExteriorInnerAt g x (v x) (frame (m := 2) c₀ i x) = w i x := by
        show metricExteriorInnerAt g x (θ x • dualSection (m := 2) g c₀ w x)
          (frame (m := 2) c₀ i x) = w i x
        rw [metricExteriorInnerAt_smul_left, hθx, one_mul,
          mei_dualSection_frame g c₀ w (hχb (hUK hxU'.2)) i]
      rw [hmei, hx hxU'.2]
    · have h0 : φ x = 0 := hφ0 x hxU'
      show crd c₀ i (φ x) * f i x = crd c₀ i (φ x) * metricExteriorInnerAt g x (v x)
        (frame (m := 2) c₀ i x)
      rw [h0, crd_zero c₀ (hχb hxK) i, zero_mul, zero_mul]
  rw [← hval]
  exact hlimφ

end Main

end EllReg

end IndexTheory
