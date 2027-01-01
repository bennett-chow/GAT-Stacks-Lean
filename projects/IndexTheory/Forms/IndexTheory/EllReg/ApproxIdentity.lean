import IndexTheory.EllReg.WeakColumn

/-!
# The weak approximate identity of the Gaussian column

For a continuous `ϕ` supported in `closure U` and an input `a`, the centre-integrated column
`∫ ϕ(p) T(P_s(·; p, a)) dp` tends to `T(ϕ · e.symmL a) = ∑ᵢ ∫_{K₀} ϕ aᵢ fᵢ` as `s → 0⁺`, where `T`
is the limit functional of an `L²`-Cauchy sequence of smooth forms. The proof tests the column
against the smooth `αₙ` (where (P4') applies) and passes to the limit with (P2).
-/

noncomputable section

open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

/-- A continuous weight with closed support in an open set `V` times a function continuous on
`V × T` is continuous on `univ × T`. -/
theorem continuousOn_mul_of_tsupport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ϕ : X → ℝ} (hϕ : Continuous ϕ) {V : Set X} (hV : IsOpen V) (hϕV : tsupport ϕ ⊆ V)
    {G : X × Y → ℝ} {T : Set Y} (hG : ContinuousOn G (V ×ˢ T)) :
    ContinuousOn (fun q : X × Y => ϕ q.1 * G q) (univ ×ˢ T) := by
  intro q hq
  by_cases hqV : q.1 ∈ V
  · have hG' : ContinuousWithinAt G (univ ×ˢ T) q :=
      (hG q ⟨hqV, hq.2⟩).mono_of_mem_nhdsWithin (by
        rw [mem_nhdsWithin]
        exact ⟨V ×ˢ univ, hV.prod isOpen_univ, ⟨hqV, mem_univ _⟩,
          fun z hz => ⟨hz.1.1, hz.2.2⟩⟩)
    exact ((hϕ.comp continuous_fst).continuousAt.continuousWithinAt).mul hG'
  · have hnot : q.1 ∉ tsupport ϕ := fun h => hqV (hϕV h)
    have hev : ϕ =ᶠ[𝓝 q.1] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev' : (fun z : X × Y => ϕ z.1 * G z) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually hev] with z hz
      simp only [Pi.zero_apply] at hz
      rw [hz, zero_mul]
    refine (continuousWithinAt_const.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds hev') ?_)
    have h0 : ϕ q.1 = 0 := image_eq_zero_of_notMem_tsupport hnot
    rw [h0, zero_mul]

section Approx

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance aiFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance aiMeas : MeasurableSpace M := borel M
private local instance aiBorel : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] in
theorem crd_symmL (c : M) (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) {x : M}
    (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) (a : E [⋀^Fin m]→L[ℝ] ℝ) :
    crd c i ((formTriv (m := m) (E := E) c).symmL ℝ x a) = (fibreBasis m E).repr a i := by
  simp [crd, Trivialization.symmL_apply _ hx, Trivialization.apply_mk_symm _ hx]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The column at a fixed positive time is jointly smooth in centre and point over `V × M`. -/
theorem contMDiffOn_colExt_time {χ : M → ℝ} {e : M → M → ℝ}
    {C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ}
    (N : ℕ) {V : Set M}
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    {s : ℝ} (hs : 0 < s) (a : E [⋀^Fin m]→L[ℝ] ℝ) :
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : M × M => (⟨q.2, colExt χ e C N s q.1 a q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (V ×ˢ univ) := by
  have hι : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E)) ∞
      (fun q : M × M => ((s, (q.1, a)), q.2)) :=
    (contMDiff_const.prodMk (contMDiff_fst.prodMk contMDiff_const)).prodMk contMDiff_snd
  have h := (contMDiffOn_colExt (χ := χ) (C := C) N he hβ).comp hι.contMDiffOn
    (fun q (hq : q ∈ V ×ˢ (univ : Set M)) => (⟨hq.1, Or.inl hs⟩ :
      ((s, (q.1, a)), q.2) ∈ colDom e V))
  exact h

/-- The pairing of the smooth forms `αₙ` with a section vanishing off `K₀` in frame coordinates. -/
theorem integral_mei_eq_sum_crd (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    (β : DifferentialForm 𝓘(ℝ, E) M m)
    {σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ} (hσ0 : ∀ x ∉ K₀, σ x = 0)
    {B : ℝ} (hσB : ∀ x ∈ K₀, ∀ i, |crd c i (σ x)| ≤ B)
    (hσm : ∀ i, AEStronglyMeasurable (fun x => crd c i (σ x))
      ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀)) :
    ∫ x, metricExteriorInnerAt g x (β x) (σ x) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g =
      ∑ i, ∫ x in K₀, crd c i (σ x) * metricExteriorInnerAt g x (β x) (frame c i x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  have hu : ∀ i, Integrable (fun x => metricExteriorInnerAt g x (β x) (frame c i x))
      (μ.restrict K₀) := fun i =>
    ((continuousOn_mei_frame g c β.contMDiff i).mono hK₀b).integrableOn_compact hK₀
  have hbdd : ∀ i, ∀ᵐ x ∂(μ.restrict K₀), ‖crd c i (σ x)‖ ≤ B := fun i =>
    (ae_restrict_mem hK₀.measurableSet).mono (fun x hx => by
      rw [Real.norm_eq_abs]; exact hσB x hx i)
  have h0 : ∀ x ∉ K₀, metricExteriorInnerAt g x (β x) (σ x) = 0 := by
    intro x hx
    rw [hσ0 x hx, metricExteriorInnerAt_symm, metricExteriorInnerAt_zero_left]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← integral_finsetSum _ (fun i _ => (hu i).bdd_mul (hσm i) (hbdd i))]
  refine setIntegral_congr_fun hK₀.measurableSet (fun x hx => ?_)
  exact mei_eq_sum_crd g c (hK₀b hx) _ _

/-- **The weak approximate identity.** -/
theorem tendsto_centreIntegral_colExt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {χ : M → ℝ} {e : M → M → ℝ}
    {C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ}
    (N : ℕ) (c : M) {K₀ : Set M} (hK₀ : IsCompact K₀)
    (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    {α : ℕ → DifferentialForm 𝓘(ℝ, E) M m}
    {f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ}
    (hf : ∀ i, Integrable (f i) ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀))
    (hlim : ∀ i, Tendsto (fun n => ∫ x in K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) -
      f i x| ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop (𝓝 0))
    {U V : Set M} (hV : IsOpen V) (hUV : closure U ⊆ V) (hUK : closure U ⊆ K₀)
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    (a : E [⋀^Fin m]→L[ℝ] ℝ) (hsupp : ∀ s p x, x ∉ K₀ → colExt χ e C N s p a x = 0)
    (hP2c : ∃ A : ℝ, ∀ ψ : M → ℝ, Continuous ψ → (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) →
      tsupport ψ ⊆ closure U → ∀ x : M, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (colExt χ e C N s p a x)
        (colExt χ e C N s p a x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hP2x : ∃ A : ℝ, ∀ p ∈ closure U, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ x, Real.sqrt (metricExteriorInnerAt g x (colExt χ e C N s p a x)
        (colExt χ e C N s p a x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hP4 : ∀ p ∈ closure U, ∀ h : DifferentialForm 𝓘(ℝ, E) M m,
      Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (colExt χ e C N s p a x)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g p (h p)
          ((formTriv (m := m) (E := E) c).symmL ℝ p a))))
    {ϕ : M → ℝ} (hϕ : Continuous ϕ) (hϕU : tsupport ϕ ⊆ closure U) :
    Tendsto (fun s => ∫ p, ϕ p * frameFunctional c f K₀
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (colExt χ e C N s p a)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (𝓝[>] 0)
      (𝓝 (∑ i, ∫ x in K₀, (ϕ x * (fibreBasis m E).repr a i) * f i x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  have hμfin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have hfin : IsFiniteMeasure (μ.restrict K₀) := inferInstance
  let B0 : Set M := (formTriv (m := m) (E := E) c).baseSet
  obtain ⟨Cc, hCc0, hCc, -⟩ := exists_frame_comparability (m := m) g c hK₀ hK₀b
  obtain ⟨Φ, hΦ⟩ := isCompact_univ.exists_bound_of_continuousOn hϕ.continuousOn
  let Φ' : ℝ := max Φ 0
  have hΦ' : ∀ p, |ϕ p| ≤ Φ' := fun p =>
    (le_of_eq (Real.norm_eq_abs _).symm).trans ((hΦ p (mem_univ _)).trans (le_max_left _ _))
  have hΦ0 : 0 ≤ Φ' := le_max_right _ _
  obtain ⟨A₂, hA₂⟩ := hP2c
  obtain ⟨A₃, hA₃⟩ := hP2x
  have hϕV : tsupport ϕ ⊆ V := hϕU.trans hUV
  -- smoothness and continuity at a fixed positive time
  have hcol : ∀ s, 0 < s → ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : M × M => (⟨q.2, colExt χ e C N s q.1 a q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (V ×ˢ univ) := fun s hs => contMDiffOn_colExt_time N he hβ hs a
  have hcrd : ∀ s, 0 < s → ∀ i, ContinuousOn (fun q : M × M => crd c i (colExt χ e C N s q.1 a q.2))
      (V ×ˢ B0) := by
    intro s hs i
    have h := continuousOn_crd_family c (σ := fun p x => colExt χ e C N s p a x) (hcol s hs) i
    exact h.mono (fun q hq => ⟨⟨hq.1, mem_univ _⟩, hq.2⟩)
  have hmeiS : ∀ s, 0 < s → ContinuousOn (fun q : M × M => Real.sqrt (metricExteriorInnerAt g q.2
      (colExt χ e C N s q.1 a q.2) (colExt χ e C N s q.1 a q.2))) (V ×ˢ univ) := by
    intro s hs
    have h := (contMDiffOn_metricExteriorInnerAt_partial (IP := 𝓘(ℝ, E)) g
      (α := fun p x => colExt χ e C N s p a x) (β := fun p x => colExt χ e C N s p a x)
      (hcol s hs) (hcol s hs)).continuousOn
    exact Real.continuous_sqrt.comp_continuousOn h
  have hmeiA : ∀ n, ∀ s, 0 < s → ContinuousOn (fun q : M × M => metricExteriorInnerAt g q.2
      (α n q.2) (colExt χ e C N s q.1 a q.2)) (V ×ˢ univ) := by
    intro n s hs
    have hα : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun q : M × M => (⟨q.2, α n q.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
        (V ×ˢ univ) := ((α n).contMDiff.comp contMDiff_snd).contMDiffOn
    have h := (contMDiffOn_metricExteriorInnerAt_partial (IP := 𝓘(ℝ, E)) g
      (α := fun _ x => α n x) (β := fun p x => colExt χ e C N s p a x) hα (hcol s hs)).continuousOn
    exact h
  -- the weight in the evaluation variable
  let H : ℝ → M → Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → ℝ := fun s x i =>
    ∫ p, ϕ p * crd c i (colExt χ e C N s p a x) ∂μ
  -- joint measurability and boundedness on the support of `ϕ`
  have hjoint : ∀ s, 0 < s → ∀ i, ContinuousOn
      (fun q : M × M => ϕ q.1 * crd c i (colExt χ e C N s q.1 a q.2)) (univ ×ˢ B0) :=
    fun s hs i => continuousOn_mul_of_tsupport hϕ hV hϕV (hcrd s hs i)
  have hjointB : ∀ s, 0 < s → ∀ i, ∃ B : ℝ, ∀ p, ∀ x ∈ K₀,
      |ϕ p * crd c i (colExt χ e C N s p a x)| ≤ B := by
    intro s hs i
    obtain ⟨B, hB⟩ := (isCompact_univ.prod hK₀).exists_bound_of_continuousOn
      ((hjoint s hs i).mono (prod_mono subset_rfl hK₀b))
    exact ⟨B, fun p x hx => (le_of_eq (Real.norm_eq_abs _).symm).trans (hB (p, x) ⟨mem_univ _, hx⟩)⟩
  have hjointM : ∀ s, 0 < s → ∀ i, AEStronglyMeasurable
      (fun q : M × M => ϕ q.1 * crd c i (colExt χ e C N s q.1 a q.2)) (μ.prod (μ.restrict K₀)) := by
    intro s hs i
    have h := ((hjoint s hs i).mono (prod_mono subset_rfl hK₀b)).aestronglyMeasurable
      (μ := μ.prod μ) (MeasurableSet.univ.prod hK₀.measurableSet)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  -- (F1) Fubini
  have hF1 : ∀ s, 0 < s → ∀ w : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ,
      (∀ i, Integrable (w i) (μ.restrict K₀)) →
      ∫ p, ϕ p * frameFunctional c w K₀ μ (colExt χ e C N s p a) ∂μ =
        ∑ i, ∫ x in K₀, H s x i * w i x ∂μ := by
    intro s hs w hw
    have hint : ∀ i, Integrable (fun q : M × M => ϕ q.1 * crd c i (colExt χ e C N s q.1 a q.2) *
        w i q.2) (μ.prod (μ.restrict K₀)) := by
      intro i
      obtain ⟨B, hB⟩ := hjointB s hs i
      have h1 : Integrable (fun q : M × M => (1 : ℝ) * w i q.2) (μ.prod (μ.restrict K₀)) :=
        (integrable_const (1 : ℝ)).mul_prod (hw i)
      have hpr : μ.prod (μ.restrict K₀) = (μ.prod μ).restrict (univ ×ˢ K₀) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      have h2 := h1.bdd_mul (c := B) (hjointM s hs i) (by
        rw [hpr]
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hK₀.measurableSet)] with q hq
        rw [Real.norm_eq_abs]; exact hB q.1 q.2 hq.2)
      simpa only [one_mul] using h2
    calc ∫ p, ϕ p * frameFunctional c w K₀ μ (colExt χ e C N s p a) ∂μ
        = ∫ p, ∑ i, ∫ x in K₀, ϕ p * crd c i (colExt χ e C N s p a x) * w i x ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall (fun p => ?_))
          simp only [frameFunctional, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
          ring
      _ = ∑ i, ∫ p, ∫ x in K₀, ϕ p * crd c i (colExt χ e C N s p a x) * w i x ∂μ ∂μ :=
          integral_finsetSum _ (fun i _ => (hint i).integral_prod_left)
      _ = ∑ i, ∫ x in K₀, ∫ p, ϕ p * crd c i (colExt χ e C N s p a x) * w i x ∂μ ∂μ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact integral_integral_swap (hint i)
      _ = ∑ i, ∫ x in K₀, H s x i * w i x ∂μ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
          exact integral_mul_const (w i x) _
  -- (F2) bound on the weight
  let D₁ : ℝ := Cc * Φ' * max A₂ 0
  have hF2 : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K₀, ∀ i, |H s x i| ≤ D₁ := by
    intro s hs x hx i
    by_cases hΦz : Φ' = 0
    · have hϕ0 : ∀ p, ϕ p = 0 := fun p => abs_nonpos_iff.mp (hΦz ▸ hΦ' p)
      simp only [H, hϕ0, zero_mul, integral_zero, abs_zero]
      positivity
    · have hΦpos : 0 < Φ' := lt_of_le_of_ne hΦ0 (Ne.symm hΦz)
      let ψ : M → ℝ := fun p => |ϕ p| / Φ'
      have hψc : Continuous ψ := hϕ.abs.div_const _
      have hψ : ∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1 := fun p =>
        ⟨by positivity, (div_le_one hΦpos).mpr (hΦ' p)⟩
      have hψU : tsupport ψ ⊆ closure U := by
        refine (closure_mono ?_).trans hϕU
        intro p hp
        simp only [Function.mem_support, ψ, ne_eq, div_eq_zero_iff, abs_eq_zero] at hp ⊢
        exact fun h => hp (Or.inl h)
      have hcontψ : Continuous (fun p => ψ p * Real.sqrt (metricExteriorInnerAt g x
          (colExt χ e C N s p a x) (colExt χ e C N s p a x))) := by
        have h := continuousOn_mul_of_tsupport hψc hV (hψU.trans hUV) (hmeiS s hs.1)
        have h2 := h.comp_continuous (continuous_id.prodMk continuous_const)
          (fun p => (⟨mem_univ _, mem_univ _⟩ : (p, x) ∈ (univ : Set M) ×ˢ (univ : Set M)))
        exact h2
      have hle := hA₂ ψ hψc hψ hψU x s hs
      calc |H s x i| ≤ ∫ p, |ϕ p * crd c i (colExt χ e C N s p a x)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p, Cc * Φ' * (ψ p * Real.sqrt (metricExteriorInnerAt g x
              (colExt χ e C N s p a x) (colExt χ e C N s p a x))) ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall (fun p => abs_nonneg _))
              ((hcontψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
              (Eventually.of_forall (fun p => ?_))
            beta_reduce
            rw [abs_mul]
            have h1 := hCc x hx (colExt χ e C N s p a x) i
            have h2 : |ϕ p| = Φ' * ψ p := by
              simp only [ψ]; field_simp
            rw [h2]
            calc Φ' * ψ p * |crd c i (colExt χ e C N s p a x)|
                ≤ Φ' * ψ p * (Cc * Real.sqrt (metricExteriorInnerAt g x
                    (colExt χ e C N s p a x) (colExt χ e C N s p a x))) :=
                  mul_le_mul_of_nonneg_left h1 (by have := (hψ p).1; positivity)
              _ = _ := by ring
        _ = Cc * Φ' * ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x
              (colExt χ e C N s p a x) (colExt χ e C N s p a x)) ∂μ := integral_const_mul _ _
        _ ≤ D₁ := mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) (by positivity)
  -- (F3)–(F5) for the smooth forms `αₙ`
  let u : ℕ → Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ := fun n i x =>
    metricExteriorInnerAt g x (α n x) (frame c i x)
  have hu : ∀ n i, Integrable (u n i) (μ.restrict K₀) := fun n i =>
    ((continuousOn_mei_frame g c (α n).contMDiff i).mono hK₀b).integrableOn_compact hK₀
  let J : ℕ → ℝ → M → ℝ := fun n s p =>
    ∫ x, metricExteriorInnerAt g x (α n x) (colExt χ e C N s p a x) ∂μ
  have hF3 : ∀ n, ∀ s, 0 < s → ∑ i, ∫ x in K₀, H s x i * u n i x ∂μ = ∫ p, ϕ p * J n s p ∂μ := by
    intro n s hs
    rw [← hF1 s hs (u n) (hu n)]
    refine integral_congr_ae (Eventually.of_forall (fun p => ?_))
    beta_reduce
    by_cases hp0 : ϕ p = 0
    · simp only [hp0, zero_mul]
    · have hpV : p ∈ V := hϕV (subset_tsupport _ hp0)
      congr 1
      have hcK : ∀ i, ContinuousOn (fun x => crd c i (colExt χ e C N s p a x)) K₀ := by
        intro i
        have h := (hcrd s hs i).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x (hx : x ∈ K₀) => (⟨hpV, hK₀b hx⟩ : (p, x) ∈ V ×ˢ B0))
        exact h
      have hB : ∀ i, ∃ B : ℝ, ∀ x ∈ K₀, |crd c i (colExt χ e C N s p a x)| ≤ B := by
        intro i
        obtain ⟨B, hB⟩ := hK₀.exists_bound_of_continuousOn (hcK i)
        exact ⟨B, fun x hx => (le_of_eq (Real.norm_eq_abs _).symm).trans (hB x hx)⟩
      choose B hB using hB
      have h := integral_mei_eq_sum_crd (m := m) g c hK₀ hK₀b (α n)
        (σ := colExt χ e C N s p a) (fun x hx => hsupp s p x hx) (B := ∑ i, |B i|)
        (fun x hx i => (hB i x hx).trans ((le_abs_self _).trans (Finset.single_le_sum
          (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))))
        (fun i => (hcK i).aestronglyMeasurable hK₀.measurableSet)
      exact h.symm
  -- uniform bound for `αₙ`
  have hSn : ∀ n, ∃ S : ℝ, 0 ≤ S ∧ ∀ x, Real.sqrt (metricExteriorInnerAt g x (α n x) (α n x)) ≤ S := by
    intro n
    obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Real.continuous_sqrt.comp (contMDiff_metricExteriorInnerAt g (α n) (α n)).continuous).continuousOn
    exact ⟨max S 0, le_max_right _ _, fun x => (le_abs_self _).trans
      (((Real.norm_eq_abs _).symm.le.trans (hS x (mem_univ _))).trans (le_max_left _ _))⟩
  have hF4 : ∀ n, Tendsto (fun s => ∫ p, ϕ p * J n s p ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, ϕ p * metricExteriorInnerAt g p (α n p)
        ((formTriv (m := m) (E := E) c).symmL ℝ p a) ∂μ)) := by
    intro n
    obtain ⟨S, hS0, hS⟩ := hSn n
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Φ' * (S * max A₃ 0)) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hcont : Continuous (fun q : M × M => ϕ q.1 * metricExteriorInnerAt g q.2 (α n q.2)
          (colExt χ e C N s q.1 a q.2)) := by
        rw [← continuousOn_univ, ← univ_prod_univ]
        exact continuousOn_mul_of_tsupport hϕ hV hϕV (hmeiA n s hs)
      have hsm := hcont.stronglyMeasurable.integral_prod_right' (ν := μ)
      refine hsm.aestronglyMeasurable.congr (Eventually.of_forall (fun p => ?_))
      exact integral_const_mul (ϕ p) _
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      refine Eventually.of_forall (fun p => ?_)
      by_cases hp0 : ϕ p = 0
      · rw [hp0, zero_mul, norm_zero]; positivity
      · have hpU : p ∈ closure U := hϕU (subset_tsupport _ hp0)
        have hpV : p ∈ V := hUV hpU
        have hci : Continuous (fun x => Real.sqrt (metricExteriorInnerAt g x
            (colExt χ e C N s p a x) (colExt χ e C N s p a x))) := by
          have h := (hmeiS s hs.1).comp_continuous (continuous_const.prodMk continuous_id)
            (fun x => (⟨hpV, mem_univ _⟩ : (p, x) ∈ V ×ˢ (univ : Set M)))
          exact h
        have hJ : |J n s p| ≤ S * max A₃ 0 := by
          refine (abs_integral_le_integral_abs).trans ?_
          calc ∫ x, |metricExteriorInnerAt g x (α n x) (colExt χ e C N s p a x)| ∂μ
              ≤ ∫ x, S * Real.sqrt (metricExteriorInnerAt g x
                  (colExt χ e C N s p a x) (colExt χ e C N s p a x)) ∂μ := by
                refine integral_mono_of_nonneg (Eventually.of_forall (fun x => abs_nonneg _))
                  ((hci.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).const_mul _)
                  (Eventually.of_forall (fun x => ?_))
                exact (abs_mei_le g x _ _).trans (mul_le_mul_of_nonneg_right (hS x)
                  (Real.sqrt_nonneg _))
            _ = S * ∫ x, Real.sqrt (metricExteriorInnerAt g x
                  (colExt χ e C N s p a x) (colExt χ e C N s p a x)) ∂μ := integral_const_mul _ _
            _ ≤ S * max A₃ 0 := mul_le_mul_of_nonneg_left
                ((hA₃ p hpU s ⟨hs.1, hs.2.le⟩).trans (le_max_left _ _)) hS0
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hΦ' p) hJ (abs_nonneg _) hΦ0
    · refine Eventually.of_forall (fun p => ?_)
      by_cases hp0 : ϕ p = 0
      · simp only [hp0, zero_mul]
        exact tendsto_const_nhds
      · have hpU : p ∈ closure U := hϕU (subset_tsupport _ hp0)
        exact (hP4 p hpU (α n)).const_mul (ϕ p)
  have hF5 : ∀ n, ∫ p, ϕ p * metricExteriorInnerAt g p (α n p)
      ((formTriv (m := m) (E := E) c).symmL ℝ p a) ∂μ =
      ∑ i, ∫ x in K₀, (ϕ x * (fibreBasis m E).repr a i) * u n i x ∂μ := by
    intro n
    have h0 : ∀ x ∉ K₀, ϕ x * metricExteriorInnerAt g x (α n x)
        ((formTriv (m := m) (E := E) c).symmL ℝ x a) = 0 := by
      intro x hx
      have : ϕ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hUK (hϕU h)))
      rw [this, zero_mul]
    have hint : ∀ i, Integrable (fun x => (ϕ x * (fibreBasis m E).repr a i) * u n i x)
        (μ.restrict K₀) := fun i =>
      ((hϕ.mul continuous_const).continuousOn.mul
        ((continuousOn_mei_frame g c (α n).contMDiff i).mono hK₀b)).integrableOn_compact hK₀
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← integral_finsetSum _ (fun i _ => hint i)]
    refine setIntegral_congr_fun hK₀.measurableSet (fun x hx => ?_)
    rw [mei_eq_sum_crd g c (hK₀b hx), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [crd_symmL c i (hK₀b hx)]
    ring
  -- (F6) the abstract approximation lemma
  let h₀ : M → Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → ℝ := fun x i =>
    ϕ x * (fibreBasis m E).repr a i
  let D : ℝ := max D₁ (Φ' * ∑ j, |(fibreBasis m E).repr a j|)
  have hmain := tendsto_sum_integral_of_L1_limit (μ := μ.restrict K₀) (l := 𝓝[>] (0 : ℝ))
    (H := H) (h₀ := h₀) (D := D) (u := u) (f := f) ?_ ?_ ?_ ?_ hu hf hlim ?_
  · refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hF1 s hs f hf).symm
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro i
    have h := (hjointM s hs i).prod_swap.integral_prod_right'
    exact h
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    intro i
    filter_upwards [ae_restrict_mem hK₀.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact (hF2 s ⟨hs.1, hs.2.le⟩ x hx i).trans (le_max_left _ _)
  · intro i
    exact (hϕ.mul continuous_const).aestronglyMeasurable
  · intro i
    refine Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hΦ' x) (Finset.single_le_sum (f := fun j => |(fibreBasis m E).repr a j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _) hΦ0).trans (le_max_right _ _)
  · intro n
    have h := hF4 n
    rw [hF5 n] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hF3 n s hs).symm

/-- The candidate representative: the weak solution against the column at time one, minus its
time-integrated residual. -/
def vfun (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (χ : M → ℝ) (e : M → M → ℝ)
    (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)
    (N : ℕ) (c : M) (f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ) (K₀ : Set M)
    (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) : ℝ :=
  frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      (colExt χ e C N 1 p a) -
    ∑ i, ∫ x in K₀, (fibreBasis m E).repr (qCoord g K χ e C N c ((p, a), x)) i * f i x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g

/-- **The weak solution is represented by `vfun` against centre cutoffs.** -/
theorem integral_mul_vfun (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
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
    {U V : Set M} (hV : IsOpen V) (hUV : closure U ⊆ V) (hUK : closure U ⊆ K₀)
    (hUc : IsCompact (closure U))
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    (a : E [⋀^Fin m]→L[ℝ] ℝ) (hsupp : ∀ s p x, x ∉ K₀ → colExt χ e C N s p a x = 0)
    (hP2c : ∃ A : ℝ, ∀ ψ : M → ℝ, Continuous ψ → (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) →
      tsupport ψ ⊆ closure U → ∀ x : M, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (colExt χ e C N s p a x)
        (colExt χ e C N s p a x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hP2x : ∃ A : ℝ, ∀ p ∈ closure U, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ x, Real.sqrt (metricExteriorInnerAt g x (colExt χ e C N s p a x)
        (colExt χ e C N s p a x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hP4 : ∀ p ∈ closure U, ∀ h : DifferentialForm 𝓘(ℝ, E) M m,
      Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (colExt χ e C N s p a x)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g p (h p)
          ((formTriv (m := m) (E := E) c).symmL ℝ p a))))
    (hweak : ∀ p ∈ closure U, ∀ s, 0 < s → frameFunctional c f K₀
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      (formGen g K (colExt χ e C N s p a)) = 0)
    {A : ℝ} (hA : ∀ p ∈ closure U, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K₀, metricExteriorInnerAt g x
      (resExt g K χ e C N s p a x) (resExt g K χ e C N s p a x) ≤ A)
    {ϕ : M → ℝ} (hϕ : Continuous ϕ) (hϕU : tsupport ϕ ⊆ closure U) :
    ∑ i, ∫ x in K₀, (ϕ x * (fibreBasis m E).repr a i) * f i x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g =
      ∫ p, ϕ p * vfun g K χ e C N c f K₀ p a ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  have hμfin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  let B0 : Set M := (formTriv (m := m) (E := E) c).baseSet
  have hAI := tendsto_centreIntegral_colExt g N c hK₀ hK₀b hf hlim hV hUV hUK he hβ a
    hsupp hP2c hP2x hP4 hϕ hϕU
  refine tendsto_nhds_unique hAI ?_
  obtain ⟨Cc, hCc0, hCc, -⟩ := exists_frame_comparability (m := m) g c hK₀ hK₀b
  obtain ⟨Φ, hΦ⟩ := isCompact_univ.exists_bound_of_continuousOn hϕ.continuousOn
  let Φ' : ℝ := max Φ 0
  have hΦ' : ∀ p, |ϕ p| ≤ Φ' := fun p =>
    (le_of_eq (Real.norm_eq_abs _).symm).trans ((hΦ p (mem_univ _)).trans (le_max_left _ _))
  have hΦ0 : 0 ≤ Φ' := le_max_right _ _
  have hϕV : tsupport ϕ ⊆ V := hϕU.trans hUV
  let Lf : ℝ := ∑ i, ∫ x in K₀, |f i x| ∂μ
  have hLf : 0 ≤ Lf := Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => abs_nonneg _))
  -- uniform bound on the column at time one
  have hcol1 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : M × M => (⟨q.2, colExt χ e C N 1 q.1 a q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (V ×ˢ univ) := contMDiffOn_colExt_time N he hβ one_pos a
  have hB1 : ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ p ∈ closure U, ∀ x ∈ K₀, ∀ i,
      |crd c i (colExt χ e C N 1 p a x)| ≤ B1 := by
    have h : ∀ i, ∃ B, ∀ q ∈ closure U ×ˢ K₀, ‖crd c i (colExt χ e C N 1 q.1 a q.2)‖ ≤ B := by
      intro i
      have hc := continuousOn_crd_family c (σ := fun p x => colExt χ e C N 1 p a x) hcol1 i
      exact (hUc.prod hK₀).exists_bound_of_continuousOn
        (hc.mono (fun q hq => ⟨⟨hUV hq.1, mem_univ _⟩, hK₀b hq.2⟩))
    choose B hB using h
    refine ⟨∑ i, |B i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), fun p hp x hx i => ?_⟩
    exact ((le_of_eq (Real.norm_eq_abs _).symm).trans (hB i (p, x) ⟨hp, hx⟩)).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨B1, hB10, hB1⟩ := hB1
  have hfr : ∀ (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (B : ℝ),
      (∀ x ∈ K₀, ∀ i, |crd c i (σ x)| ≤ B) → |frameFunctional c f K₀ μ σ| ≤ B * Lf := by
    intro σ B hB
    rw [frameFunctional, show B * Lf = ∑ i, B * ∫ x in K₀, |f i x| ∂μ from Finset.mul_sum _ _ _]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall (fun x => abs_nonneg _))
      ((hf i).abs.const_mul _) ?_
    filter_upwards [ae_restrict_mem hK₀.measurableSet] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB x hx i) (abs_nonneg _)
  let BR : ℝ := Cc * Real.sqrt (max A 0) * Lf
  have hBR : ∀ p ∈ closure U, ∀ s ∈ Ioc (0 : ℝ) 1,
      |frameFunctional c f K₀ μ (resExt g K χ e C N s p a)| ≤ BR := by
    intro p hp s hs
    refine hfr _ _ (fun x hx i => (hCc x hx _ i).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((hA p hp s hs x hx).trans (le_max_left _ _))) hCc0))
  -- dominated convergence in the centre
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Φ' * (B1 * Lf + BR)) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hcol := contMDiffOn_colExt_time (χ := χ) (C := C) N he hβ hs a
    have hm : ∀ i, AEStronglyMeasurable (fun q : M × M => ϕ q.1 *
        crd c i (colExt χ e C N s q.1 a q.2) * f i q.2) (μ.prod (μ.restrict K₀)) := by
      intro i
      have hc := continuousOn_crd_family c (σ := fun p x => colExt χ e C N s p a x) hcol i
      have hj := continuousOn_mul_of_tsupport hϕ hV hϕV
        (hc.mono (fun q (hq : q ∈ V ×ˢ B0) => ⟨⟨hq.1, mem_univ _⟩, hq.2⟩))
      have h1 := (hj.mono (prod_mono subset_rfl hK₀b)).aestronglyMeasurable
        (μ := μ.prod μ) (MeasurableSet.univ.prod hK₀.measurableSet)
      rw [← Measure.prod_restrict, Measure.restrict_univ] at h1
      exact h1.mul (hf i).aestronglyMeasurable.comp_snd
    have hsum := Finset.aestronglyMeasurable_sum (Finset.univ)
      (fun i _ => (hm i).integral_prod_right')
    refine hsum.congr (Eventually.of_forall (fun p => ?_))
    simp only [Finset.sum_apply, frameFunctional, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    refine Eventually.of_forall (fun p => ?_)
    by_cases hp0 : ϕ p = 0
    · rw [hp0, zero_mul, norm_zero]
      have : 0 ≤ BR := by positivity
      positivity
    · have hpU : p ∈ closure U := hϕU (subset_tsupport _ hp0)
      have hsub := frameFunctional_colExt_sub hn g K N c hK₀ hK₀b hf hV he hβ (hUV hpU) a
        (hweak p hpU) hs.1 hs.2.le
      have hcolε : |frameFunctional c f K₀ μ (colExt χ e C N s p a)| ≤ B1 * Lf + BR := by
        have h1 := hfr _ B1 (fun x hx i => hB1 p hpU x hx i)
        have hRb : ∀ r ∈ Set.uIoc s 1, ‖frameFunctional c f K₀ μ (resExt g K χ e C N r p a)‖ ≤ BR := by
          intro r hr
          rw [uIoc_of_le hs.2.le] at hr
          rw [Real.norm_eq_abs]
          exact hBR p hpU r ⟨lt_trans hs.1 hr.1, hr.2⟩
        have h2 : |∫ r in s..1, frameFunctional c f K₀ μ (resExt g K χ e C N r p a)| ≤ BR * |1 - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hRb
        have h3 : |1 - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have h4 : BR * |1 - s| ≤ BR := by
          have : 0 ≤ BR := by positivity
          nlinarith
        have heq : frameFunctional c f K₀ μ (colExt χ e C N s p a) =
            frameFunctional c f K₀ μ (colExt χ e C N 1 p a) -
              ∫ r in s..1, frameFunctional c f K₀ μ (resExt g K χ e C N r p a) := by
          linarith
        rw [heq]
        exact (abs_sub _ _).trans (add_le_add h1 (h2.trans h4))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hΦ' p) hcolε (abs_nonneg _) hΦ0
  · refine Eventually.of_forall (fun p => ?_)
    by_cases hp0 : ϕ p = 0
    · simp only [hp0, zero_mul]
      exact tendsto_const_nhds
    · have hpU : p ∈ closure U := hϕU (subset_tsupport _ hp0)
      exact (tendsto_frameFunctional_colExt hn g K N c hK₀ hK₀b hf hV he hβ (hUV hpU) a
        (hweak p hpU) (hA p hpU)).const_mul (ϕ p)

end Approx

end EllReg

end IndexTheory
